import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-!
Proof of `OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1`:
exterior inverse expansion, `∑' j, ‖h (j + 2)‖ ^ 2 ≤ n / π` (via exterior Parseval and the
universal closed-disk length bound), and the fibre-average identity `eq:curvature-fibre-average`
for `G = P 1`.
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

namespace Erdos114ExtParseval

open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise

/- ## Section 1: Annular contour integral invariance and exterior integrand regularity -/

private lemma circle_mean_eq_of_differentiableOn_annulus {F : ℂ → ℂ} {a b : ℝ}
    (ha : 0 < a)
    (hF : DifferentiableOn ℂ F {ω : ℂ | a < ‖ω‖ ∧ ‖ω‖ < b})
    {R₁ R₂ : ℝ} (hR₁ : R₁ ∈ Set.Ioo a b) (hR₂ : R₂ ∈ Set.Ioo a b) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), F ((R₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), F ((R₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let U : Set ℂ := {ω : ℂ | a < ‖ω‖ ∧ ‖ω‖ < b}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hderivF_cont : ContinuousOn (deriv F) U :=
    (hF.deriv hU_open).continuousOn
  let g : ℝ → ℂ := fun R =>
    ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), F ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hg_deriv : ∀ R₀ ∈ Set.Ioo a b, HasDerivAt g 0 R₀ := by
    intro R₀ hR₀
    let δ : ℝ := min (R₀ - a) (b - R₀) / 2
    have hδ : 0 < δ := by
      have : 0 < min (R₀ - a) (b - R₀) := lt_min (by linarith [hR₀.1]) (by linarith [hR₀.2])
      dsimp [δ]; linarith
    let K : Set ℂ := {ω : ℂ | R₀ - δ ≤ ‖ω‖ ∧ ‖ω‖ ≤ R₀ + δ}
    have hKU : K ⊆ U := by
      intro ω hω
      have h1 : δ ≤ (R₀ - a) / 2 := by dsimp [δ]; linarith [min_le_left (R₀ - a) (b - R₀)]
      have h2 : δ ≤ (b - R₀) / 2 := by dsimp [δ]; linarith [min_le_right (R₀ - a) (b - R₀)]
      exact ⟨by linarith [hω.1, hR₀.1], by linarith [hω.2, hR₀.2]⟩
    have hK_compact : IsCompact K := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) (R₀ + δ)) ?_ ?_
      · exact (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
      · intro ω hω; rw [Metric.mem_closedBall, dist_zero_right]; exact hω.2
    obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn (hderivF_cont.mono hKU)
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    have hmemK : ∀ x ∈ Metric.ball R₀ δ, ∀ θ : ℝ,
        (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ K := by
      intro x hx θ
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      have hxpos : 0 < x := by
        have h1 : δ ≤ (R₀ - a) / 2 := by dsimp [δ]; linarith [min_le_left (R₀ - a) (b - R₀)]
        linarith [hR₀.1]
      have hnorm : ‖(x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = x := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hxpos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨by rw [hnorm]; linarith, by rw [hnorm]; linarith⟩
    have hhasDeriv : ∀ x ∈ Metric.ball R₀ δ, ∀ θ : ℝ,
        HasDerivAt (fun r : ℝ => F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (Complex.exp ((θ : ℂ) * Complex.I) *
            deriv F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) x := by
      intro x hx θ
      have hUmem : (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ U := hKU (hmemK x hx θ)
      have hFd : HasDerivAt F (deriv F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        (hF.differentiableAt (hU_open.mem_nhds hUmem)).hasDerivAt
      have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (Complex.exp ((θ : ℂ) * Complex.I)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const (Complex.exp ((θ : ℂ) * Complex.I))
      have hcomp2 := (hFd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hlin
      exact hcomp2.congr_deriv (by
        change (ContinuousLinearMap.toSpanSingleton ℂ
          (deriv F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) (Complex.exp ((θ : ℂ) * Complex.I)) = _
        simp [ContinuousLinearMap.toSpanSingleton_apply])
    have hball_nhds : Metric.ball R₀ δ ∈ nhds R₀ := Metric.ball_mem_nhds R₀ hδ
    have hF_meas : ∀ᶠ (x : ℝ) in nhds R₀,
        AEStronglyMeasurable (fun θ : ℝ => F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) μ := by
      filter_upwards [hball_nhds] with x hx
      have hcont : Continuous (fun θ : ℝ => F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        hF.continuousOn.comp_continuous (by fun_prop) (fun θ => hKU (hmemK x hx θ))
      exact hcont.aestronglyMeasurable
    have hF_int : Integrable (fun θ : ℝ => F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) μ := by
      have hcont : Continuous (fun θ : ℝ => F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        hF.continuousOn.comp_continuous (by fun_prop)
          (fun θ => hKU (hmemK R₀ (Metric.mem_ball_self hδ) θ))
      exact hcont.integrableOn_Ioc
    have hF'_meas : AEStronglyMeasurable
        (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I) *
          deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) μ := by
      have hcont : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I) *
          deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        (by fun_prop : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))).mul
          (hderivF_cont.comp_continuous (by fun_prop)
            (fun θ => hKU (hmemK R₀ (Metric.mem_ball_self hδ) θ)))
      exact hcont.aestronglyMeasurable
    have h_bound : ∀ᵐ (θ : ℝ) ∂μ, ∀ x ∈ Metric.ball R₀ δ,
        ‖Complex.exp ((θ : ℂ) * Complex.I) *
          deriv F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M := by
      refine ae_of_all _ fun θ x hx => ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hM _ (hmemK x hx θ)
    have hbound_int : Integrable (fun _ : ℝ => M) μ :=
      continuous_const.integrableOn_Ioc
    have hdiff_ae : ∀ᵐ (θ : ℝ) ∂μ, ∀ x ∈ Metric.ball R₀ δ,
        HasDerivAt (fun r : ℝ => F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (Complex.exp ((θ : ℂ) * Complex.I) *
            deriv F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) x :=
      ae_of_all _ fun θ x hx => hhasDeriv x hx θ
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_nhds hF_meas hF_int
      hF'_meas h_bound hbound_int hdiff_ae).2
    have hzero : ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        Complex.exp ((θ : ℂ) * Complex.I) *
          deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 := by
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hR0_pos : 0 < R₀ := lt_trans ha hR₀.1
      have hR0_ne : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0_pos.ne'
      let G : ℝ → ℂ := fun θ =>
        (Complex.I * (R₀ : ℂ))⁻¹ * F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      have hGd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt G (Complex.exp ((θ : ℂ) * Complex.I) *
            deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) θ := by
        intro θ _
        have hUmem : (R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ U :=
          hKU (hmemK R₀ (Metric.mem_ball_self hδ) θ)
        have hFd : HasDerivAt F (deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
          (hF.differentiableAt (hU_open.mem_nhds hUmem)).hasDerivAt
        have hexp : HasDerivAt (fun t : ℝ => (R₀ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
            ((R₀ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) θ := by
          have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
          have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
              (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
            have hc := ((Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ h1
            exact hc.congr_deriv (by
              change (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp ((θ : ℂ) * Complex.I))) Complex.I = _
              simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm])
          exact h2.const_mul (R₀ : ℂ)
        have hcomp := ((hFd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hexp).const_mul (Complex.I * (R₀ : ℂ))⁻¹
        exact hcomp.congr_deriv (by
          change (Complex.I * (R₀ : ℂ))⁻¹ *
            ((ContinuousLinearMap.toSpanSingleton ℂ
              (deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))
              ((R₀ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I))) = _
          simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
          have hI : Complex.I ≠ 0 := Complex.I_ne_zero
          field_simp [hI, hR0_ne])
      have hcont_int : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I) *
          deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        (by fun_prop : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))).mul
          (hderivF_cont.comp_continuous (by fun_prop)
            (fun θ => hKU (hmemK R₀ (Metric.mem_ball_self hδ) θ)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd
        (hcont_int.intervalIntegrable _ _)]
      simp only [G, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero]
      have hexp2pi : Complex.exp (2 * (Real.pi : ℂ) * Complex.I) = 1 := Complex.exp_two_pi_mul_I
      rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I from rfl, hexp2pi, sub_self]
    rw [hzero] at hmain
    exact hmain
  have hconst : g R₁ = g R₂ := by
    have hftc : ∫ _x in R₁..R₂, (0 : ℂ) = g R₂ - g R₁ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) intervalIntegrable_const
      have hx_in : x ∈ Set.Ioo a b := by
        rw [Set.uIcc] at hx
        exact ⟨lt_of_lt_of_le (lt_min hR₁.1 hR₂.1) hx.1, lt_of_le_of_lt hx.2 (max_lt hR₁.2 hR₂.2)⟩
      exact hg_deriv x hx_in
    simp only [intervalIntegral.integral_zero] at hftc
    exact (sub_eq_zero.mp hftc.symm).symm
  simpa only [g, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using hconst

private lemma circleIntegral_eq_I_mul {f : ℂ → ℂ} {R : ℝ} :
    circleIntegral f 0 R =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          f ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  unfold circleIntegral
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [circleMap, zero_add, deriv_circleMap, smul_eq_mul]
  ring

private lemma circleIntegral_eq_of_differentiableOn_exterior {f : ℂ → ℂ} {a : ℝ}
    (ha : 0 < a) (hf : DifferentiableOn ℂ f {z : ℂ | a < ‖z‖})
    {R₁ R₂ : ℝ} (hR₁ : a < R₁) (hR₂ : a < R₂) :
    circleIntegral f 0 R₁ = circleIntegral f 0 R₂ := by
  let B : ℝ := max R₁ R₂ + 1
  have hF : DifferentiableOn ℂ (fun z : ℂ => z * f z) {z : ℂ | a < ‖z‖ ∧ ‖z‖ < B} :=
    differentiableOn_id.mul (hf.mono fun _ h => h.1)
  have h1 : R₁ ∈ Set.Ioo a B := ⟨hR₁, lt_of_le_of_lt (le_max_left R₁ R₂) (by linarith)⟩
  have h2 : R₂ ∈ Set.Ioo a B := ⟨hR₂, lt_of_le_of_lt (le_max_right R₁ R₂) (by linarith)⟩
  rw [circleIntegral_eq_I_mul, circleIntegral_eq_I_mul,
    circle_mean_eq_of_differentiableOn_annulus ha hF h1 h2]

private lemma mem_slitPlane_of_norm_sub_one_lt {w : ℂ} (hw : ‖w - 1‖ < 1) :
    w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h1 : 1 - w.re ≤ ‖w - 1‖ := by
    have hre : (1 - w).re ≤ ‖1 - w‖ := Complex.re_le_norm (1 - w)
    rw [norm_sub_rev] at hre
    simpa [Complex.sub_re] using hre
  linarith

private lemma monic_eval_div_pow_sub_one_le {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdp : p.natDegree = n) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖p.eval z / z ^ n - 1‖ ≤ (∑ k ∈ Finset.range n, ‖p.coeff k‖) / ‖z‖ := by
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hzn_ne : z ^ n ≠ 0 := pow_ne_zero n hz_ne
  have heval : p.eval z = (∑ k ∈ Finset.range n, p.coeff k * z ^ k) + z ^ n := by
    rw [Polynomial.eval_eq_sum_range, hdp, Finset.sum_range_succ]
    have hlc : p.coeff n = 1 := by
      simpa [Polynomial.leadingCoeff, hdp] using hp.leadingCoeff
    rw [hlc, one_mul]
  have hsub : p.eval z / z ^ n - 1 = (∑ k ∈ Finset.range n, p.coeff k * z ^ k) / z ^ n := by
    rw [heval, add_div, div_self hzn_ne, add_sub_cancel_right]
  rw [hsub, norm_div, norm_pow]
  have hsum : ‖∑ k ∈ Finset.range n, p.coeff k * z ^ k‖ ≤
      (∑ k ∈ Finset.range n, ‖p.coeff k‖) * ‖z‖ ^ (n - 1) := by
    calc ‖∑ k ∈ Finset.range n, p.coeff k * z ^ k‖
        ≤ ∑ k ∈ Finset.range n, ‖p.coeff k * z ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, ‖p.coeff k‖ * ‖z‖ ^ (n - 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul, norm_pow]
          have hk_le : k ≤ n - 1 := by
            have := Finset.mem_range.mp hk
            omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hk_le) (norm_nonneg _)
      _ = (∑ k ∈ Finset.range n, ‖p.coeff k‖) * ‖z‖ ^ (n - 1) := by
          rw [Finset.sum_mul]
  have hpow : ‖z‖ ^ n = ‖z‖ ^ (n - 1) * ‖z‖ := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  calc ‖∑ k ∈ Finset.range n, p.coeff k * z ^ k‖ / ‖z‖ ^ n
      ≤ ((∑ k ∈ Finset.range n, ‖p.coeff k‖) * ‖z‖ ^ (n - 1)) / (‖z‖ ^ (n - 1) * ‖z‖) := by
        rw [← hpow]
        exact div_le_div_of_nonneg_right hsum (pow_nonneg hz_pos.le n)
    _ = (∑ k ∈ Finset.range n, ‖p.coeff k‖) / ‖z‖ := by
        have hne : ‖z‖ ^ (n - 1) ≠ 0 := pow_ne_zero _ hz_pos.ne'
        field_simp [hne, hz_pos.ne']

private lemma monic_deriv_div_pow_sub_one_le {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdp : p.natDegree = n) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖p.derivative.eval z / ((n : ℂ) * z ^ (n - 1)) - 1‖ ≤
      (∑ k ∈ Finset.range n, ‖p.coeff k‖) / ‖z‖ := by
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hden_ne : (n : ℂ) * z ^ (n - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hz_ne)
  have hdeg_lt : p.derivative.natDegree < n := by
    calc p.derivative.natDegree ≤ p.natDegree - 1 := Polynomial.natDegree_derivative_le p
      _ < n := by omega
  have heval : p.derivative.eval z =
      (∑ k ∈ Finset.range (n - 1), ((k + 1 : ℕ) : ℂ) * p.coeff (k + 1) * z ^ k) +
        (n : ℂ) * z ^ (n - 1) := by
    rw [Polynomial.eval_eq_sum_range' hdeg_lt]
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.coeff_derivative]
      push_cast
      ring
    · rw [Polynomial.coeff_derivative]
      have h1 : n - 1 + 1 = n := by omega
      have h1c : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast h1
      have hlc : p.coeff n = 1 := by
        simpa [Polynomial.leadingCoeff, hdp] using hp.leadingCoeff
      rw [h1, hlc, h1c]
      ring
  have hsub : p.derivative.eval z / ((n : ℂ) * z ^ (n - 1)) - 1 =
      (∑ k ∈ Finset.range (n - 1), ((k + 1 : ℕ) : ℂ) * p.coeff (k + 1) * z ^ k) /
        ((n : ℂ) * z ^ (n - 1)) := by
    rw [heval, add_div, div_self hden_ne, add_sub_cancel_right]
  rw [hsub, norm_div, norm_mul, Complex.norm_natCast, norm_pow]
  have hsum_coeff : ∑ k ∈ Finset.range (n - 1), ‖p.coeff (k + 1)‖ ≤
      ∑ k ∈ Finset.range n, ‖p.coeff k‖ := by
    conv_rhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ']
    linarith [norm_nonneg (p.coeff 0)]
  have hsum : ‖∑ k ∈ Finset.range (n - 1), ((k + 1 : ℕ) : ℂ) * p.coeff (k + 1) * z ^ k‖ ≤
      (n : ℝ) * (∑ k ∈ Finset.range n, ‖p.coeff k‖) * ‖z‖ ^ (n - 2) := by
    calc ‖∑ k ∈ Finset.range (n - 1), ((k + 1 : ℕ) : ℂ) * p.coeff (k + 1) * z ^ k‖
        ≤ ∑ k ∈ Finset.range (n - 1), ‖((k + 1 : ℕ) : ℂ) * p.coeff (k + 1) * z ^ k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (n - 1), (n : ℝ) * ‖p.coeff (k + 1)‖ * ‖z‖ ^ (n - 2) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
          have hk_lt : k < n - 1 := Finset.mem_range.mp hk
          have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ n)
          have hzk : ‖z‖ ^ k ≤ ‖z‖ ^ (n - 2) := pow_le_pow_right₀ hz (by omega)
          have h1 : ((k + 1 : ℕ) : ℝ) * ‖p.coeff (k + 1)‖ ≤ (n : ℝ) * ‖p.coeff (k + 1)‖ :=
            mul_le_mul_of_nonneg_right hk1 (norm_nonneg _)
          exact mul_le_mul h1 hzk (pow_nonneg hz_pos.le k) (by positivity)
      _ = (n : ℝ) * (∑ k ∈ Finset.range (n - 1), ‖p.coeff (k + 1)‖) * ‖z‖ ^ (n - 2) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (n : ℝ) * (∑ k ∈ Finset.range n, ‖p.coeff k‖) * ‖z‖ ^ (n - 2) := by
          gcongr
  have hpow : ‖z‖ ^ (n - 1) = ‖z‖ ^ (n - 2) * ‖z‖ := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
  calc ‖∑ k ∈ Finset.range (n - 1), ((k + 1 : ℕ) : ℂ) * p.coeff (k + 1) * z ^ k‖ /
        ((n : ℝ) * ‖z‖ ^ (n - 1))
      ≤ ((n : ℝ) * (∑ k ∈ Finset.range n, ‖p.coeff k‖) * ‖z‖ ^ (n - 2)) /
        ((n : ℝ) * (‖z‖ ^ (n - 2) * ‖z‖)) := by
        rw [← hpow]
        exact div_le_div_of_nonneg_right hsum (by positivity)
    _ = (∑ k ∈ Finset.range n, ‖p.coeff k‖) / ‖z‖ := by
        have hne : ‖z‖ ^ (n - 2) ≠ 0 := pow_ne_zero _ hz_pos.ne'
        field_simp [hn_pos.ne', hne, hz_pos.ne']

private lemma differentiableOn_integrand {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdp : p.natDegree = n) (b : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ => z ^ (n - 1) *
      (p.eval z / z ^ n) ^ b *
      (p.derivative.eval z / ((n : ℂ) * z ^ (n - 1))) ^ (1 / 2 : ℂ))
      {z : ℂ | (∑ k ∈ Finset.range n, ‖p.coeff k‖) + 1 < ‖z‖} := by
  set S : ℝ := ∑ k ∈ Finset.range n, ‖p.coeff k‖
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  intro z hz
  have hz1 : 1 ≤ ‖z‖ := by dsimp at hz; linarith
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hS_div : S / ‖z‖ < 1 := (div_lt_one hz_pos).mpr (by dsimp at hz; linarith)
  have h1_slit : p.eval z / z ^ n ∈ Complex.slitPlane :=
    mem_slitPlane_of_norm_sub_one_lt
      (lt_of_le_of_lt (monic_eval_div_pow_sub_one_le (by omega) hp hdp hz1) hS_div)
  have h2_slit : p.derivative.eval z / ((n : ℂ) * z ^ (n - 1)) ∈ Complex.slitPlane :=
    mem_slitPlane_of_norm_sub_one_lt
      (lt_of_le_of_lt (monic_deriv_div_pow_sub_one_le hn hp hdp hz1) hS_div)
  have hd_pow : DifferentiableAt ℂ (fun w : ℂ => w ^ (n - 1)) z :=
    differentiableAt_id.pow (n - 1)
  have hd_q : DifferentiableAt ℂ (fun w : ℂ => p.eval w / w ^ n) z :=
    p.differentiableAt.div (differentiableAt_id.pow n) (pow_ne_zero n hz_ne)
  have hd_qd : DifferentiableAt ℂ (fun w : ℂ => p.derivative.eval w / ((n : ℂ) * w ^ (n - 1))) z :=
    p.derivative.differentiableAt.div
      ((differentiableAt_const _).mul (differentiableAt_id.pow (n - 1)))
      (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hz_ne))
  have hd_c1 : DifferentiableAt ℂ (fun w : ℂ => (p.eval w / w ^ n) ^ b) z :=
    hd_q.cpow_const h1_slit
  have hd_c2 : DifferentiableAt ℂ
      (fun w : ℂ => (p.derivative.eval w / ((n : ℂ) * w ^ (n - 1))) ^ (1 / 2 : ℂ)) z :=
    hd_qd.cpow_const h2_slit
  exact ((hd_pow.mul hd_c1).mul hd_c2).differentiableWithinAt

/- ## Section 2: Curve arclength, exterior conformal map, Laurent series, and Parseval -/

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

private lemma curve_length_measurable {a b : ℝ} {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t) (hc : ContinuousOn γ' (Icc a b))
    {T : Set ℝ} (hm : MeasurableSet T) (hT : T ⊆ Icc a b) :
    (μH[1] : Measure ℂ) (γ '' T) = ∫⁻ t in T, ENNReal.ofReal ‖γ' t‖ := by
  let I := Icc a b
  let f : I → ℂ := fun x => γ x.val
  have hf : Continuous f := continuousOn_iff_continuous_domRestrict.mp
    (show ContinuousOn γ I from fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  haveI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have he := hf.measurableEmbedding hinj.injective
  let μ : Measure ℝ := ((μH[1] : Measure ℂ).comap f).map ((↑) : I → ℝ)
  let ν : Measure ℝ := (volume.withDensity (fun t => ENNReal.ofReal ‖γ' t‖)).restrict I
  have hμ {S : Set ℝ} (hs : MeasurableSet S) : μ S = (μH[1] : Measure ℂ) (γ '' (I ∩ S)) := by
    rw [show μ S = _ from Measure.map_apply measurable_subtype_coe hs,
      Measure.comap_apply f he.injective (fun s h => he.measurableSet_image.mpr h) _
        (hs.preimage measurable_subtype_coe)]
    simp only [f, ← image_comp, Function.comp_def, ← Subtype.image_preimage_coe I S]
  have hν {S : Set ℝ} (hs : MeasurableSet S) : ν S = ∫⁻ t in I ∩ S, ENNReal.ofReal ‖γ' t‖ := by
    dsimp only [ν]
    rw [Measure.restrict_apply hs, withDensity_apply _ (hs.inter measurableSet_Icc), inter_comm]
  have hI (x y : ℝ) (hxy : Icc x y ⊆ I) :
      (μH[1] : Measure ℂ) (γ '' Icc x y) = ∫⁻ t in Icc x y, ENNReal.ofReal ‖γ' t‖ := by
    by_cases hh : x ≤ y
    · rw [hausdorffMeasure_one_image_Icc_eq_integral hh (hinj.mono hxy) (fun t ht => hd t (hxy ht)) (hc.mono hxy),
        intervalIntegral.integral_of_le hh, ← integral_Icc_eq_integral_Ioc,
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal ((hc.mono hxy).norm.integrableOn_compact isCompact_Icc)
          (Eventually.of_forall fun _ => norm_nonneg _)]
    · simp [Icc_eq_empty_of_lt (lt_of_not_ge hh)]
  have hfin : (μH[1] : Measure ℂ) (γ '' I) ≠ ⊤ := by
    by_cases h : a ≤ b
    · rw [hausdorffMeasure_one_image_Icc_eq_integral h hinj hd hc]; exact ENNReal.ofReal_ne_top
    · simp [I, Icc_eq_empty_of_lt (lt_of_not_ge h)]
  have heq : μ = ν := by
    apply Measure.ext_of_Icc'
    · intro x y _
      rw [hμ measurableSet_Icc]
      exact ((measure_mono (image_mono inter_subset_left)).trans_lt (lt_top_iff_ne_top.mpr hfin)).ne
    · intro x y _
      rw [hμ measurableSet_Icc, hν measurableSet_Icc]
      have hs : I ∩ Icc x y ⊆ I := inter_subset_left
      dsimp only [I] at hs ⊢
      rw [Icc_inter_Icc] at hs ⊢
      exact hI _ _ hs
  have h := (hμ hm).symm.trans ((congrArg (fun m : Measure ℝ => m T) heq).trans (hν hm))
  rwa [inter_eq_right.mpr (show T ⊆ I from hT)] at h

private lemma exterior_inverse_germ {p : ℂ[X]} {n : ℕ} (hn : 0 < n) (hp : p.Monic)
    (hd : p.natDegree = n) (hc : p.coeff (n - 1) = 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0 = 1 ∧ HasDerivAt G 0 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), p.eval (G t / t) = t⁻¹ ^ n := by
  let q := p.reverse
  have hq : q.eval 0 = 1 := by rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hp.leadingCoeff]
  have hq' : q.derivative.eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simpa [q, coeff_one_reverse, nextCoeff, hd, hn.ne'] using hc
  let B (u : ℂ) : ℂ := (q.eval u) ^ ((n : ℂ)⁻¹)
  have hB0 : B 0 = 1 := by simp [B, hq]
  have hsl : q.eval 0 ∈ Complex.slitPlane := by simp [hq]
  have hqA : AnalyticAt ℂ q.eval 0 := q.differentiable.analyticAt _
  have hBA : AnalyticAt ℂ B 0 := hqA.cpow analyticAt_const hsl
  have hBD : HasDerivAt B 0 0 := by
    simpa [B, hq'] using (q.hasDerivAt 0).cpow_const (c := (n : ℂ)⁻¹) hsl
  let F (u : ℂ) : ℂ := u / B u
  have hF0 : F 0 = 0 := by simp [F]
  have hFA : AnalyticAt ℂ F 0 := analyticAt_id.div hBA (by simp [hB0])
  have hFD : HasDerivAt F 1 0 := by
    simpa [F, hB0, Pi.div_def, id_def] using (hasDerivAt_id (0 : ℂ)).div hBD (by simp [hB0])
  have hFne : deriv F 0 ≠ 0 := hFD.deriv.trans_ne one_ne_zero
  let H := hFA.hasStrictDerivAt.localInverse F _ 0 hFne
  have hH0 : H 0 = 0 := by
    have h : H (F 0) = 0 := HasStrictFDerivAt.localInverse_apply_image ..
    rwa [hF0] at h
  have hHA : AnalyticAt ℂ H 0 := hF0 ▸ hFA.analyticAt_localInverse hFne
  have hInv : ∀ᶠ t in 𝓝 (0 : ℂ), F (H t) = t := by
    simpa only [hF0] using (hFA.hasStrictDerivAt.eventually_right_inverse hFne)
  let G (t : ℂ) : ℂ := (B (H t))⁻¹
  have hBA' : AnalyticAt ℂ B (H 0) := by rw [hH0]; exact hBA
  have hBD' : HasDerivAt B 0 (H 0) := by rw [hH0]; exact hBD
  have hbh : B (H 0) = 1 := by rw [hH0, hB0]
  refine ⟨G, (hBA'.comp hHA).inv (by simpa only [Function.comp_apply, hbh] using one_ne_zero),
    by simp [G, hbh], ?_, ?_⟩
  · simpa [G, Pi.inv_def, Function.comp_def] using (hBD'.comp 0 hHA.differentiableAt.hasDerivAt).inv (by simp [hbh])
  filter_upwards [hInv.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
  have htne : t ≠ 0 := ht0
  have hu : H t ≠ 0 := by intro h; rw [h, hF0] at ht; exact htne ht.symm
  have hBne : B (H t) ≠ 0 := by
    intro h; change H t / B (H t) = t at ht; rw [h, div_zero] at ht; exact htne ht.symm
  have hBpo : B (H t) ^ n = q.eval (H t) := by
    dsimp [B]; rw [← Complex.cpow_mul_nat, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Complex.cpow_one]
  have hid : G t / t = (H t)⁻¹ := by
    change (B (H t))⁻¹ / t = _
    conv_lhs => arg 2; rw [← ht]
    dsimp [F]; field_simp
  rw [hid]
  letI : Invertible (H t)⁻¹ := invertibleOfNonzero (inv_ne_zero hu)
  have hev := p.eval₂_reverse_mul_pow (RingHom.id ℂ) (H t)⁻¹
  simp only [invOf_eq_inv, inv_inv, eval₂_id, hd] at hev
  rw [← hev, ← hBpo, ← mul_pow]
  congr 1
  change H t / B (H t) = t at ht
  conv_rhs => rw [← ht, inv_div]
  exact (div_eq_mul_inv _ _).symm

private lemma extend_exterior_branch {p : ℂ[X]} {n : ℕ} (hn : 0 < n)
    (hcrit : ∀ z, p.derivative.eval z = 0 → ‖p.eval z‖ ≤ 1)
    {R : ℝ} (g : ℂ → ℂ) (hg : ContinuousOn g {w | R ≤ ‖w‖})
    (hpg : ∀ w, R ≤ ‖w‖ → p.eval (g w) = w ^ n) :
    ∃ φ : ℂ → ℂ, AnalyticOnNhd ℂ φ {w | 1 < ‖w‖} ∧
      (∀ w, 1 < ‖w‖ → p.eval (φ w) = w ^ n) ∧
      ∀ w, 1 < ‖w‖ → R ≤ ‖w‖ → φ w = g w := by
  let D : Set ℂ := {w : ℂ | 1 < ‖w‖}
  let P := D.restrictPreimage p.eval
  have hc : IsCoveringMap P := (p.isCoveringMapOn_eval.mono (s := _) (t := D) (by
    rintro _ h ⟨z, hz, rfl⟩; exact (not_lt_of_ge (hcrit z hz)) h)).isCoveringMap_restrictPreimage
  let scale (w : D) : ℝ := max 1 (R / ‖(w : ℂ)‖)
  have hwpo (w : D) : 0 < ‖(w : ℂ)‖ := zero_lt_one.trans w.property
  have hsc : Continuous scale := continuous_const.max
    (continuous_const.div (continuous_norm.comp continuous_subtype_val) fun w => (hwpo w).ne')
  let m (v : unitInterval × D) : ℝ := 1 + (1 - (v.1 : ℝ)) * (scale v.2 - 1)
  let T (v : unitInterval × D) : ℂ := (m v : ℂ) * (v.2 : ℂ)
  have hm (v : unitInterval × D) : 1 ≤ m v := by
    have h := mul_nonneg (sub_nonneg.mpr v.1.property.2) (sub_nonneg.mpr (le_max_left 1 (R / ‖(v.2 : ℂ)‖)))
    dsimp [m, scale]; linarith
  have hT : Continuous T := by dsimp [T, m]; fun_prop
  have hnm (v : unitInterval × D) : ‖T v‖ = m v * ‖(v.2 : ℂ)‖ := by
    simp [T, abs_of_pos (zero_lt_one.trans_le (hm v))]
  have hD (v : unitInterval × D) : T v ^ n ∈ D := by
    change 1 < ‖T v ^ n‖; rw [norm_pow, hnm]
    exact one_lt_pow₀ (v.2.property.trans_le (le_mul_of_one_le_left (hwpo v.2).le (hm v))) hn.ne'
  have hR (w : D) : R ≤ ‖T (0, w)‖ := by
    rw [hnm, show m (0, w) = scale w by simp [m]]
    exact (div_le_iff₀ (hwpo w)).mp (le_max_right _ _)
  let H : C(unitInterval × D, D) := ⟨fun v => ⟨T v ^ n, hD v⟩, (hT.pow n).subtype_mk _⟩
  let f (w : D) : p.eval ⁻¹' D := ⟨g (T (0, w)), by
    change p.eval (g _) ∈ D; rw [hpg _ (hR w)]; exact hD _⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact hg.comp_continuous (hT.comp (continuous_const.prodMk continuous_id)) hR
  let f' : C(D, p.eval ⁻¹' D) := ⟨f, hf⟩
  have h0 (w : D) : H (0, w) = P (f' w) := Subtype.ext (hpg _ (hR w)).symm
  let L := hc.liftHomotopy H f' h0
  have hl (v : unitInterval × D) : P (L v) = H v := congr_fun (hc.liftHomotopy_lifts H f' h0) v
  let Φ (w : D) : ℂ := L (1, w)
  have hΦ : Continuous Φ := continuous_subtype_val.comp (L.continuous.comp (continuous_const.prodMk continuous_id))
  let φ : ℂ → ℂ := fun w => if h : w ∈ D then Φ ⟨w, h⟩ else 0
  have hφ (w : D) : φ w = Φ w := dif_pos w.property
  have hCt : ContinuousOn φ D := continuousOn_iff_continuous_domRestrict.mpr (by
    convert hΦ using 1; ext w; exact hφ w)
  have hpro (w : ℂ) (hw : w ∈ D) : p.eval (φ w) = w ^ n := by
    rw [← Subtype.coe_mk w hw, hφ]; simpa [P, H, T, m, Φ] using congrArg Subtype.val (hl (1, ⟨w, hw⟩))
  refine ⟨φ, ?_, hpro, ?_⟩
  · intro w hw
    have hop : IsOpen D := isOpen_lt continuous_const continuous_norm
    have hder : p.derivative.eval (φ w) ≠ 0 := by
      intro h
      have h' := hcrit _ h
      rw [hpro w hw, norm_pow] at h'
      exact (one_lt_pow₀ hw hn.ne').not_ge h'
    have hA : AnalyticAt ℂ p.eval (φ w) := p.differentiable.analyticAt _
    have hne : deriv p.eval (φ w) ≠ 0 := (p.hasDerivAt _).deriv.trans_ne hder
    let j := hA.hasStrictDerivAt.localInverse p.eval _ _ hne
    have hj : AnalyticAt ℂ j (w ^ n) := hpro w hw ▸ hA.analyticAt_localInverse hne
    have hpow : AnalyticAt ℂ (fun u : ℂ => u ^ n) w := analyticAt_id.pow n
    apply (hj.comp (f := fun u : ℂ => u ^ n) hpow).congr
    filter_upwards [hop.mem_nhds hw, (hCt.continuousAt (hop.mem_nhds hw)).eventually
      (hA.hasStrictDerivAt.eventually_left_inverse hne)] with u hu hinv
    change j (u ^ n) = φ u
    rwa [← hpro u hu]
  · intro w hw hRw
    let u : D := ⟨w, hw⟩
    have hscale : scale u = 1 := max_eq_left ((div_le_one (hwpo u)).mpr hRw)
    have hTu (t : unitInterval) : T (t, u) = w := by simp [T, m, hscale, u]
    have eq := hc.const_of_comp (g := fun t : unitInterval => L (t, u))
      (L.continuous.comp (continuous_id.prodMk continuous_const)) (fun a b => by
        rw [hl, hl]; apply Subtype.ext; change T (a, u) ^ n = T (b, u) ^ n; rw [hTu, hTu]) 1 0
    change φ u = g w
    rw [hφ]; change (L (1, u)).val = g w
    rw [eq, show L (0, u) = f' u from hc.liftHomotopy_zero ..]
    exact congrArg g (hTu 0)

private lemma exterior_normalized_branch {p : ℂ[X]} {n : ℕ} (hn : 0 < n) (hp : p.Monic)
    (hd : p.natDegree = n) (hc : p.coeff (n - 1) = 0)
    (hcrit : ∀ z, p.derivative.eval z = 0 → ‖p.eval z‖ ≤ 1) :
    ∃ φ G : ℂ → ℂ, AnalyticOnNhd ℂ φ {w | 1 < ‖w‖} ∧
      (∀ w, 1 < ‖w‖ → p.eval (φ w) = w ^ n) ∧ AnalyticAt ℂ G 0 ∧ G 0 = 1 ∧
      HasDerivAt G 0 0 ∧ ∀ᶠ w in Bornology.cobounded ℂ, φ w = w * G w⁻¹ := by
  obtain ⟨G, hG, hG0, hG', hpow⟩ := exterior_inverse_germ hn hp hd hc
  let g (w : ℂ) := w * G w⁻¹
  have hev : ∀ᶠ w in Bornology.cobounded ℂ, ContinuousAt g w ∧ p.eval (g w) = w ^ n := by
    filter_upwards [tendsto_inv₀_cobounded.eventually hG.eventually_continuousAt,
      tendsto_inv₀_cobounded'.eventually hpow, eventually_cobounded_le_norm (E := ℂ) 1]
      with w h1 h2 hw
    have hw0 := norm_pos_iff.mp (zero_lt_one.trans_le hw)
    exact ⟨continuousAt_id.mul (h1.comp (continuousAt_inv₀ hw0)), by
      simpa [g, div_eq_mul_inv, mul_comm] using h2⟩
  obtain ⟨R, _, hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
  obtain ⟨φ, hφ, he, hφg⟩ := extend_exterior_branch hn hcrit g (R := R)
    (fun w hw => (hR hw).1.continuousWithinAt) (fun w hw => (hR hw).2)
  refine ⟨φ, G, hφ, he, hG, hG0, hG', ?_⟩
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 2, eventually_cobounded_le_norm (E := ℂ) R]
    with w hw hwR using hφg w (by linarith) hwR

private lemma exteriorBranchInj {p : ℂ[X]} {n : ℕ} (hn : 0 < n)
    (hcrit : ∀ z, p.derivative.eval z = 0 → ‖p.eval z‖ ≤ 1)
    {φ G : ℂ → ℂ} (hc : ContinuousOn φ {w | 1 < ‖w‖})
    (he : ∀ w, 1 < ‖w‖ → p.eval (φ w) = w ^ n)
    (hG : ContinuousAt G 0) (hG0 : G 0 = 1)
    (hinfty : ∀ᶠ w in Bornology.cobounded ℂ, φ w = w * G w⁻¹) :
    InjOn φ {w | 1 < ‖w‖} := by
  let D : Set ℂ := {w : ℂ | 1 < ‖w‖}
  have cov : IsCoveringMap (D.restrictPreimage p.eval) :=
    (p.isCoveringMapOn_eval.mono (t := D) (by
      rintro _ h ⟨z, hz, rfl⟩; exact (not_lt_of_ge (hcrit z hz)) h)).isCoveringMap_restrictPreimage
  let J := Ici (1 : ℝ)
  haveI : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  let W (w : ℂ) (r : ℝ) : ℂ := (r : ℂ) * w
  have hWD (w : D) (r : J) : W w r ∈ D := by
    change 1 < ‖(r.val : ℂ) * w.val‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le r.property)]
    exact w.property.trans_le (le_mul_of_one_le_left (norm_nonneg _) r.property)
  let F (w : D) (r : J) : p.eval ⁻¹' D := ⟨φ (W w r), by
    change 1 < ‖p.eval (φ _)‖; rw [he _ (hWD w r), norm_pow]; exact one_lt_pow₀ (hWD w r) hn.ne'⟩
  have hF (w : D) : Continuous (F w) := by
    apply Continuous.subtype_mk; apply hc.comp_continuous _ (hWD w); dsimp [W]; fun_prop
  have hlim (w : D) : Tendsto (fun r : ℝ => φ (W w r) / (r : ℂ)) atTop (𝓝 w.val) := by
    have hW : Tendsto (W w) atTop (Bornology.cobounded ℂ) := by
      apply tendsto_norm_atTop_iff_cobounded.mp
      apply (tendsto_id.atTop_mul_const (zero_lt_one.trans w.property)).congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      simp [W, abs_of_nonneg hr]
    have hGli := hG.tendsto.comp (tendsto_inv₀_cobounded.comp hW)
    have H : Tendsto (fun r => w.val * G (W w r)⁻¹) atTop (𝓝 w.val) := by simpa [hG0] using hGli.const_mul w.val
    apply H.congr'
    filter_upwards [hW.eventually hinfty, eventually_gt_atTop (0 : ℝ)] with r hr hr0
    rw [hr, eq_div_iff (Complex.ofReal_ne_zero.mpr hr0.ne')]; dsimp [W]; ring
  intro x hx y hy hxy
  let u : D := ⟨x, hx⟩
  let v : D := ⟨y, hy⟩
  have hpow : x ^ n = y ^ n := (he x hx).symm.trans ((congrArg p.eval hxy).trans (he y hy))
  have hmap : F u = F v := by
    apply cov.eq_of_comp_eq (hF u) (hF v) _ (⟨1, show (1 : ℝ) ≤ 1 from le_rfl⟩ : J)
    · apply Subtype.ext; simpa [F, W, u, v] using hxy
    · funext r; apply Subtype.ext
      change p.eval (φ (W u r)) = p.eval (φ (W v r))
      rw [he _ (hWD u r), he _ (hWD v r)]; simp [W, u, v, mul_pow, hpow]
  apply tendsto_nhds_unique_of_eventuallyEq (hlim u) (hlim v)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  exact congrArg (fun a : p.eval ⁻¹' D => a.val / (r : ℂ)) (congrFun hmap ⟨r, hr⟩)

private lemma exteriorBranchSurj {p : ℂ[X]} {n : ℕ} (hd : p.natDegree = n)
    (hn : 0 < n) {φ : ℂ → ℂ} (hi : InjOn φ {w | 1 < ‖w‖})
    (he : ∀ w, 1 < ‖w‖ → p.eval (φ w) = w ^ n) :
    SurjOn φ {w | 1 < ‖w‖} {z | 1 < ‖p.eval z‖} := by
  classical
  intro z hz
  let b := p.eval z
  have hb : 1 < ‖b‖ := hz
  have hb0 := norm_pos_iff.mp (zero_lt_one.trans hb)
  let T := (nthRoots n b).toFinset
  let U := (p - C b).roots.toFinset
  have hpri := Complex.isPrimitiveRoot_exp n hn.ne'
  have hc : T.card = n := by
    rw [show T.card = (nthRoots n b).card from Multiset.toFinset_card_of_nodup (hpri.nthRoots_nodup hb0)]
    rw [hpri.card_nthRoots, if_pos ⟨b ^ ((n : ℂ)⁻¹), by
      rw [← Complex.cpow_mul_nat, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Complex.cpow_one]⟩]
  have hpow {w} (hw : w ∈ T) : w ^ n = b := (mem_nthRoots hn).mp (Multiset.mem_toFinset.mp hw)
  have hD {w} (hw : w ∈ T) : 1 < ‖w‖ := by
    by_contra! h
    have H := pow_le_one₀ (norm_nonneg w) h (n := n)
    rw [← norm_pow, hpow hw] at H
    exact hb.not_ge H
  have hdeg : (p - C b).natDegree = n := by rw [Polynomial.natDegree_sub_C, hd]
  have hne : p - C b ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
  have hrt (y : ℂ) : y ∈ U ↔ p.eval y = b := by
    simp [U, Polynomial.mem_roots hne, Polynomial.IsRoot, sub_eq_zero]
  have hTU : T.image φ ⊆ U := by
    intro a ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
    exact (hrt _).mpr ((he _ (hD hw)).trans (hpow hw))
  have hcd : U.card ≤ (T.image φ).card := by
    rw [Finset.card_image_of_injOn (hi.mono (fun w hw => hD hw)), hc]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq hdeg)
  have heq := Finset.eq_of_subset_of_card_le hTU hcd
  obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp (heq.symm ▸ (hrt z).mpr rfl)
  exact ⟨w, hD hw, hwz⟩

private lemma normalized_exterior_map {p : ℂ[X]} {n : ℕ} (hn : 0 < n) (hp : p.Monic)
    (hd : p.natDegree = n) (hc : p.coeff (n - 1) = 0)
    (hcrit : ∀ z, p.derivative.eval z = 0 → ‖p.eval z‖ ≤ 1) :
    ∃ φ G : ℂ → ℂ, AnalyticOnNhd ℂ φ {w | 1 < ‖w‖} ∧
      BijOn φ {w | 1 < ‖w‖} {z | 1 < ‖p.eval z‖} ∧
      (∀ w, 1 < ‖w‖ → p.eval (φ w) = w ^ n) ∧ AnalyticAt ℂ G 0 ∧ G 0 = 1 ∧
      HasDerivAt G 0 0 ∧ ∀ᶠ w in Bornology.cobounded ℂ, φ w = w * G w⁻¹ := by
  obtain ⟨φ, G, hφ, he, hG, hG0, hG', hinfty⟩ := exterior_normalized_branch hn hp hd hc hcrit
  have hi := exteriorBranchInj hn hcrit hφ.continuousOn he hG.continuousAt hG0 hinfty
  refine ⟨φ, G, hφ, ⟨?_, hi, exteriorBranchSurj hd hn hi he⟩, he, hG, hG0, hG', hinfty⟩
  intro w hw; change 1 < ‖p.eval (φ w)‖; rw [he _ hw, norm_pow]; exact one_lt_pow₀ hw hn.ne'

private lemma exterior_level_perimeter {p : ℂ[X]} {n : ℕ} (hn : 0 < n) {φ : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ {w | 1 < ‖w‖})
    (hb : BijOn φ {w | 1 < ‖w‖} {z | 1 < ‖p.eval z‖})
    (he : ∀ w, 1 < ‖w‖ → p.eval (φ w) = w ^ n) {r : ℝ} (hr : 1 < r) :
    (μH[1] : Measure ℂ) {z : ℂ | ‖p.eval z‖ = r ^ n} =
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (r * ‖deriv φ (circleMap 0 r θ)‖) := by
  let W := circleMap 0 r
  let γ (θ : ℝ) := φ (W θ)
  let v (θ : ℝ) := deriv φ (W θ) * (W θ * Complex.I)
  have hrp := zero_lt_one.trans hr
  have hW (θ : ℝ) : ‖W θ‖ = r := by simp [W, circleMap_zero, abs_of_pos hrp]
  have hWin (θ : ℝ) : 1 < ‖W θ‖ := hr.trans_eq (hW θ).symm
  have hd (θ : ℝ) : HasDerivAt γ (v θ) θ :=
    ((hφ (W θ) (hWin θ)).differentiableAt.hasDerivAt).comp θ (hasDerivAt_circleMap 0 r θ)
  have hv : Continuous v := by
    apply continuous_iff_continuousAt.mpr; intro θ
    exact (((hφ _ (hWin θ)).deriv.continuousAt.comp
      (hasDerivAt_circleMap 0 r θ).continuousAt)).mul
        ((hasDerivAt_circleMap 0 r θ).continuousAt.mul continuousAt_const)
  have him : γ '' Ioc 0 (2 * Real.pi) = {z : ℂ | ‖p.eval z‖ = r ^ n} := by
    rw [show γ '' Ioc 0 (2 * Real.pi) = φ '' (W '' Ioc 0 (2 * Real.pi)) from (image_image ..).symm,
      show W '' Ioc 0 (2 * Real.pi) = Metric.sphere 0 r from
        (image_circleMap_Ioc 0 r).trans (by rw [abs_of_pos hrp])]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h : ‖w‖ = r := by simpa using hw
      change ‖p.eval (φ w)‖ = r ^ n
      rw [he _ (h.symm ▸ hr), norm_pow, h]
    · intro hz
      change ‖p.eval z‖ = r ^ n at hz
      obtain ⟨w, hw, rfl⟩ := hb.surjOn (show 1 < ‖p.eval z‖ from (one_lt_pow₀ hr hn.ne').trans_eq hz.symm)
      rw [he w hw, norm_pow] at hz
      exact ⟨w, by simpa using (pow_left_inj₀ (norm_nonneg _) hrp.le hn.ne').mp hz, rfl⟩
  have hsam {x y : ℝ} (h : γ x = γ y) : W x = W y :=
    hb.injOn (hWin x) (hWin y) h
  have piece {a b : ℝ} (hab : b - a < 2 * Real.pi) :
      (μH[1] : Measure ℂ) (γ '' Ioc a b) = ∫⁻ t in Ioc a b, ENNReal.ofReal ‖v t‖ := by
    apply curve_length_measurable (a := a) (b := b) _ (fun t _ => hd t)
      hv.continuousOn measurableSet_Ioc Ioc_subset_Icc_self
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ h
    exact eq_of_circleMap_eq hrp.ne' (abs_lt.mpr ⟨by linarith, by linarith⟩) (hsam h)
  have hg : Continuous γ := continuous_iff_continuousAt.mpr fun θ => (hd θ).continuousAt
  have hi : InjOn γ (Ioc 0 (2 * Real.pi)) := by
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ h
    exact eq_of_circleMap_eq hrp.ne' (abs_lt.mpr ⟨by linarith, by linarith⟩) (hsam h)
  let A := Ioc (0 : ℝ) Real.pi
  let B := Ioc Real.pi (2 * Real.pi)
  have hAB : A ∪ B = Ioc 0 (2 * Real.pi) := Ioc_union_Ioc_eq_Ioc Real.pi_pos.le (by linarith [Real.pi_pos])
  have hA : A ⊆ Ioc 0 (2 * Real.pi) := hAB ▸ subset_union_left
  have hB : B ⊆ Ioc 0 (2 * Real.pi) := hAB ▸ subset_union_right
  have hdis : Disjoint A B := disjoint_left.mpr fun _ h k => k.1.not_ge h.2
  have hdis' : Disjoint (γ '' A) (γ '' B) := by
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    exact disjoint_left.mp hdis hx ((hi (hB hy) (hA hx) heq) ▸ hy)
  rw [← him, ← hAB, image_union, measure_union hdis' (measurableSet_Ioc.image_of_continuousOn_injOn
    hg.continuousOn (hi.mono hB)), piece (a := 0) (b := Real.pi) (by linarith [Real.pi_pos]),
    piece (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos]), lintegral_union measurableSet_Ioc hdis]
  dsimp only [A, W]
  simp only [v, norm_mul, hW, Complex.norm_I, mul_one, mul_comm]
  rfl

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

/- ## Section 3: Holomorphic square root of `deriv φ`, Parseval lower bound, and `c_n = hInt / (2π i)` -/

private lemma isPreconnected_exterior (r₀ : ℝ) (hr₀ : 0 < r₀) :
    IsPreconnected {w : ℂ | r₀ < ‖w‖} := by
  let H : Set ℂ := {u : ℂ | Real.log r₀ < u.re}
  have hH_conv : Convex ℝ H := by
    intro u hu v hv a b ha hb hab
    change Real.log r₀ < (a • u + b • v).re
    simp only [Complex.smul_re, Complex.add_re, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]; exact hv
    · have hu' : a * Real.log r₀ < a * u.re := mul_lt_mul_of_pos_left hu ha_pos
      have hv' : b * Real.log r₀ ≤ b * v.re := mul_le_mul_of_nonneg_left hv.le hb
      have h1 : (a + b) * Real.log r₀ = Real.log r₀ := by rw [hab, one_mul]
      linarith
  have himg : Complex.exp '' H = {w : ℂ | r₀ < ‖w‖} := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      change r₀ < ‖Complex.exp u‖
      rw [Complex.norm_exp, ← Real.exp_log hr₀]
      exact Real.exp_lt_exp.mpr hu
    · intro hw
      change r₀ < ‖w‖ at hw
      have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (hr₀.trans hw).ne'
      refine ⟨Complex.log w, ?_, Complex.exp_log hw0⟩
      change Real.log r₀ < (Complex.log w).re
      rw [Complex.log_re]
      exact Real.log_lt_log hr₀ hw
  rw [← himg]
  exact hH_conv.isPreconnected.image Complex.exp Complex.continuous_exp.continuousOn

private lemma exterior_deriv_ne_zero {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ {w | 1 < ‖w‖})
    (he : ∀ w, 1 < ‖w‖ → p.eval (φ w) = w ^ n)
    {w : ℂ} (hw : 1 < ‖w‖) : deriv φ w ≠ 0 := by
  have hD_open : IsOpen {u : ℂ | 1 < ‖u‖} := isOpen_lt continuous_const continuous_norm
  have hcomp : HasDerivAt (fun u => p.eval (φ u))
      (p.derivative.eval (φ w) * deriv φ w) w :=
    (p.hasDerivAt (φ w)).comp w (hφ w hw).differentiableAt.hasDerivAt
  have heq : (fun u => p.eval (φ u)) =ᶠ[𝓝 w] (fun u => u ^ n) :=
    Filter.eventually_of_mem (hD_open.mem_nhds hw) (fun u hu => he u hu)
  have hpow : HasDerivAt (fun u : ℂ => u ^ n) ((n : ℂ) * w ^ (n - 1)) w :=
    hasDerivAt_pow n w
  have heq_deriv : p.derivative.eval (φ w) * deriv φ w = (n : ℂ) * w ^ (n - 1) :=
    (hcomp.congr_of_eventuallyEq heq.symm).unique hpow
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hw).ne'
  have hrhs : (n : ℂ) * w ^ (n - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hw0)
  intro hd0
  rw [hd0, mul_zero] at heq_deriv
  exact hrhs heq_deriv.symm

private lemma exists_exterior_deriv_sqrt {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    {φ G : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ {w | 1 < ‖w‖})
    (he : ∀ w, 1 < ‖w‖ → p.eval (φ w) = w ^ n)
    (hG : AnalyticAt ℂ G 0) (hG0 : G 0 = 1) (hG' : HasDerivAt G 0 0)
    (hinf : ∀ᶠ w in Bornology.cobounded ℂ, φ w = w * G w⁻¹)
    {r₀ : ℝ} (hr₀ : 1 ≤ r₀) :
    ∃ (g : ℂ → ℂ) (R₂ : ℝ), r₀ + 1 ≤ R₂ ∧
      DifferentiableOn ℂ g {w : ℂ | r₀ < ‖w‖} ∧
      (∀ w, r₀ < ‖w‖ → g w ^ 2 = deriv φ w) ∧
      (∀ w, R₂ ≤ ‖w‖ → g w = (deriv φ w) ^ (1 / 2 : ℂ)) ∧
      (∃ c : ℕ → ℂ, c 0 = 1 ∧ c 1 = 0 ∧
        (∀ w, r₀ < ‖w‖ → HasSum (fun k : ℕ => c k * w⁻¹ ^ k) (g w))) := by
  let D : Set ℂ := {w : ℂ | 1 < ‖w‖}
  have hD_open : IsOpen D := isOpen_lt continuous_const continuous_norm
  let f : ℂ → ℂ := deriv φ
  have hf_ana : AnalyticOnNhd ℂ f D := hφ.deriv
  have hf_diff : DifferentiableOn ℂ f D := hf_ana.differentiableOn
  have hf_ne : ∀ w ∈ D, f w ≠ 0 := fun w hw => exterior_deriv_ne_zero hn hφ he hw
  let h : ℂ → ℂ := fun z => deriv f z / f z
  have hh_diff : DifferentiableOn ℂ h D := (hf_diff.deriv hD_open).div hf_diff hf_ne
  have hh_cont : ContinuousOn h D := hh_diff.continuousOn
  have hh'_cont : ContinuousOn (deriv h) D := (hh_diff.deriv hD_open).continuousOn
  -- Asymptotic behavior via G₁ u := G u - u * deriv G u
  let G₁ : ℂ → ℂ := fun u => G u - u * deriv G u
  have hG₁_ana : AnalyticAt ℂ G₁ 0 := hG.sub (analyticAt_id.mul hG.deriv)
  have hG₁_0 : G₁ 0 = 1 := by simp [G₁, hG0]
  have hG₁_cont : ContinuousAt G₁ 0 := hG₁_ana.continuousAt
  obtain ⟨ρG, hρG_pos, hρG⟩ := Metric.mem_nhds_iff.mp
    ((hG.eventually_analyticAt).and (Metric.tendsto_nhds.mp hG₁_cont (1 / 2) (by norm_num)))
  obtain ⟨Rinf, _, hRinf⟩ := hasBasis_cobounded_norm.eventually_iff.mp hinf
  let R₂ : ℝ := max (r₀ + 1) (max (Rinf + 1) (2 * ρG⁻¹ + 2))
  have hR₂_r₀ : r₀ + 1 ≤ R₂ := le_max_left _ _
  have hR₂_Rinf : Rinf + 1 ≤ R₂ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR₂_ρG : 2 * ρG⁻¹ + 2 ≤ R₂ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hR₂_pos : 0 < R₂ := by linarith
  have hf_eq_G₁ : ∀ w : ℂ, R₂ ≤ ‖w‖ →
      f w = G₁ w⁻¹ ∧ ‖f w - 1‖ < 1 / 2 ∧ f w ∈ Complex.slitPlane := by
    intro w hw
    have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hR₂_pos hw
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
    have hw_inv_ball : w⁻¹ ∈ Metric.ball (0 : ℂ) ρG := by
      rw [Metric.mem_ball, dist_zero_right, norm_inv]
      have h1 : 2 * ρG⁻¹ < ‖w‖ := by linarith
      have h2 : ρG⁻¹ < ‖w‖ := by linarith [inv_pos.mpr hρG_pos]
      exact (inv_lt_comm₀ hw_pos hρG_pos).mpr h2
    have hG_w : AnalyticAt ℂ G w⁻¹ := (hρG hw_inv_ball).1
    have hφ_eq : φ =ᶠ[𝓝 w] (fun u => u * G u⁻¹) := by
      have hopen : IsOpen {u : ℂ | Rinf < ‖u‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds (show Rinf < ‖w‖ by linarith)] with u hu
      exact hRinf hu.le
    have hd_inv : HasDerivAt (fun u : ℂ => u⁻¹) (-(w ^ 2)⁻¹) w := hasDerivAt_inv hw_ne
    have hd_Ginv : HasDerivAt (fun u : ℂ => G u⁻¹) (deriv G w⁻¹ * (-(w ^ 2)⁻¹)) w :=
      hG_w.differentiableAt.hasDerivAt.comp w hd_inv
    have hd_prod : HasDerivAt (fun u : ℂ => u * G u⁻¹)
        (1 * G w⁻¹ + w * (deriv G w⁻¹ * (-(w ^ 2)⁻¹))) w :=
      (hasDerivAt_id w).mul hd_Ginv
    have hf_val : f w = G₁ w⁻¹ := by
      dsimp only [f]
      rw [hφ_eq.deriv_eq, hd_prod.deriv]
      dsimp only [G₁]
      field_simp [hw_ne]
      ring
    have hbd : ‖f w - 1‖ < 1 / 2 := by
      rw [hf_val, ← hG₁_0]
      simpa [Complex.dist_eq] using (hρG hw_inv_ball).2
    exact ⟨hf_val, hbd, mem_slitPlane_of_norm_sub_one_lt (by linarith)⟩
  let T : ℝ := max 2 (R₂ / r₀ + 1)
  have hT_ge1 : 1 ≤ T := by linarith [le_max_left 2 (R₂ / r₀ + 1)]
  let U₀ : Set ℂ := {w : ℂ | r₀ < ‖w‖}
  have hU₀_open : IsOpen U₀ := isOpen_lt continuous_const continuous_norm
  have hU₀_sub : U₀ ⊆ D := fun w hw => hr₀.trans_lt hw
  have hTw_slit : ∀ w ∈ U₀, f ((T : ℂ) * w) ∈ Complex.slitPlane := by
    intro w hw
    have hTw : R₂ ≤ ‖(T : ℂ) * w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hTr : R₂ / r₀ ≤ T := by linarith [le_max_right 2 (R₂ / r₀ + 1)]
      calc R₂ = (R₂ / r₀) * r₀ := by field_simp [(zero_lt_one.trans_le hr₀).ne']
        _ ≤ T * r₀ := mul_le_mul_of_nonneg_right hTr (zero_lt_one.trans_le hr₀).le
        _ ≤ T * ‖w‖ := mul_le_mul_of_nonneg_left hw.le (by linarith)
    exact (hf_eq_G₁ _ hTw).2.2
  let L : ℂ → ℂ := fun w =>
    Complex.log (f ((T : ℂ) * w)) - ∫ t in (1 : ℝ)..T, w * h ((t : ℂ) * w)
  have hL_deriv : ∀ w₀ ∈ U₀, HasDerivAt L (h w₀) w₀ := by
    intro w₀ hw₀
    let δ : ℝ := (‖w₀‖ - r₀) / 2
    have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hw₀)
    let K : Set ℂ := {z : ℂ | r₀ + δ ≤ ‖z‖ ∧ ‖z‖ ≤ T * (‖w₀‖ + δ)}
    have hK_sub : K ⊆ D := fun z hz => by dsimp [D]; linarith [hz.1]
    have hK_compact : IsCompact K := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) (T * (‖w₀‖ + δ))) ?_ ?_
      · exact (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
      · intro z hz; rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2
    obtain ⟨M₁, hM₁⟩ := hK_compact.exists_bound_of_continuousOn (hh_cont.mono hK_sub)
    obtain ⟨M₂, hM₂⟩ := hK_compact.exists_bound_of_continuousOn (hh'_cont.mono hK_sub)
    have hmemK : ∀ w ∈ Metric.ball w₀ δ, ∀ t ∈ Set.Icc (1 : ℝ) T, (t : ℂ) * w ∈ K := by
      intro w hw t ht
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hw_lo : r₀ + δ ≤ ‖w‖ := by
        have := norm_sub_norm_le w₀ w
        rw [norm_sub_rev] at this
        dsimp only [δ] at *; linarith
      have hw_hi : ‖w‖ ≤ ‖w₀‖ + δ := by
        have := norm_sub_norm_le w w₀
        linarith
      have hnorm : ‖(t : ℂ) * w‖ = t * ‖w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
      refine ⟨?_, ?_⟩
      · rw [hnorm]
        exact (by linarith : r₀ + δ ≤ 1 * (r₀ + δ)).trans
          (mul_le_mul ht.1 hw_lo (by linarith) (by linarith [ht.1]))
      · rw [hnorm]
        exact mul_le_mul ht.2 hw_hi (norm_nonneg w) (by linarith)
    let μ : Measure ℝ := volume.restrict (Set.Ioc (1 : ℝ) T)
    let F : ℂ → ℝ → ℂ := fun w t => w * h ((t : ℂ) * w)
    let F' : ℂ → ℝ → ℂ := fun w t => h ((t : ℂ) * w) + (t : ℂ) * w * deriv h ((t : ℂ) * w)
    have hball_nhds : Metric.ball w₀ δ ∈ nhds w₀ := Metric.ball_mem_nhds w₀ hδ_pos
    have hF_meas : ∀ᶠ w in nhds w₀, AEStronglyMeasurable (F w) μ := by
      filter_upwards [hball_nhds] with w hw
      have hcont : ContinuousOn (F w) (Set.Icc 1 T) := by
        refine continuousOn_const.mul (hh_cont.comp (by fun_prop) fun t ht => ?_)
        exact hK_sub (hmemK w hw t ht)
      exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hF_int : Integrable (F w₀) μ := by
      have hcont : ContinuousOn (F w₀) (Set.Icc 1 T) := by
        refine continuousOn_const.mul (hh_cont.comp (by fun_prop) fun t ht => ?_)
        exact hK_sub (hmemK w₀ (Metric.mem_ball_self hδ_pos) t ht)
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hF'_meas : AEStronglyMeasurable (F' w₀) μ := by
      have hcont : ContinuousOn (F' w₀) (Set.Icc 1 T) := by
        have h1 : ContinuousOn (fun t : ℝ => h ((t : ℂ) * w₀)) (Set.Icc 1 T) :=
          hh_cont.comp (by fun_prop) fun t ht => hK_sub (hmemK w₀ (Metric.mem_ball_self hδ_pos) t ht)
        have h2 : ContinuousOn (fun t : ℝ => deriv h ((t : ℂ) * w₀)) (Set.Icc 1 T) :=
          hh'_cont.comp (by fun_prop) fun t ht => hK_sub (hmemK w₀ (Metric.mem_ball_self hδ_pos) t ht)
        exact h1.add (((Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).mul h2)
      exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    let B : ℝ := M₁ + T * (‖w₀‖ + δ) * M₂
    have h_bound : ∀ᵐ t ∂μ, ∀ w ∈ Metric.ball w₀ δ, ‖F' w t‖ ≤ B := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht w hw => ?_
      have hmem := hmemK w hw t (Ioc_subset_Icc_self ht)
      have h1 : ‖h ((t : ℂ) * w)‖ ≤ M₁ := hM₁ _ hmem
      have h2 : ‖deriv h ((t : ℂ) * w)‖ ≤ M₂ := hM₂ _ hmem
      have htw_le : ‖(t : ℂ) * w‖ ≤ T * (‖w₀‖ + δ) := hmem.2
      calc ‖h ((t : ℂ) * w) + (t : ℂ) * w * deriv h ((t : ℂ) * w)‖
          ≤ ‖h ((t : ℂ) * w)‖ + ‖(t : ℂ) * w * deriv h ((t : ℂ) * w)‖ := norm_add_le _ _
        _ = ‖h ((t : ℂ) * w)‖ + ‖(t : ℂ) * w‖ * ‖deriv h ((t : ℂ) * w)‖ := by rw [norm_mul]
        _ ≤ M₁ + T * (‖w₀‖ + δ) * M₂ := by
            have hM2_nn : 0 ≤ M₂ := (norm_nonneg _).trans h2
            gcongr
    have hbound_int : Integrable (fun _ : ℝ => B) μ := continuous_const.integrableOn_Ioc
    have hdiff_ae : ∀ᵐ t ∂μ, ∀ w ∈ Metric.ball w₀ δ, HasDerivAt (F · t) (F' w t) w := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht w hw => ?_
      have hmem := hK_sub (hmemK w hw t (Ioc_subset_Icc_self ht))
      have hhd : HasDerivAt h (deriv h ((t : ℂ) * w)) ((t : ℂ) * w) :=
        (hh_diff.differentiableAt (hD_open.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun u : ℂ => (t : ℂ) * u) (t : ℂ) w := by
        simpa using (hasDerivAt_id w).const_mul (t : ℂ)
      have hmul := (hasDerivAt_id w).mul (hhd.comp w hlin)
      exact hmul.congr_deriv (by dsimp only [F', Function.comp_apply, id_eq]; ring)
    have hint_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_nhds hF_meas hF_int
      hF'_meas h_bound hbound_int hdiff_ae).2
    have hftc : ∫ t in (1 : ℝ)..T, F' w₀ t = (T : ℂ) * h ((T : ℂ) * w₀) - h w₀ := by
      let Gt : ℝ → ℂ := fun t => (t : ℂ) * h ((t : ℂ) * w₀)
      have hGt : ∀ t ∈ Set.uIcc (1 : ℝ) T, HasDerivAt Gt (F' w₀ t) t := by
        intro t ht
        rw [Set.uIcc_of_le hT_ge1] at ht
        have hmem := hK_sub (hmemK w₀ (Metric.mem_ball_self hδ_pos) t ht)
        have hhd : HasDerivAt h (deriv h ((t : ℂ) * w₀)) ((t : ℂ) * w₀) :=
          (hh_diff.differentiableAt (hD_open.mem_nhds hmem)).hasDerivAt
        have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * w₀) w₀ t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w₀
        have hcomp := (hhd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
        have hcomp' : HasDerivAt (fun s : ℝ => h ((s : ℂ) * w₀)) (deriv h ((t : ℂ) * w₀) * w₀) t :=
          hcomp.congr_deriv (by simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring)
        have hGt' := Complex.ofRealCLM.hasDerivAt (x := t) |>.mul hcomp'
        exact hGt'.congr_deriv (by simp only [F', Complex.ofRealCLM_apply, Complex.ofReal_one]; ring)
      have hF'c : ContinuousOn (F' w₀) (Set.uIcc 1 T) := by
        rw [Set.uIcc_of_le hT_ge1]
        have h1 : ContinuousOn (fun t : ℝ => h ((t : ℂ) * w₀)) (Set.Icc 1 T) :=
          hh_cont.comp (by fun_prop) fun t ht => hK_sub (hmemK w₀ (Metric.mem_ball_self hδ_pos) t ht)
        have h2 : ContinuousOn (fun t : ℝ => deriv h ((t : ℂ) * w₀)) (Set.Icc 1 T) :=
          hh'_cont.comp (by fun_prop) fun t ht => hK_sub (hmemK w₀ (Metric.mem_ball_self hδ_pos) t ht)
        exact h1.add (((Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).mul h2)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGt hF'c.intervalIntegrable]
      simp [Gt]
    have hint_deriv' : HasDerivAt (fun w => ∫ t in (1 : ℝ)..T, w * h ((t : ℂ) * w))
        ((T : ℂ) * h ((T : ℂ) * w₀) - h w₀) w₀ := by
      rw [intervalIntegral.integral_of_le hT_ge1] at hftc
      rw [← hftc]
      exact hint_deriv.congr_of_eventuallyEq
        (Eventually.of_forall fun w => intervalIntegral.integral_of_le hT_ge1)
    have hlog_deriv : HasDerivAt (fun w => Complex.log (f ((T : ℂ) * w)))
        ((T : ℂ) * h ((T : ℂ) * w₀)) w₀ := by
      have hTw_mem : (T : ℂ) * w₀ ∈ D := by
        change 1 < ‖(T : ℂ) * w₀‖
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact (hr₀.trans_lt hw₀).trans_le (le_mul_of_one_le_left (norm_nonneg _) hT_ge1)
      have hfT : HasDerivAt f (deriv f ((T : ℂ) * w₀)) ((T : ℂ) * w₀) :=
        (hf_diff.differentiableAt (hD_open.mem_nhds hTw_mem)).hasDerivAt
      have hlin : HasDerivAt (fun w : ℂ => (T : ℂ) * w) (T : ℂ) w₀ := by
        simpa using (hasDerivAt_id w₀).const_mul (T : ℂ)
      have hc := (hfT.comp w₀ hlin).clog (hTw_slit w₀ hw₀)
      exact hc.congr_deriv (by dsimp only [h, Function.comp_apply]; ring)
    exact (hlog_deriv.sub hint_deriv').congr_deriv (by ring)
  -- Show f w * Complex.exp (-L w) = 1 on U₀
  have hE_const : ∀ w ∈ U₀, f w * Complex.exp (-L w) = 1 := by
    let E : ℂ → ℂ := fun w => f w * Complex.exp (-L w)
    have hE_diff : DifferentiableOn ℂ E U₀ := fun w hw =>
      ((hf_diff.differentiableAt (hD_open.mem_nhds (hU₀_sub hw))).mul
        ((hL_deriv w hw).differentiableAt.neg.cexp)).differentiableWithinAt
    have hE_deriv : U₀.EqOn (deriv E) 0 := by
      intro w hw
      have hf_at : HasDerivAt f (deriv f w) w := (hf_diff.differentiableAt (hD_open.mem_nhds (hU₀_sub hw))).hasDerivAt
      have hL_at := hL_deriv w hw
      have hE_at : HasDerivAt E (deriv f w * Complex.exp (-L w) + f w * (Complex.exp (-L w) * (-h w))) w :=
        hf_at.mul hL_at.neg.cexp
      rw [hE_at.deriv]
      have hf0 := hf_ne w (hU₀_sub hw)
      dsimp only [h]
      field_simp [hf0]
      simp only [Pi.zero_apply]
      ring
    have hR₂_mem : (R₂ : ℂ) ∈ U₀ := by
      change r₀ < ‖(R₂ : ℂ)‖
      rw [Complex.norm_real, Real.norm_of_nonneg hR₂_pos.le]
      linarith
    have hL_R₂ : L (R₂ : ℂ) = Complex.log (f (R₂ : ℂ)) := by
      have hgt : ∀ t ∈ Set.uIcc (1 : ℝ) T,
          HasDerivAt (fun s : ℝ => Complex.log (f ((s : ℂ) * (R₂ : ℂ))))
            ((R₂ : ℂ) * h ((t : ℂ) * (R₂ : ℂ))) t := by
        intro t ht
        rw [Set.uIcc_of_le hT_ge1] at ht
        have htR : R₂ ≤ ‖(t : ℂ) * (R₂ : ℂ)‖ := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]),
            Real.norm_of_nonneg hR₂_pos.le]
          exact le_mul_of_one_le_left hR₂_pos.le ht.1
        have hmem : (t : ℂ) * (R₂ : ℂ) ∈ D := by change 1 < ‖_‖; linarith
        have hf_at : HasDerivAt f (deriv f ((t : ℂ) * (R₂ : ℂ))) ((t : ℂ) * (R₂ : ℂ)) :=
          (hf_diff.differentiableAt (hD_open.mem_nhds hmem)).hasDerivAt
        have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * (R₂ : ℂ)) (R₂ : ℂ) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (R₂ : ℂ)
        have hcomp := (hf_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
        have hcomp' : HasDerivAt (fun s : ℝ => f ((s : ℂ) * (R₂ : ℂ)))
            (deriv f ((t : ℂ) * (R₂ : ℂ)) * (R₂ : ℂ)) t :=
          hcomp.congr_deriv (by simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring)
        have hc := ((Complex.hasDerivAt_log (hf_eq_G₁ _ htR).2.2).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
          t hcomp'
        exact hc.congr_deriv (by simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; dsimp only [h]; ring)
      have hcont_i : ContinuousOn (fun t : ℝ => (R₂ : ℂ) * h ((t : ℂ) * (R₂ : ℂ))) (Set.uIcc 1 T) := by
        rw [Set.uIcc_of_le hT_ge1]
        refine continuousOn_const.mul (hh_cont.comp (by fun_prop) fun t ht => ?_)
        change 1 < ‖(t : ℂ) * (R₂ : ℂ)‖
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]),
          Real.norm_of_nonneg hR₂_pos.le]
        exact (by linarith : 1 < R₂).trans_le (le_mul_of_one_le_left hR₂_pos.le ht.1)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hgt hcont_i.intervalIntegrable
      dsimp only [L]
      rw [hftc]
      simp
    have hE_R₂ : E (R₂ : ℂ) = 1 := by
      dsimp only [E]
      rw [hL_R₂, Complex.exp_neg, Complex.exp_log (hf_ne _ (hU₀_sub hR₂_mem)),
        mul_inv_cancel₀ (hf_ne _ (hU₀_sub hR₂_mem))]
    intro w hw
    exact (hU₀_open.is_const_of_deriv_eq_zero (isPreconnected_exterior r₀ (zero_lt_one.trans_le hr₀))
      hE_diff hE_deriv hw hR₂_mem).trans hE_R₂
  let g : ℂ → ℂ := fun w => Complex.exp (L w / 2)
  refine ⟨g, R₂, hR₂_r₀, ?_, ?_, ?_, ?_⟩
  · intro w hw
    exact ((hL_deriv w hw).differentiableAt.div_const 2 |>.cexp).differentiableWithinAt
  · intro w hw
    have hsq : g w ^ 2 = Complex.exp (L w) := by
      dsimp only [g]
      rw [sq, ← Complex.exp_add, add_halves]
    have hE := hE_const w hw
    have hexp_ne : Complex.exp (-L w) ≠ 0 := Complex.exp_ne_zero _
    rw [hsq]
    calc Complex.exp (L w) = (Complex.exp (-L w))⁻¹ := by rw [Complex.exp_neg, inv_inv]
      _ = f w := by
          exact (eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hE)).symm
  · intro w hw
    have hw_U₀ : w ∈ U₀ := by change r₀ < ‖w‖; linarith
    have hsq : g w ^ 2 = f w := by
      have h1 : g w ^ 2 = Complex.exp (L w) := by dsimp only [g]; rw [sq, ← Complex.exp_add, add_halves]
      have hE := hE_const w hw_U₀
      rw [h1, show Complex.exp (L w) = (Complex.exp (-L w))⁻¹ by rw [Complex.exp_neg, inv_inv]]
      exact (eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hE)).symm
    have hg_ne : g w ≠ 0 := Complex.exp_ne_zero _
    -- Actually prove L w = Complex.log (f w) for R₂ ≤ ‖w‖ directly!
    have hL_w : L w = Complex.log (f w) := by
      have hgt : ∀ t ∈ Set.uIcc (1 : ℝ) T,
          HasDerivAt (fun s : ℝ => Complex.log (f ((s : ℂ) * w)))
            (w * h ((t : ℂ) * w)) t := by
        intro t ht
        rw [Set.uIcc_of_le hT_ge1] at ht
        have htR : R₂ ≤ ‖(t : ℂ) * w‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
          exact hw.trans (le_mul_of_one_le_left (norm_nonneg _) ht.1)
        have hmem : (t : ℂ) * w ∈ D := by change 1 < ‖_‖; linarith
        have hf_at : HasDerivAt f (deriv f ((t : ℂ) * w)) ((t : ℂ) * w) :=
          (hf_diff.differentiableAt (hD_open.mem_nhds hmem)).hasDerivAt
        have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
        have hcomp := (hf_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
        have hcomp' : HasDerivAt (fun s : ℝ => f ((s : ℂ) * w))
            (deriv f ((t : ℂ) * w) * w) t :=
          hcomp.congr_deriv (by simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring)
        have hc := ((Complex.hasDerivAt_log (hf_eq_G₁ _ htR).2.2).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
          t hcomp'
        exact hc.congr_deriv (by simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; dsimp only [h]; ring)
      have hcont_i : ContinuousOn (fun t : ℝ => w * h ((t : ℂ) * w)) (Set.uIcc 1 T) := by
        rw [Set.uIcc_of_le hT_ge1]
        refine continuousOn_const.mul (hh_cont.comp (by fun_prop) fun t ht => ?_)
        change 1 < ‖(t : ℂ) * w‖
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
        exact (by linarith : 1 < R₂).trans_le (hw.trans (le_mul_of_one_le_left (norm_nonneg _) ht.1))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hgt hcont_i.intervalIntegrable
      dsimp only [L]
      rw [hftc]
      simp
    dsimp only [g]
    rw [hL_w, Complex.cpow_def_of_ne_zero (hf_ne _ (hU₀_sub hw_U₀)), div_eq_mul_inv, one_div]
  · -- Taylor series of H u = if u = 0 then 1 else g u⁻¹ on Metric.ball 0 r₀⁻¹
    let H : ℂ → ℂ := fun u => if u = 0 then 1 else g u⁻¹
    let H₀ : ℂ → ℂ := fun u => (G₁ u) ^ (1 / 2 : ℂ)
    have hH₀_ana : AnalyticAt ℂ H₀ 0 :=
      hG₁_ana.cpow analyticAt_const (by simp [hG₁_0])
    have hH_eq_H₀ : H =ᶠ[𝓝 (0 : ℂ)] H₀ := by
      change ∀ᶠ u in 𝓝 (0 : ℂ), H u = H₀ u
      rw [Metric.eventually_nhds_iff]
      refine ⟨R₂⁻¹, inv_pos.mpr hR₂_pos, fun u hu => ?_⟩
      by_cases hu0 : u = 0
      · subst hu0; simp [H, H₀, hG₁_0]
      · have hu_inv : R₂ ≤ ‖u⁻¹‖ := by
          rw [dist_zero_right] at hu
          rw [norm_inv]
          exact (le_inv_comm₀ hR₂_pos (norm_pos_iff.mpr hu0)).mpr hu.le
        have hu_inv_U₀ : u⁻¹ ∈ U₀ := by change r₀ < ‖u⁻¹‖; linarith
        have hL_inv : g u⁻¹ = (f u⁻¹) ^ (1 / 2 : ℂ) := by
          have hgt : ∀ t ∈ Set.uIcc (1 : ℝ) T,
              HasDerivAt (fun s : ℝ => Complex.log (f ((s : ℂ) * u⁻¹)))
                (u⁻¹ * h ((t : ℂ) * u⁻¹)) t := by
            intro t ht
            rw [Set.uIcc_of_le hT_ge1] at ht
            have htR : R₂ ≤ ‖(t : ℂ) * u⁻¹‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
              exact hu_inv.trans (le_mul_of_one_le_left (norm_nonneg _) ht.1)
            have hmem : (t : ℂ) * u⁻¹ ∈ D := by change 1 < ‖_‖; linarith
            have hf_at : HasDerivAt f (deriv f ((t : ℂ) * u⁻¹)) ((t : ℂ) * u⁻¹) :=
              (hf_diff.differentiableAt (hD_open.mem_nhds hmem)).hasDerivAt
            have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * u⁻¹) u⁻¹ t := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u⁻¹
            have hcomp := (hf_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
            have hcomp' : HasDerivAt (fun s : ℝ => f ((s : ℂ) * u⁻¹))
                (deriv f ((t : ℂ) * u⁻¹) * u⁻¹) t :=
              hcomp.congr_deriv (by simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring)
            have hc := (Complex.hasDerivAt_log (hf_eq_G₁ _ htR).2.2).scomp t hcomp'
            exact hc.congr_deriv (by dsimp only [h, Function.comp_apply]; simp only [smul_eq_mul]; ring)
          have hcont_i : ContinuousOn (fun t : ℝ => u⁻¹ * h ((t : ℂ) * u⁻¹)) (Set.uIcc 1 T) := by
            rw [Set.uIcc_of_le hT_ge1]
            refine continuousOn_const.mul (hh_cont.comp (by fun_prop) fun t ht => ?_)
            change 1 < ‖(t : ℂ) * u⁻¹‖
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
            exact (by linarith : 1 < R₂).trans_le (hu_inv.trans (le_mul_of_one_le_left (norm_nonneg _) ht.1))
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hgt hcont_i.intervalIntegrable
          have hLu : L u⁻¹ = Complex.log (f u⁻¹) := by dsimp only [L]; rw [hftc]; simp
          dsimp only [g]
          rw [hLu, Complex.cpow_def_of_ne_zero (hf_ne _ (hU₀_sub hu_inv_U₀)), div_eq_mul_inv, one_div]
        simp only [H, if_neg hu0, H₀]
        rw [hL_inv, (hf_eq_G₁ u⁻¹ hu_inv).1, inv_inv]
    have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 r₀⁻¹) := by
      intro u hu
      by_cases hu0 : u = 0
      · subst hu0; exact (hH₀_ana.congr hH_eq_H₀.symm).differentiableAt.differentiableWithinAt
      · rw [Metric.mem_ball, dist_zero_right] at hu
        have hu_inv : r₀ < ‖u⁻¹‖ := by
          rw [norm_inv]
          exact (lt_inv_comm₀ (zero_lt_one.trans_le hr₀) (norm_pos_iff.mpr hu0)).mpr hu
        have hg_at : DifferentiableAt ℂ g u⁻¹ := by
          have hd := hL_deriv u⁻¹ hu_inv
          exact (hd.differentiableAt.div_const 2).cexp
        have hcomp : DifferentiableAt ℂ (fun x => g x⁻¹) u := hg_at.comp u (differentiableAt_inv hu0)
        exact (hcomp.congr_of_eventuallyEq ((eventually_ne_nhds hu0).mono fun x hx => by simp [H, hx])).differentiableWithinAt
    let c : ℕ → ℂ := fun k => (k.factorial : ℂ)⁻¹ * iteratedDeriv k H 0
    have hG'0 : deriv G 0 = 0 := hG'.deriv
    have hmul_d : HasDerivAt (fun u : ℂ => u * deriv G u) 0 0 := by
      have h1 : HasDerivAt (fun u : ℂ => u) (1 : ℂ) 0 := hasDerivAt_id (0 : ℂ)
      have h2 : HasDerivAt (deriv G) (deriv (deriv G) 0) 0 := hG.deriv.differentiableAt.hasDerivAt
      exact (h1.mul h2).congr_deriv (by simp [hG'0])
    have hG₁_d : HasDerivAt G₁ 0 0 := (hG'.sub hmul_d).congr_deriv (by simp)
    have hH₀_d : HasDerivAt H₀ 0 0 := by
      simpa [H₀] using hG₁_d.cpow_const (by simp [hG₁_0])
    have hH_d : HasDerivAt H 0 0 := hH₀_d.congr_of_eventuallyEq hH_eq_H₀
    have hc1 : c 1 = 0 := by simp [c, iteratedDeriv_one, hH_d.deriv]
    refine ⟨c, by simp [c, H], hc1, fun w hw => ?_⟩
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp ((zero_lt_one.trans_le hr₀).trans hw).ne'
    have hbal : w⁻¹ ∈ Metric.ball (0 : ℂ) r₀⁻¹ := by
      rw [Metric.mem_ball, dist_zero_right, norm_inv]
      exact inv_strictAnti₀ (zero_lt_one.trans_le hr₀) hw
    have hsum := Complex.hasSum_taylorSeries_on_ball hH_diff hbal
    have hHw : H w⁻¹ = g w := by simp [H, hw0]
    rw [hHw] at hsum
    simpa only [c, sub_zero, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hsum


private lemma parseval_exterior_lower_range {g : ℂ → ℂ} {φ : ℂ → ℂ} {c : ℕ → ℂ}
    (N : ℕ) {r₀ r : ℝ} (hr₀ : 1 ≤ r₀) (hr : r₀ < r)
    (hg_sq : ∀ w, r₀ < ‖w‖ → g w ^ 2 = deriv φ w)
    (hc0 : c 0 = 1)
    (hsum : ∀ w, r₀ < ‖w‖ → HasSum (fun k : ℕ => c k * w⁻¹ ^ k) (g w)) :
    2 * Real.pi * (1 + ∑ j ∈ Finset.range N, ‖c (j + 2)‖ ^ 2 / r ^ (2 * (j + 2))) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), r * ‖deriv φ (circleMap 0 r θ)‖ := by
  have hrp : 0 < r := (zero_lt_one.trans_le hr₀).trans hr
  let b : ℕ → ℂ := fun k => c k / (r : ℂ) ^ k
  have hb_sum : Summable (fun k => ‖b k‖) := by
    let r' : ℝ := (r₀ + r) / 2
    have hr'0 : r₀ < r' := by dsimp [r']; linarith
    have hr'r : r' < r := by dsimp [r']; linarith
    have hr'p : 0 < r' := (zero_lt_one.trans_le hr₀).trans hr'0
    have hr'c : r₀ < ‖(r' : ℂ)‖ := by simpa [Complex.norm_real, Real.norm_of_nonneg hr'p.le] using hr'0
    have hlim0 : Tendsto (fun k : ℕ => c k * (r' : ℂ)⁻¹ ^ k) atTop (𝓝 0) :=
      (hsum (r' : ℂ) hr'c).summable.tendsto_atTop_zero
    have hbdd : ∃ M : ℝ, ∀ k : ℕ, ‖c k * (r' : ℂ)⁻¹ ^ k‖ ≤ M := by
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim0 1 one_pos
      let M := (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩
        (fun k => ‖c k * (r' : ℂ)⁻¹ ^ k‖)
      refine ⟨max M 1, fun k => ?_⟩
      by_cases hk : k < N₀ + 1
      · exact (Finset.le_sup' (fun j => ‖c j * (r' : ℂ)⁻¹ ^ j‖) (Finset.mem_range.mpr hk)).trans
          (le_max_left _ _)
      · have hkn : N₀ ≤ k := by omega
        have hk1 : dist (c k * (r' : ℂ)⁻¹ ^ k) 0 < 1 := hN₀ k hkn
        rw [dist_zero_right] at hk1
        exact hk1.le.trans (le_max_right _ _)
    obtain ⟨M, hM⟩ := hbdd
    have hq_pos : 0 < r' / r := div_pos hr'p hrp
    have hq_lt : r' / r < 1 := (div_lt_one hrp).mpr hr'r
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left M)
    dsimp only [b]
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hrp.le]
    have hk_eq : ‖c k‖ / r ^ k = ‖c k * (r' : ℂ)⁻¹ ^ k‖ * (r' / r) ^ k := by
      rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr'p.le,
        mul_assoc, ← mul_pow, div_eq_mul_inv r' r, inv_mul_cancel_left₀ hr'p.ne', inv_pow, ← div_eq_mul_inv]
    rw [hk_eq]
    exact mul_le_mul_of_nonneg_right (hM k) (pow_nonneg hq_pos.le k)
  have hg_circ : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun k : ℕ => b k * z ^ k) (g ((r : ℂ) / z)) := by
    intro z hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
    have hrz : r₀ < ‖(r : ℂ) / z‖ := by simpa [norm_div, hz, abs_of_pos hrp] using hr
    convert hsum ((r : ℂ) / z) hrz using 1
    funext k; dsimp only [b]; rw [inv_div, div_pow]; ring
  have hE := circle_power_series_energy hb_sum hg_circ
  have hsc : Real.circleAverage (fun z => ‖g ((r : ℂ) / z)‖ ^ 2) 0 1 =
      Real.circleAverage (fun w => ‖g w‖ ^ 2) 0 r := by
    simp only [div_eq_mul_inv]
    change Real.circleAverage ((fun z : ℂ => ‖g ((r : ℂ) * z)‖ ^ 2) ·⁻¹) 0 1 = _
    rw [Real.circleAverage_zero_one_congr_inv (f := fun z : ℂ => ‖g ((r : ℂ) * z)‖ ^ 2)]
    rw [Real.circleAverage_eq_circleAverage_zero_one (f := fun w => ‖g w‖ ^ 2) (c := 0) (R := r)]
    simp only [add_zero]
  rw [hsc] at hE
  have havg_eq : Real.circleAverage (fun w => ‖g w‖ ^ 2) 0 r =
      Real.circleAverage (fun w => ‖deriv φ w‖) 0 r := by
    refine Real.circleAverage_congr_sphere fun w hw => ?_
    have hwn : ‖w‖ = r := by simpa [abs_of_pos hrp] using hw
    have hw_r₀ : r₀ < ‖w‖ := hwn.symm ▸ hr
    rw [← norm_pow, hg_sq w hw_r₀]
  rw [havg_eq] at hE
  have hb_term : ∀ k : ℕ, ‖b k‖ ^ 2 = ‖c k‖ ^ 2 / r ^ (2 * k) := fun k => by
    simp only [b, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hrp.le, div_pow, ← pow_mul, mul_comm k 2]
  let T0 : Finset ℕ := (Finset.range N).image (fun j => j + 2)
  have h0_not : 0 ∉ T0 := by
    simp only [T0, Finset.mem_image, Finset.mem_range]
    rintro ⟨j, _, hj⟩
    omega
  have hsum_T : ∑ k ∈ insert 0 T0, ‖b k‖ ^ 2 =
      1 + ∑ j ∈ Finset.range N, ‖c (j + 2)‖ ^ 2 / r ^ (2 * (j + 2)) := by
    rw [Finset.sum_insert h0_not, hb_term 0]
    have h0_eq : ‖c 0‖ ^ 2 / r ^ (2 * 0) = 1 := by simp [hc0]
    rw [h0_eq]
    congr 1
    rw [Finset.sum_image (fun a _ b _ h => by omega)]
    exact Finset.sum_congr rfl fun j _ => hb_term (j + 2)
  have h0n : 1 + ∑ j ∈ Finset.range N, ‖c (j + 2)‖ ^ 2 / r ^ (2 * (j + 2)) ≤
      Real.circleAverage (fun w => ‖deriv φ w‖) 0 r := by
    rw [← hsum_T, ← hE.tsum_eq]
    exact hE.summable.sum_le_tsum _ (fun k _ => sq_nonneg _)
  have havg_def : Real.circleAverage (fun w => ‖deriv φ w‖) 0 r =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv φ (circleMap 0 r θ)‖ := by
    simp [Real.circleAverage, smul_eq_mul]
  rw [havg_def] at h0n
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  have hint_ge : 2 * Real.pi * (1 + ∑ j ∈ Finset.range N, ‖c (j + 2)‖ ^ 2 / r ^ (2 * (j + 2))) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv φ (circleMap 0 r θ)‖ := by
    calc 2 * Real.pi * (1 + ∑ j ∈ Finset.range N, ‖c (j + 2)‖ ^ 2 / r ^ (2 * (j + 2)))
        ≤ 2 * Real.pi * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv φ (circleMap 0 r θ)‖) :=
          mul_le_mul_of_nonneg_left h0n h2pi_pos.le
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv φ (circleMap 0 r θ)‖ := by
          field_simp [h2pi_pos.ne']
  have hint_mul : ∫ θ in (0 : ℝ)..(2 * Real.pi), r * ‖deriv φ (circleMap 0 r θ)‖ =
      r * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv φ (circleMap 0 r θ)‖ :=
    intervalIntegral.integral_const_mul _ _
  have hint_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv φ (circleMap 0 r θ)‖ :=
    intervalIntegral.integral_nonneg h2pi_pos.le (fun θ _ => norm_nonneg _)
  rw [hint_mul]
  calc 2 * Real.pi * (1 + ∑ j ∈ Finset.range N, ‖c (j + 2)‖ ^ 2 / r ^ (2 * (j + 2)))
      ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv φ (circleMap 0 r θ)‖ := hint_ge
    _ ≤ r * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv φ (circleMap 0 r θ)‖ :=
        le_mul_of_one_le_left hint_nn (by linarith)

/- ## Section 4: Rescaled lemniscate limit as r → 1⁺ -/

private noncomputable def gridPt (a b : ℝ) (M : ℕ) (i : ℕ) : ℝ :=
  a + ((i : ℝ) / (M : ℝ)) * (b - a)

private lemma gridPt_zero (a b : ℝ) (M : ℕ) : gridPt a b M 0 = a := by
  simp [gridPt]

private lemma gridPt_self {a b : ℝ} {M : ℕ} (hM : 0 < M) : gridPt a b M M = b := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  dsimp only [gridPt]
  field_simp [hM0]
  ring

private lemma gridPt_mono {a b : ℝ} (hab : a ≤ b) {M : ℕ} (_hM : 0 < M) {i j : ℕ} (hij : i ≤ j) :
    gridPt a b M i ≤ gridPt a b M j := by
  dsimp only [gridPt]
  have h1 : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  have h2 : (i : ℝ) / (M : ℝ) ≤ (j : ℝ) / (M : ℝ) :=
    div_le_div_of_nonneg_right h1 (Nat.cast_nonneg M)
  linarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hab)]

private lemma gridPt_mem_Icc {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M) {i : ℕ} (hi : i ≤ M) :
    gridPt a b M i ∈ Set.Icc a b :=
  ⟨(gridPt_zero a b M).symm.trans_le (gridPt_mono hab hM (Nat.zero_le i)),
    (gridPt_mono hab hM hi).trans_eq (gridPt_self hM)⟩

private lemma gridPt_succ_sub (a b : ℝ) {M : ℕ} (hM : 0 < M) (i : ℕ) :
    gridPt a b M (i + 1) - gridPt a b M i = (b - a) / (M : ℝ) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  dsimp only [gridPt]
  push_cast
  field_simp [hM0]
  ring

private lemma Icc_eq_iUnion_gridPt {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M) :
    Set.Icc a b = ⋃ i : Fin M, Set.Icc (gridPt a b M i) (gridPt a b M (i + 1)) := by
  ext t
  constructor
  · intro ht
    let S : Finset ℕ := (Finset.range (M + 1)).filter (fun i => gridPt a b M i ≤ t)
    have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ M),
      by rw [gridPt_zero]; exact ht.1⟩
    have hne : S.Nonempty := ⟨0, h0⟩
    let i := S.max' hne
    have hi_mem : i ∈ S := Finset.max'_mem S hne
    have hi_le : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1)
    have hi_pt : gridPt a b M i ≤ t := (Finset.mem_filter.mp hi_mem).2
    by_cases hiM : i = M
    · refine Set.mem_iUnion.mpr ⟨⟨M - 1, Nat.sub_lt hM zero_lt_one⟩, ?_⟩
      have hsucc : M - 1 + 1 = M := Nat.sub_add_cancel hM
      rw [hsucc, gridPt_self hM]
      refine ⟨(gridPt_mono hab hM (Nat.sub_le M 1)).trans ?_, ht.2⟩
      rw [gridPt_self hM]
      rwa [hiM, gridPt_self hM] at hi_pt
    · have hilt : i < M := lt_of_le_of_ne hi_le hiM
      refine Set.mem_iUnion.mpr ⟨⟨i, hilt⟩, hi_pt, ?_⟩
      by_contra hgt
      push_neg at hgt
      have hi1_mem : i + 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hgt.le⟩
      have hle := Finset.le_max' S (i + 1) hi1_mem
      omega
  · intro ht
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
    exact ⟨(gridPt_mem_Icc hab hM i.isLt.le).1.trans hi.1,
      hi.2.trans (gridPt_mem_Icc hab hM i.isLt).2⟩

private lemma exp_mul_I_injOn_Ioo :
    Set.InjOn (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) (Set.Ioo 0 (2 * Real.pi)) := by
  intro t₁ ht₁ t₂ ht₂ h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hre : t₁ = t₂ + (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using him
  have hk_lt : |(k : ℝ)| < 1 := by
    have hdiff : |t₁ - t₂| < 2 * Real.pi := by
      rw [abs_lt]
      exact ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
    have h1 : |(k : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
      calc |(k : ℝ)| * (2 * Real.pi) = |(k : ℝ) * (2 * Real.pi)| := by
            rw [abs_mul, abs_of_pos Real.two_pi_pos]
        _ = |t₁ - t₂| := by rw [show t₁ - t₂ = (k : ℝ) * (2 * Real.pi) by linarith]
        _ < 2 * Real.pi := hdiff
    nlinarith [Real.two_pi_pos]
  have hk0 : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hk_lt)
  subst hk0
  rw [Int.cast_zero, zero_mul, add_zero] at hre
  exact hre

private lemma finite_preimage_eval {p : ℂ[X]} (hp : p.Monic) (hdeg : 1 ≤ p.natDegree) (w : ℂ) :
    {z : ℂ | p.eval z = w}.Finite := by
  have hne : p - C w ≠ 0 := by
    have hd : (p - C w).natDegree = p.natDegree := Polynomial.natDegree_sub_C
    intro h0; rw [h0, Polynomial.natDegree_zero] at hd; omega
  refine (p - C w).roots.toFinset.finite_toSet.subset fun z hz => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
    Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
  exact hz

private def arcSet (p : ℂ[X]) (S : Set ℝ) : Set ℂ :=
  {z : ℂ | ∃ t ∈ S, p.eval z = Complex.exp ((t : ℂ) * Complex.I)}

private lemma arcSet_isClosed (p : ℂ[X]) {K : Set ℝ} (hK : IsCompact K) :
    IsClosed (arcSet p K) := by
  have heq : arcSet p K = p.eval ⁻¹' ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) '' K) := by
    ext z; simp [arcSet, eq_comm]
  rw [heq]
  have him : IsCompact ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) '' K) :=
    hK.image (by fun_prop)
  exact him.isClosed.preimage p.continuous

private lemma arcSet_subset_lemniscate (p : ℂ[X]) (S : Set ℝ) :
    arcSet p S ⊆ Erdos114.lemniscate p := by
  rintro z ⟨t, _, ht⟩
  change ‖p.eval z‖ = 1
  rw [ht, Complex.norm_exp_ofReal_mul_I]

private lemma arcSet_Icc_inter_finite {p : ℂ[X]} (hp : p.Monic) (hdeg : 1 ≤ p.natDegree)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (ha : 0 < a) (hc : c < 2 * Real.pi) :
    (arcSet p (Set.Icc a b) ∩ arcSet p (Set.Icc b c)).Finite := by
  refine (finite_preimage_eval hp hdeg (Complex.exp ((b : ℂ) * Complex.I))).subset ?_
  rintro z ⟨⟨t₁, ht₁, hz₁⟩, ⟨t₂, ht₂, hz₂⟩⟩
  have heq : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((t₂ : ℂ) * Complex.I) :=
    hz₁.symm.trans hz₂
  have ht1_in : t₁ ∈ Set.Ioo 0 (2 * Real.pi) := ⟨ha.trans_le ht₁.1, ht₁.2.trans_lt (hbc.trans_lt hc)⟩
  have ht2_in : t₂ ∈ Set.Ioo 0 (2 * Real.pi) := ⟨(ha.trans_le hab).trans_le ht₂.1, ht₂.2.trans_lt hc⟩
  have ht_eq : t₁ = t₂ := exp_mul_I_injOn_Ioo ht1_in ht2_in heq
  have hb_eq : t₁ = b := le_antisymm ht₁.2 (ht_eq ▸ ht₂.1)
  change p.eval z = Complex.exp ((b : ℂ) * Complex.I)
  rw [hz₁, hb_eq]

private lemma lemniscate_subset_zero_union_arcSet_Ioo (p : ℂ[X]) :
    Erdos114.lemniscate p ⊆ {z : ℂ | p.eval z = 1} ∪ arcSet p (Set.Ioo 0 (2 * Real.pi)) := by
  intro z hz
  change ‖p.eval z‖ = 1 at hz
  have hz0 : p.eval z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have harg := Complex.arg_mem_Ioc (p.eval z)
  let θ : ℝ := if 0 ≤ (p.eval z).arg then (p.eval z).arg else (p.eval z).arg + 2 * Real.pi
  have hθ_ge : 0 ≤ θ := by
    dsimp only [θ]; split_ifs with h
    · exact h
    · linarith [harg.1]
  have hθ_lt : θ < 2 * Real.pi := by
    dsimp only [θ]; split_ifs with h
    · linarith [harg.2, Real.pi_pos]
    · linarith
  have hexp_eq : Complex.exp ((θ : ℂ) * Complex.I) = p.eval z := by
    have hnorm : ((‖p.eval z‖ : ℂ)) = 1 := by rw [hz]; simp
    have h1 := Complex.norm_mul_exp_arg_mul_I (p.eval z)
    rw [hnorm, one_mul] at h1
    dsimp only [θ]
    split_ifs with h
    · exact h1
    · push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, h1]
  by_cases hθ0 : θ = 0
  · left
    change p.eval z = 1
    rw [← hexp_eq, hθ0]
    simp
  · right
    exact ⟨θ, ⟨lt_of_le_of_ne hθ_ge (Ne.symm hθ0), hθ_lt⟩, hexp_eq.symm⟩

private lemma lemniscate_inter_re_subset_finset {p : ℂ[X]} (hp : p.Monic) (hdeg : 1 ≤ p.natDegree)
    (x : ℝ) : ∃ F : Finset ℂ, F.card ≤ 2 * p.natDegree ∧
      ∀ z ∈ Erdos114.lemniscate p, z.re = x → z ∈ F := by
  classical
  let n := p.natDegree
  let q : ℂ[X] := Polynomial.C (x : ℂ) + Polynomial.C Complex.I * Polynomial.X
  have hq_c1 : q.coeff 1 = Complex.I := by simp [q]
  have hq_hi : ∀ k, 1 < k → q.coeff k = 0 := by
    intro k hk
    dsimp only [q]
    rw [Polynomial.coeff_add, Polynomial.coeff_C, if_neg (by omega)]
    simp [Polynomial.coeff_X, show 1 ≠ k by omega]
  have hq_deg : q.natDegree = 1 := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hq_hi) ?_
    exact Polynomial.le_natDegree_of_ne_zero (by rw [hq_c1]; exact Complex.I_ne_zero)
  have hq_lc : q.leadingCoeff = Complex.I := by
    rw [Polynomial.leadingCoeff, hq_deg, hq_c1]
  let u : ℂ[X] := p.comp q
  have hu_deg : u.natDegree = n := by
    dsimp only [u]; rw [Polynomial.natDegree_comp, hq_deg, mul_one]
  have hu_lc : u.leadingCoeff = Complex.I ^ n := by
    dsimp only [u]
    rw [Polynomial.leadingCoeff_comp (by rw [hq_deg]; exact one_ne_zero),
      hp.leadingCoeff, hq_lc, one_mul]
  let uRe : ℝ[X] := ∑ k ∈ Finset.range (n + 1), Polynomial.C (u.coeff k).re * Polynomial.X ^ k
  let uIm : ℝ[X] := ∑ k ∈ Finset.range (n + 1), Polynomial.C (u.coeff k).im * Polynomial.X ^ k
  have huRe_eval : ∀ y : ℝ, uRe.eval y = (u.eval (y : ℂ)).re := by
    intro y
    rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (by omega : u.natDegree < n + 1)]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.ofReal_pow, mul_comm (u.coeff k) _, Complex.re_ofReal_mul, mul_comm]
  have huIm_eval : ∀ y : ℝ, uIm.eval y = (u.eval (y : ℂ)).im := by
    intro y
    rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (by omega : u.natDegree < n + 1)]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.ofReal_pow, mul_comm (u.coeff k) _, Complex.im_ofReal_mul, mul_comm]
  have hsum_coeff_lt : ∀ (f : ℕ → ℝ) (k : ℕ), n < k →
      (∑ j ∈ Finset.range (n + 1), Polynomial.C (f j) * Polynomial.X ^ j).coeff k = 0 := by
    intro f k hk
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hjk
    · exfalso; have := Finset.mem_range.mp hj; omega
    · rfl
  have hsum_coeff_n : ∀ (f : ℕ → ℝ),
      (∑ j ∈ Finset.range (n + 1), Polynomial.C (f j) * Polynomial.X ^ j).coeff n = f n := by
    intro f
    rw [Polynomial.finsetSum_coeff]
    refine (Finset.sum_eq_single n ?_ ?_).trans (by simp)
    · intro j _ hjn
      rw [Polynomial.coeff_C_mul_X_pow, if_neg hjn.symm]
    · intro hn_mem
      exfalso; exact hn_mem (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hsq_coeff : ∀ (P : ℝ[X]), (∀ k, n < k → P.coeff k = 0) →
      (P ^ 2).coeff (2 * n) = (P.coeff n) ^ 2 := by
    intro P hP
    rw [sq, Polynomial.coeff_mul]
    refine (Finset.sum_eq_single (n, n) ?_ ?_).trans (by rw [sq])
    · intro ij hij hne
      have hij_sum : ij.1 + ij.2 = 2 * n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      by_cases h1 : n < ij.1
      · rw [hP _ h1, zero_mul]
      · have h2 : n < ij.2 := by
          by_contra h2le
          apply hne
          ext <;> omega
        rw [hP _ h2, mul_zero]
    · intro hmem
      exfalso; exact hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by ring))
  let P_x : ℝ[X] := uRe ^ 2 + uIm ^ 2 - 1
  have huRe_lt : ∀ k, n < k → uRe.coeff k = 0 := fun k hk => hsum_coeff_lt _ k hk
  have huIm_lt : ∀ k, n < k → uIm.coeff k = 0 := fun k hk => hsum_coeff_lt _ k hk
  have hP_c2n : P_x.coeff (2 * n) = 1 := by
    dsimp only [P_x]
    rw [Polynomial.coeff_sub, Polynomial.coeff_add,
      hsq_coeff uRe huRe_lt,
      hsq_coeff uIm huIm_lt,
      hsum_coeff_n, hsum_coeff_n, show (1 : ℝ[X]).coeff (2 * n) = 0 by
        rw [← Polynomial.C_1, Polynomial.coeff_C, if_neg (by omega : 2 * n ≠ 0)],
      sub_zero]
    have hucn : u.coeff n = Complex.I ^ n := by
      nth_rw 1 [← hu_deg]; rw [← Polynomial.leadingCoeff]; exact hu_lc
    rw [hucn]
    have hnorm : ‖Complex.I ^ n‖ ^ 2 = 1 := by rw [norm_pow, Complex.norm_I, one_pow, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hnorm
    exact hnorm
  have hP_ne : P_x ≠ 0 := fun h0 => by rw [h0, Polynomial.coeff_zero] at hP_c2n; norm_num at hP_c2n
  have hP_deg : P_x.natDegree ≤ 2 * n := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    dsimp only [P_x]
    have hdeg_sq : ∀ (P : ℝ[X]), (∀ j, n < j → P.coeff j = 0) → (P ^ 2).coeff k = 0 := by
      intro P hP
      rw [sq, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ij hij => ?_
      have hij_sum : ij.1 + ij.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      by_cases h1 : n < ij.1
      · rw [hP _ h1, zero_mul]
      · have h2 : n < ij.2 := by omega
        rw [hP _ h2, mul_zero]
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, hdeg_sq uRe huRe_lt,
      hdeg_sq uIm huIm_lt, show (1 : ℝ[X]).coeff k = 0 by
        rw [← Polynomial.C_1, Polynomial.coeff_C, if_neg (by omega : k ≠ 0)]]
    ring
  let F : Finset ℂ := P_x.roots.toFinset.image (fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I)
  refine ⟨F, ?_, ?_⟩
  · calc F.card ≤ P_x.roots.toFinset.card := Finset.card_image_le
      _ ≤ P_x.roots.card := Multiset.toFinset_card_le _
      _ ≤ P_x.natDegree := Polynomial.card_roots' _
      _ ≤ 2 * n := hP_deg
  · intro z hz hzx
    have hzeq : z = (x : ℂ) + (z.im : ℂ) * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im z, hzx]
    have hP_root : P_x.eval z.im = 0 := by
      dsimp only [P_x]
      rw [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_pow,
        Polynomial.eval_one, huRe_eval, huIm_eval]
      have huev : u.eval (z.im : ℂ) = p.eval z := by
        dsimp only [u, q]
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, mul_comm Complex.I (z.im : ℂ), ← hzeq]
      rw [huev]
      have hnorm : ‖p.eval z‖ = 1 := hz
      have hsq : (p.eval z).re ^ 2 + (p.eval z).im ^ 2 = 1 := by
        have h1 : ‖p.eval z‖ ^ 2 = 1 := by rw [hnorm, one_pow]
        rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h1
        exact h1
      linarith
    refine Finset.mem_image.mpr ⟨z.im, ?_, hzeq.symm⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hP_root)

private lemma lemniscate_inter_im_subset_finset {p : ℂ[X]} (hp : p.Monic) (hdeg : 1 ≤ p.natDegree)
    (y : ℝ) : ∃ F : Finset ℂ, F.card ≤ 2 * p.natDegree ∧
      ∀ z ∈ Erdos114.lemniscate p, z.im = y → z ∈ F := by
  classical
  let n := p.natDegree
  let q : ℂ[X] := Polynomial.C ((y : ℂ) * Complex.I) + Polynomial.X
  have hq_c1 : q.coeff 1 = 1 := by simp [q]
  have hq_hi : ∀ k, 1 < k → q.coeff k = 0 := by
    intro k hk
    dsimp only [q]
    rw [Polynomial.coeff_add, Polynomial.coeff_C, if_neg (by omega)]
    simp [Polynomial.coeff_X, show 1 ≠ k by omega]
  have hq_deg : q.natDegree = 1 := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hq_hi) ?_
    exact Polynomial.le_natDegree_of_ne_zero (by rw [hq_c1]; exact one_ne_zero)
  have hq_lc : q.leadingCoeff = 1 := by rw [Polynomial.leadingCoeff, hq_deg, hq_c1]
  let u : ℂ[X] := p.comp q
  have hu_deg : u.natDegree = n := by
    dsimp only [u]; rw [Polynomial.natDegree_comp, hq_deg, mul_one]
  have hu_lc : u.leadingCoeff = 1 := by
    dsimp only [u]
    rw [Polynomial.leadingCoeff_comp (by rw [hq_deg]; exact one_ne_zero),
      hp.leadingCoeff, hq_lc, one_pow, mul_one]
  let uRe : ℝ[X] := ∑ k ∈ Finset.range (n + 1), Polynomial.C (u.coeff k).re * Polynomial.X ^ k
  let uIm : ℝ[X] := ∑ k ∈ Finset.range (n + 1), Polynomial.C (u.coeff k).im * Polynomial.X ^ k
  have huRe_eval : ∀ x : ℝ, uRe.eval x = (u.eval (x : ℂ)).re := by
    intro x
    rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (by omega : u.natDegree < n + 1)]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.ofReal_pow, mul_comm (u.coeff k) _, Complex.re_ofReal_mul, mul_comm]
  have huIm_eval : ∀ x : ℝ, uIm.eval x = (u.eval (x : ℂ)).im := by
    intro x
    rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (by omega : u.natDegree < n + 1)]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.ofReal_pow, mul_comm (u.coeff k) _, Complex.im_ofReal_mul, mul_comm]
  have hsum_coeff_lt : ∀ (f : ℕ → ℝ) (k : ℕ), n < k →
      (∑ j ∈ Finset.range (n + 1), Polynomial.C (f j) * Polynomial.X ^ j).coeff k = 0 := by
    intro f k hk
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hjk
    · exfalso; have := Finset.mem_range.mp hj; omega
    · rfl
  have hsum_coeff_n : ∀ (f : ℕ → ℝ),
      (∑ j ∈ Finset.range (n + 1), Polynomial.C (f j) * Polynomial.X ^ j).coeff n = f n := by
    intro f
    rw [Polynomial.finsetSum_coeff]
    refine (Finset.sum_eq_single n ?_ ?_).trans (by simp)
    · intro j _ hjn; rw [Polynomial.coeff_C_mul_X_pow, if_neg hjn.symm]
    · intro hn_mem; exfalso; exact hn_mem (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hsq_coeff : ∀ (P : ℝ[X]), (∀ k, n < k → P.coeff k = 0) →
      (P ^ 2).coeff (2 * n) = (P.coeff n) ^ 2 := by
    intro P hP
    rw [sq, Polynomial.coeff_mul]
    refine (Finset.sum_eq_single (n, n) ?_ ?_).trans (by rw [sq])
    · intro ij hij hne
      have hij_sum : ij.1 + ij.2 = 2 * n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      by_cases h1 : n < ij.1
      · rw [hP _ h1, zero_mul]
      · have h2 : n < ij.2 := by by_contra h2le; apply hne; ext <;> omega
        rw [hP _ h2, mul_zero]
    · intro hmem; exfalso; exact hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by ring))
  let P_y : ℝ[X] := uRe ^ 2 + uIm ^ 2 - 1
  have huRe_lt : ∀ k, n < k → uRe.coeff k = 0 := fun k hk => hsum_coeff_lt _ k hk
  have huIm_lt : ∀ k, n < k → uIm.coeff k = 0 := fun k hk => hsum_coeff_lt _ k hk
  have hP_c2n : P_y.coeff (2 * n) = 1 := by
    dsimp only [P_y]
    rw [Polynomial.coeff_sub, Polynomial.coeff_add,
      hsq_coeff uRe huRe_lt,
      hsq_coeff uIm huIm_lt,
      hsum_coeff_n, hsum_coeff_n, show (1 : ℝ[X]).coeff (2 * n) = 0 by
        rw [← Polynomial.C_1, Polynomial.coeff_C, if_neg (by omega : 2 * n ≠ 0)],
      sub_zero]
    have hucn : u.coeff n = 1 := by rw [← hu_deg]; exact hu_lc
    rw [hucn]
    simp
  have hP_ne : P_y ≠ 0 := fun h0 => by rw [h0, Polynomial.coeff_zero] at hP_c2n; norm_num at hP_c2n
  have hP_deg : P_y.natDegree ≤ 2 * n := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    dsimp only [P_y]
    have hdeg_sq : ∀ (P : ℝ[X]), (∀ j, n < j → P.coeff j = 0) → (P ^ 2).coeff k = 0 := by
      intro P hP
      rw [sq, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ij hij => ?_
      have hij_sum : ij.1 + ij.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      by_cases h1 : n < ij.1
      · rw [hP _ h1, zero_mul]
      · have h2 : n < ij.2 := by omega
        rw [hP _ h2, mul_zero]
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, hdeg_sq uRe huRe_lt,
      hdeg_sq uIm huIm_lt, show (1 : ℝ[X]).coeff k = 0 by
        rw [← Polynomial.C_1, Polynomial.coeff_C, if_neg (by omega : k ≠ 0)]]
    ring
  let F : Finset ℂ := P_y.roots.toFinset.image (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I)
  refine ⟨F, ?_, ?_⟩
  · calc F.card ≤ P_y.roots.toFinset.card := Finset.card_image_le
      _ ≤ P_y.roots.card := Multiset.toFinset_card_le _
      _ ≤ P_y.natDegree := Polynomial.card_roots' _
      _ ≤ 2 * n := hP_deg
  · intro z hz hzy
    have hzeq : z = (z.re : ℂ) + (y : ℂ) * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im z, hzy]
    have hP_root : P_y.eval z.re = 0 := by
      dsimp only [P_y]
      rw [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_pow,
        Polynomial.eval_one, huRe_eval, huIm_eval]
      have huev : u.eval (z.re : ℂ) = p.eval z := by
        dsimp only [u, q]
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
          add_comm ((y : ℂ) * Complex.I), ← hzeq]
      rw [huev]
      have hnorm : ‖p.eval z‖ = 1 := hz
      have hsq : (p.eval z).re ^ 2 + (p.eval z).im ^ 2 = 1 := by
        have h1 : ‖p.eval z‖ ^ 2 = 1 := by rw [hnorm, one_pow]
        rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h1
        exact h1
      linarith
    refine Finset.mem_image.mpr ⟨z.re, ?_, hzeq.symm⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hP_root)

private lemma monic_sub_eval_le_exists_root {p : ℂ[X]} {n : ℕ} (hp : p.Monic)
    (hd : p.natDegree = n) (hn : 1 ≤ n) (w₀ : ℂ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ R : Finset ℂ, R.card ≤ n ∧
      ∀ z : ℂ, ‖p.eval z - w₀‖ ≤ δ → ∃ r ∈ R, ‖z - r‖ ≤ δ ^ (1 / (n : ℝ)) := by
  classical
  let q : ℂ[X] := p - Polynomial.C w₀
  have hq_monic : q.Monic := hp.sub_of_left (by
    calc (Polynomial.C w₀).degree ≤ 0 := Polynomial.degree_C_le
      _ < (n : WithBot ℕ) := by exact_mod_cast hn
      _ = p.degree := by rw [← hd, Polynomial.degree_eq_natDegree hp.ne_zero])
  have hq_deg : q.natDegree = n := by dsimp only [q]; rw [Polynomial.natDegree_sub_C, hd]
  have hq_splits : q.Splits := IsAlgClosed.splits q
  have hq_prod : q = (q.roots.map fun r => Polynomial.X - Polynomial.C r).prod := by
    have h := hq_splits.eq_prod_roots
    rw [hq_monic.leadingCoeff, Polynomial.C_1, one_mul] at h
    exact h
  have hq_card : q.roots.card = n := by
    rw [← hq_deg]
    exact IsAlgClosed.card_roots_eq_natDegree
  refine ⟨q.roots.toFinset, (Multiset.toFinset_card_le _).trans_eq hq_card, fun z hz => ?_⟩
  by_cases hδ0 : δ = 0
  · subst hδ0
    have hzeq : p.eval z = w₀ := sub_eq_zero.mp (norm_le_zero_iff.mp hz)
    have hz_mem : z ∈ q.roots.toFinset := Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hq_monic.ne_zero).mpr (by simp [Polynomial.IsRoot, q, hzeq]))
    exact ⟨z, hz_mem, by simp; positivity⟩
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
  have hrpow_pos : 0 < δ ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hδ_pos _
  have hmult_norm : ∀ M : Multiset ℂ, ‖M.prod‖ = (M.map norm).prod := fun M =>
    Multiset.induction_on M (by simp) fun a s ih => by simp [norm_mul, ih]
  have hprod : ‖p.eval z - w₀‖ = (q.roots.map fun r => ‖z - r‖).prod := by
    have hev : p.eval z - w₀ = q.eval z := by simp [q]
    rw [hev]
    conv_lhs => rw [hq_prod]
    rw [Polynomial.eval_multiset_prod, hmult_norm, Multiset.map_map, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun r _ => by simp
  by_contra hnone
  push_neg at hnone
  have hgt : ∀ r ∈ q.roots, δ ^ (1 / (n : ℝ)) < ‖z - r‖ := fun r hr =>
    hnone r (Multiset.mem_toFinset.mpr hr)
  have hpow_gt : (δ ^ (1 / (n : ℝ))) ^ n < (q.roots.map fun r => ‖z - r‖).prod := by
    have hle : ∀ x ∈ q.roots.map fun r => ‖z - r‖, δ ^ (1 / (n : ℝ)) < x := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact hgt r hr
    have hcard_m : (q.roots.map fun r => ‖z - r‖).card = n := by simp [hq_card]
    have hmult_pow : ∀ (k : ℕ) (M : Multiset ℝ),
        (∀ x ∈ M, δ ^ (1 / (n : ℝ)) < x) → M.card = k → 0 < k →
        (δ ^ (1 / (n : ℝ))) ^ k < M.prod := by
      intro k M
      revert k
      refine Multiset.induction_on M ?_ ?_
      · intro k _ hcard hk0; simp at hcard; omega
      · intro a s ih k hle_m hcard_s hk_pos
        rcases k with _ | m
        · omega
        · simp only [Multiset.card_cons, Nat.succ.injEq] at hcard_s
          have ha : δ ^ (1 / (n : ℝ)) < a := hle_m a (Multiset.mem_cons_self a s)
          have ha_pos : 0 < a := hrpow_pos.trans ha
          rcases eq_or_ne m 0 with rfl | hm
          · have hs0 : s = 0 := Multiset.card_eq_zero.mp hcard_s
            subst hs0
            simpa using ha
          · have hs_le : ∀ r ∈ s, δ ^ (1 / (n : ℝ)) < r := fun r hr =>
              hle_m r (Multiset.mem_cons_of_mem hr)
            have hih := ih m hs_le hcard_s (Nat.pos_of_ne_zero hm)
            rw [Multiset.prod_cons, pow_succ']
            exact mul_lt_mul' ha.le hih (pow_pos hrpow_pos m).le ha_pos
    exact hmult_pow n _ hle hcard_m (by omega)
  have hpow_eq : (δ ^ (1 / (n : ℝ))) ^ n = δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [one_div_mul_cancel hn0, Real.rpow_one]
  linarith [hprod, hpow_eq, hpow_gt, hz]

private lemma sum_integral_abs_deriv_le {u v : ℝ} (huv : u < v) {n : ℕ} (hn : 1 ≤ n)
    {f f' : Fin n → ℝ → ℝ}
    (hf_deriv : ∀ k : Fin n, ∀ t ∈ Set.Icc u v, HasDerivAt (f k) (f' k t) t)
    (hf'_cont : ∀ k : Fin n, ContinuousOn (f' k) (Set.Icc u v))
    {S : Set ℝ} (hS : MeasurableSet S) {L : ℝ} (hL : 0 ≤ L)
    (hS_vol : volume S ≤ ENNReal.ofReal L)
    (hS_mem : ∀ k : Fin n, ∀ t ∈ Set.Icc u v, f k t ∈ S)
    {N : ℕ}
    (hcard : ∀ y : ℝ, ∃ F : Finset (Fin n × ℝ),
      (∀ k : Fin n, ∀ t ∈ Set.Icc u v, f k t = y → (k, t) ∈ F) ∧ F.card ≤ N) :
    ∑ k : Fin n, ∫ t in u..v, |f' k t| ≤ (N : ℝ) * L := by
  classical
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have huv_pos : 0 < v - u := sub_pos.mpr huv
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let ε₀ : ℝ := ε / (4 * (n : ℝ) * (v - u))
  have hε₀_pos : 0 < ε₀ := by positivity
  have huc : ∀ k : Fin n, UniformContinuousOn (f' k) (Set.Icc u v) := fun k =>
    isCompact_Icc.uniformContinuousOn_of_continuous (hf'_cont k)
  have hδ_ex : ∀ k : Fin n, ∃ δ > 0, ∀ s ∈ Set.Icc u v, ∀ t ∈ Set.Icc u v,
      |s - t| < δ → |f' k s - f' k t| < ε₀ := fun k => by
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp (huc k) ε₀ hε₀_pos
    exact ⟨δ, hδ, fun s hs t ht hst => h s hs t ht (by simpa [Real.dist_eq] using hst)⟩
  choose δ_f hδ_pos hδ_bd using hδ_ex
  let δ : ℝ := (Finset.univ : Finset (Fin n)).inf'
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩ δ_f
  have hδ_p : 0 < δ := (Finset.lt_inf'_iff _).mpr fun k _ => hδ_pos k
  obtain ⟨M, hM_gt⟩ := exists_nat_gt ((v - u) / δ)
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0, Nat.cast_zero] at hM_gt
    have : (0 : ℝ) < (v - u) / δ := div_pos huv_pos hδ_p
    linarith
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let x : ℕ → ℝ := gridPt u v M
  let h : ℝ := (v - u) / (M : ℝ)
  have hh_pos : 0 < h := div_pos huv_pos hM_real
  have hh_lt : h < δ :=
    (div_lt_iff₀ hM_real).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ_p).mp hM_gt)
  have hx_mem : ∀ i : ℕ, i ≤ M → x i ∈ Set.Icc u v := fun i hi =>
    gridPt_mem_Icc huv.le hM_pos hi
  have hx_sub : ∀ i : ℕ, x (i + 1) - x i = h := fun i =>
    gridPt_succ_sub u v hM_pos i
  have hx_le : ∀ i : ℕ, x i ≤ x (i + 1) := fun i => by linarith [hx_sub i, hh_pos]
  have hf_cont : ∀ k : Fin n, ContinuousOn (f k) (Set.Icc u v) := fun k t ht =>
    (hf_deriv k t ht).continuousAt.continuousWithinAt
  have hchunk : ∀ k : Fin n, ∀ i : Fin M,
      ∫ t in x i..x (i + 1), |f' k t| ≤ |f k (x (i + 1)) - f k (x i)| + 2 * ε₀ * h := by
    intro k i
    have hsub_Icc : Set.Icc (x i) (x (i + 1)) ⊆ Set.Icc u v :=
      Set.Icc_subset_Icc (hx_mem i i.isLt.le).1 (hx_mem (i + 1) i.isLt).2
    have hsub_uIcc : Set.uIcc (x i) (x (i + 1)) ⊆ Set.Icc u v := by
      rw [Set.uIcc_of_le (hx_le i)]; exact hsub_Icc
    have hosc : ∀ t ∈ Set.Icc (x i) (x (i + 1)), |f' k t - f' k (x i)| ≤ ε₀ := fun t ht => by
      have hdist : |t - x i| < δ := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
        calc t - x i ≤ x (i + 1) - x i := by linarith [ht.2]
          _ = h := hx_sub i
          _ < δ := hh_lt
      exact (hδ_bd k t (hsub_Icc ht) (x i) (hx_mem i i.isLt.le)
        (hdist.trans_le (Finset.inf'_le _ (Finset.mem_univ k)))).le
    have hint_diff : ∫ t in x i..x (i + 1), f' k t = f k (x (i + 1)) - f k (x i) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hf_deriv k t (hsub_uIcc ht))
        (((hf'_cont k).mono hsub_Icc).intervalIntegrable_of_Icc (hx_le i))
    have herr : |f' k (x i) * h - (f k (x (i + 1)) - f k (x i))| ≤ ε₀ * h := by
      have hconst : ∫ _t in x i..x (i + 1), f' k (x i) = f' k (x i) * h := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hx_sub i, mul_comm]
      rw [← hconst, ← hint_diff, ← intervalIntegral.integral_sub
        intervalIntegrable_const
        (((hf'_cont k).mono hsub_Icc).intervalIntegrable_of_Icc (hx_le i))]
      calc |∫ t in x i..x (i + 1), (f' k (x i) - f' k t)|
          ≤ ∫ t in x i..x (i + 1), |f' k (x i) - f' k t| := by
            simpa only [Real.norm_eq_abs] using
              (intervalIntegral.norm_integral_le_integral_norm (hx_le i) :
                ‖∫ t in x i..x (i + 1), (f' k (x i) - f' k t)‖ ≤
                  ∫ t in x i..x (i + 1), ‖f' k (x i) - f' k t‖)
        _ ≤ ∫ _t in x i..x (i + 1), ε₀ := by
            refine intervalIntegral.integral_mono_on (hx_le i)
              ((continuousOn_const.sub ((hf'_cont k).mono hsub_Icc)).abs.intervalIntegrable_of_Icc (hx_le i))
              intervalIntegrable_const fun t ht => ?_
            rw [abs_sub_comm]
            exact hosc t ht
        _ = ε₀ * h := by rw [intervalIntegral.integral_const, smul_eq_mul, hx_sub i, mul_comm]
    have hxi_bd : |f' k (x i)| * h ≤ |f k (x (i + 1)) - f k (x i)| + ε₀ * h := by
      have h1 := abs_sub_abs_le_abs_sub (f' k (x i) * h) (f k (x (i + 1)) - f k (x i))
      rw [abs_mul, abs_of_pos hh_pos] at h1
      linarith
    calc ∫ t in x i..x (i + 1), |f' k t|
        ≤ ∫ _t in x i..x (i + 1), (|f' k (x i)| + ε₀) := by
          refine intervalIntegral.integral_mono_on (hx_le i)
            (((hf'_cont k).mono hsub_Icc).abs.intervalIntegrable_of_Icc (hx_le i))
            intervalIntegrable_const fun t ht => ?_
          have h1 := abs_sub_abs_le_abs_sub (f' k t) (f' k (x i))
          linarith [hosc t ht]
      _ = |f' k (x i)| * h + ε₀ * h := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hx_sub i]; ring
      _ ≤ |f k (x (i + 1)) - f k (x i)| + 2 * ε₀ * h := by linarith
  have hsum_int : ∀ k : Fin n,
      ∫ t in u..v, |f' k t| = ∑ i : Fin M, ∫ t in x i..x (i + 1), |f' k t| := by
    intro k
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := x) (n := M)
      (f := fun t => |f' k t|) (μ := volume) fun i hi => by
        have hsub : Set.Icc (x i) (x (i + 1)) ⊆ Set.Icc u v :=
          Set.Icc_subset_Icc (hx_mem i hi.le).1 (hx_mem (i + 1) hi).2
        exact ((hf'_cont k).mono hsub).abs.intervalIntegrable_of_Icc (hx_le i)
    dsimp only [x] at hadj
    rw [gridPt_zero, gridPt_self hM_pos] at hadj
    rw [← hadj, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [dif_pos (Finset.mem_range.mp hi)]
  have htotal_le : ∑ k : Fin n, ∫ t in u..v, |f' k t| ≤
      (∑ k : Fin n, ∑ i : Fin M, |f k (x (i + 1)) - f k (x i)|) + ε / 2 := by
    calc ∑ k : Fin n, ∫ t in u..v, |f' k t|
        = ∑ k : Fin n, ∑ i : Fin M, ∫ t in x i..x (i + 1), |f' k t| :=
          Finset.sum_congr rfl fun k _ => hsum_int k
      _ ≤ ∑ k : Fin n, ∑ i : Fin M, (|f k (x (i + 1)) - f k (x i)| + 2 * ε₀ * h) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => hchunk k i
      _ = (∑ k : Fin n, ∑ i : Fin M, |f k (x (i + 1)) - f k (x i)|) +
          (n : ℝ) * ((M : ℝ) * (2 * ε₀ * h)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ = (∑ k : Fin n, ∑ i : Fin M, |f k (x (i + 1)) - f k (x i)|) + ε / 2 := by
          congr 1
          have hMh : (M : ℝ) * h = v - u := by
            dsimp only [h]; field_simp [hM_real.ne']
          have h_eq : (n : ℝ) * ((M : ℝ) * (2 * ε₀ * h)) = (n : ℝ) * (2 * ε₀ * ((M : ℝ) * h)) := by ring
          rw [h_eq, hMh]
          dsimp only [ε₀]
          field_simp [hn_pos.ne', huv_pos.ne']
          ring
  let lo : Fin n → Fin M → ℝ := fun k i => min (f k (x i)) (f k (x ((i : ℕ) + 1)))
  let hi : Fin n → Fin M → ℝ := fun k i => max (f k (x i)) (f k (x ((i : ℕ) + 1)))
  let ind : Fin n → Fin M → ℝ → ℝ := fun k i =>
    (Set.Ioo (lo k i) (hi k i)).indicator (fun _ => (1 : ℝ))
  have hind_int : ∀ k : Fin n, ∀ i : Fin M,
      ∫ y : ℝ, ind k i y = |f k (x ((i : ℕ) + 1)) - f k (x i)| := by
    intro k i
    dsimp only [ind]
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Ioo]
    dsimp only [lo, hi]
    rcases le_total (f k (x i)) (f k (x ((i : ℕ) + 1))) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle),
        ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
    · rw [max_eq_left hle, min_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle),
        ENNReal.toReal_ofReal (sub_nonneg.mpr hle), neg_sub]
  have hind_integrable : ∀ k : Fin n, ∀ i : Fin M, Integrable (ind k i) := fun k i => by
    dsimp only [ind]
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  let G : ℝ → ℝ := fun y => ∑ k : Fin n, ∑ i : Fin M, ind k i y
  have hG_int : ∫ y : ℝ, G y = ∑ k : Fin n, ∑ i : Fin M, |f k (x (i + 1)) - f k (x i)| := by
    dsimp only [G]
    rw [integral_finset_sum _ fun k _ => integrable_finset_sum _ fun i _ => hind_integrable k i]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finset_sum _ fun i _ => hind_integrable k i]
    exact Finset.sum_congr rfl fun i _ => hind_int k i
  have hG_le : ∀ y : ℝ, G y ≤ S.indicator (fun _ => (N : ℝ)) y := by
    intro y
    by_cases hyS : y ∈ S
    · rw [Set.indicator_of_mem hyS]
      obtain ⟨F, hF_mem, hF_card⟩ := hcard y
      let pairs : Finset (Fin n × Fin M) :=
        Finset.univ.filter fun p => y ∈ Set.Ioo (lo p.1 p.2) (hi p.1 p.2)
      have hG_eq_card : G y = (pairs.card : ℝ) := by
        have hsum_prod : G y = ∑ p : Fin n × Fin M, ind p.1 p.2 y := by
          dsimp only [G]; rw [Fintype.sum_prod_type]
        rw [hsum_prod]
        calc ∑ p : Fin n × Fin M, ind p.1 p.2 y
            = ∑ p ∈ pairs, (1 : ℝ) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun p _ => ?_
              dsimp only [ind]
              split_ifs with hmem
              · exact Set.indicator_of_mem hmem _
              · exact Set.indicator_of_notMem hmem _
          _ = (pairs.card : ℝ) := by simp
      have hpick : ∀ p ∈ pairs, ∃ t ∈ Set.Ioo (x p.2) (x ((p.2 : ℕ) + 1)), f p.1 t = y := by
        intro p hp
        have hmem := (Finset.mem_filter.mp hp).2
        have huIcc : Set.Icc (lo p.1 p.2) (hi p.1 p.2) = Set.uIcc (f p.1 (x p.2)) (f p.1 (x ((p.2 : ℕ) + 1))) := by
          dsimp only [lo, hi]; rw [Set.uIcc]
        have hy_uIcc : y ∈ Set.uIcc (f p.1 (x p.2)) (f p.1 (x ((p.2 : ℕ) + 1))) :=
          huIcc ▸ Set.Ioo_subset_Icc_self hmem
        have hsub : Set.Icc (x p.2) (x ((p.2 : ℕ) + 1)) ⊆ Set.Icc u v :=
          Set.Icc_subset_Icc (hx_mem p.2 p.2.isLt.le).1 (hx_mem ((p.2 : ℕ) + 1) p.2.isLt).2
        have hsub_u : Set.uIcc (x p.2) (x ((p.2 : ℕ) + 1)) ⊆ Set.Icc u v := by
          rw [Set.uIcc_of_le (hx_le p.2)]; exact hsub
        obtain ⟨t, ht_uIcc, ht_eq⟩ := intermediate_value_uIcc
          ((hf_cont p.1).mono hsub_u) hy_uIcc
        rw [Set.uIcc_of_le (hx_le p.2)] at ht_uIcc
        have hne_l : t ≠ x p.2 := fun h => by
          rw [h] at ht_eq
          have hmem' := hmem
          dsimp only [lo, hi] at hmem'
          rcases le_total (f p.1 (x p.2)) (f p.1 (x ((p.2 : ℕ) + 1))) with hle | hle
          · rw [min_eq_left hle] at hmem'; linarith [hmem'.1]
          · rw [max_eq_left hle] at hmem'; linarith [hmem'.2]
        have hne_r : t ≠ x ((p.2 : ℕ) + 1) := fun h => by
          rw [h] at ht_eq
          have hmem' := hmem
          dsimp only [lo, hi] at hmem'
          rcases le_total (f p.1 (x p.2)) (f p.1 (x ((p.2 : ℕ) + 1))) with hle | hle
          · rw [max_eq_right hle] at hmem'; linarith [hmem'.2]
          · rw [min_eq_right hle] at hmem'; linarith [hmem'.1]
        exact ⟨t, ⟨lt_of_le_of_ne ht_uIcc.1 hne_l.symm, lt_of_le_of_ne ht_uIcc.2 hne_r⟩, ht_eq⟩
      choose t_of ht_Ioo ht_eq using hpick
      let φ : {p // p ∈ pairs} → Fin n × ℝ := fun p => (p.1.1, t_of p.1 p.2)
      have hφ_inj : Function.Injective φ := by
        intro p₁ p₂ hpeq
        have hk_eq : p₁.1.1 = p₂.1.1 := (Prod.ext_iff.mp hpeq).1
        have ht_eq' : t_of p₁.1 p₁.2 = t_of p₂.1 p₂.2 := (Prod.ext_iff.mp hpeq).2
        have hi_eq : p₁.1.2 = p₂.1.2 := by
          by_contra hne
          have ht1 := ht_Ioo p₁.1 p₁.2
          have ht2 := ht_Ioo p₂.1 p₂.2
          rw [ht_eq'] at ht1
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · have hle : (p₁.1.2 : ℕ) + 1 ≤ (p₂.1.2 : ℕ) := hlt
            have hx_mid : x (p₁.1.2 + 1) ≤ x p₂.1.2 := gridPt_mono huv.le hM_pos hle
            linarith [ht1.2, ht2.1, hx_mid]
          · have hle : (p₂.1.2 : ℕ) + 1 ≤ (p₁.1.2 : ℕ) := hlt
            have hx_mid : x (p₂.1.2 + 1) ≤ x p₁.1.2 := gridPt_mono huv.le hM_pos hle
            linarith [ht2.2, ht1.1, hx_mid]
        exact Subtype.ext (Prod.ext hk_eq hi_eq)
      have hφ_mem : ∀ p : {p // p ∈ pairs}, φ p ∈ F := fun p => by
        have ht_in : t_of p.1 p.2 ∈ Set.Icc u v :=
          Set.Icc_subset_Icc (hx_mem p.1.2 p.1.2.isLt.le).1 (hx_mem (p.1.2 + 1) p.1.2.isLt).2
            (Set.Ioo_subset_Icc_self (ht_Ioo p.1 p.2))
        exact hF_mem p.1.1 (t_of p.1 p.2) ht_in (ht_eq p.1 p.2)
      have hcard_le : pairs.card ≤ F.card := by
        let ψ : {p // p ∈ pairs} → {q // q ∈ F} := fun p => ⟨φ p, hφ_mem p⟩
        have hψ_inj : Function.Injective ψ := fun p₁ p₂ h =>
          hφ_inj (Subtype.ext_iff.mp h)
        simpa only [Fintype.card_coe] using Fintype.card_le_of_injective ψ hψ_inj
      rw [hG_eq_card]
      exact_mod_cast hcard_le.trans hF_card
    · rw [Set.indicator_of_notMem hyS]
      have hG0 : G y = 0 := by
        dsimp only [G]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ?_
        dsimp only [ind]
        by_cases hmem : y ∈ Set.Ioo (lo k i) (hi k i)
        · exfalso
          have huIcc : Set.Icc (lo k i) (hi k i) = Set.uIcc (f k (x i)) (f k (x ((i : ℕ) + 1))) := by
            dsimp only [lo, hi]; rw [Set.uIcc]
          have hy_uIcc : y ∈ Set.uIcc (f k (x i)) (f k (x ((i : ℕ) + 1))) :=
            huIcc ▸ Set.Ioo_subset_Icc_self hmem
          have hsub : Set.Icc (x i) (x ((i : ℕ) + 1)) ⊆ Set.Icc u v :=
            Set.Icc_subset_Icc (hx_mem i i.isLt.le).1 (hx_mem ((i : ℕ) + 1) i.isLt).2
          have hsub_u : Set.uIcc (x i) (x ((i : ℕ) + 1)) ⊆ Set.Icc u v := by
            rw [Set.uIcc_of_le (hx_le i)]; exact hsub
          obtain ⟨t, ht_Icc, ht_eq⟩ := intermediate_value_uIcc ((hf_cont k).mono hsub_u) hy_uIcc
          exact hyS (ht_eq ▸ hS_mem k t (hsub_u ht_Icc))
        · exact Set.indicator_of_notMem hmem _
      rw [hG0]
  have hS_ne_top : volume S ≠ ⊤ := ne_of_lt (hS_vol.trans_lt ENNReal.ofReal_lt_top)
  have hG_integrable : Integrable G :=
    integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun i _ => hind_integrable k i
  have hS_integrable : Integrable (S.indicator (fun _ => (N : ℝ))) :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hS_ne_top)
  have hint_mono : ∫ y : ℝ, G y ≤ ∫ y : ℝ, S.indicator (fun _ => (N : ℝ)) y :=
    integral_mono hG_integrable hS_integrable hG_le
  have hS_int : ∫ y : ℝ, S.indicator (fun _ => (N : ℝ)) y = (volume S).toReal * (N : ℝ) := by
    rw [integral_indicator_const (N : ℝ) hS, smul_eq_mul, Measure.real]
  have hS_vol_real : (volume S).toReal ≤ L := by
    simpa [ENNReal.toReal_ofReal hL] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hS_vol
  rw [hG_int, hS_int] at hint_mono
  have hNL : (volume S).toReal * (N : ℝ) ≤ (N : ℝ) * L := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hS_vol_real (Nat.cast_nonneg N)
  linarith [htotal_le, hint_mono, hNL]

private lemma critVals_finset {p : ℂ[X]} (hp : p.Monic) (hdeg : 2 ≤ p.natDegree) :
    ∃ V : Finset ℂ, ∀ z : ℂ, p.derivative.eval z = 0 → p.eval z ∈ V := by
  classical
  have hderiv_ne : p.derivative ≠ 0 := by
    have hlc : p.derivative.coeff (p.natDegree - 1) = (p.natDegree : ℂ) := by
      rw [Polynomial.coeff_derivative]
      have h1 : p.natDegree - 1 + 1 = p.natDegree := by omega
      have hcast : ((p.natDegree - 1 : ℕ) : ℂ) + 1 = (p.natDegree : ℂ) := by exact_mod_cast h1
      rw [h1, hcast, show p.coeff p.natDegree = 1 from hp.leadingCoeff, one_mul]
    intro h0
    rw [h0, Polynomial.coeff_zero] at hlc
    have hne : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact hne hlc.symm
  refine ⟨p.derivative.roots.toFinset.image p.eval, fun z hz => ?_⟩
  refine Finset.mem_image.mpr ⟨z, ?_, rfl⟩
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hderiv_ne).mpr hz)

private lemma badAngles_finset {p : ℂ[X]} (hp : p.Monic) (hdeg : 2 ≤ p.natDegree) :
    ∃ S : Finset ℝ, (∀ t ∈ S, t ∈ Set.Ioo 0 (2 * Real.pi)) ∧
      ∀ t ∈ Set.Ioo 0 (2 * Real.pi),
        (∃ z : ℂ, p.eval z = Complex.exp ((t : ℂ) * Complex.I) ∧ p.derivative.eval z = 0) →
        t ∈ S := by
  classical
  obtain ⟨V, hV⟩ := critVals_finset hp hdeg
  let S : Finset ℝ := (V.image fun w =>
    if h : ∃ t ∈ Set.Ioo 0 (2 * Real.pi), Complex.exp ((t : ℂ) * Complex.I) = w
    then h.choose else 0).filter (fun t => t ∈ Set.Ioo 0 (2 * Real.pi))
  refine ⟨S, fun t ht => (Finset.mem_filter.mp ht).2, fun t ht ⟨z, hze, hzd⟩ => ?_⟩
  · have hw_mem : p.eval z ∈ V := hV z hzd
    have hex : ∃ u ∈ Set.Ioo 0 (2 * Real.pi), Complex.exp ((u : ℂ) * Complex.I) = p.eval z :=
      ⟨t, ht, hze.symm⟩
    have hu_eq : hex.choose = t := exp_mul_I_injOn_Ioo hex.choose_spec.1 ht
      (hex.choose_spec.2.trans hze)
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p.eval z, hw_mem, ?_⟩, ht⟩
    simp only [dif_pos hex, hu_eq]

private lemma partition_Ioo_diff_finset {a b : ℝ} (hab : a < b) (S : Finset ℝ) :
    ∃ (m : ℕ) (hm : 0 < m) (c : ℕ → ℝ),
      c 0 = a ∧ c m = b ∧
      (∀ i j : ℕ, i < j → j ≤ m → c i < c j) ∧
      (∀ s : Fin m, ∀ t ∈ Set.Ioo (c s) (c (s + 1)), t ∉ S) ∧
      (Set.Ioo a b \ (S : Set ℝ) ⊆ ⋃ s : Fin m, Set.Ioo (c s) (c (s + 1))) := by
  classical
  let S₀ : Finset ℝ := S.filter (fun t => a < t ∧ t < b)
  let L : List ℝ := S₀.sort (· ≤ ·)
  let k : ℕ := L.length
  let m : ℕ := k + 1
  have hm : 0 < m := Nat.succ_pos k
  let c : ℕ → ℝ := fun i =>
    if h0 : i = 0 then a
    else if h : i ≤ k then L[i - 1]'(by omega)
    else b
  have hc0 : c 0 = a := by simp [c]
  have hcm : c m = b := by simp [c, m]
  have hL_le := List.pairwise_iff_get.mp (Finset.pairwise_sort S₀ (· ≤ ·))
  have hL_nd : L.Nodup := Finset.sort_nodup S₀ (· ≤ ·)
  have hL_pairwise : ∀ i j : Fin L.length, i < j → L[i] < L[j] := fun i j hij =>
    lt_of_le_of_ne (hL_le i j hij) fun heq => by
      have := (List.nodup_iff_injective_get.mp hL_nd) heq
      exact hij.ne this
  have hL_in : ∀ (i : Fin L.length), L[i] ∈ Set.Ioo a b := fun i => by
    have hmem : L[i] ∈ L := List.get_mem L i
    have hS₀ : L[i] ∈ S₀ := (Finset.mem_sort (r := (· ≤ ·))).mp hmem
    exact (Finset.mem_filter.mp hS₀).2
  have hc_lt : ∀ i j : ℕ, i < j → j ≤ m → c i < c j := by
    intro i j hij hjm
    by_cases hi0 : i = 0
    · subst hi0
      dsimp only [c]
      rw [dif_pos rfl, dif_neg (by omega : j ≠ 0)]
      split_ifs with hj
      · exact (hL_in ⟨j - 1, by omega⟩).1
      · exact hab
    · dsimp only [c]
      rw [dif_neg hi0, dif_neg (by omega : j ≠ 0)]
      have hi_le : i ≤ k := by omega
      rw [dif_pos hi_le]
      split_ifs with hj
      · have hlt : (⟨i - 1, by omega⟩ : Fin L.length) < ⟨j - 1, by omega⟩ := by
          simp only [Fin.lt_def]; omega
        exact hL_pairwise ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩ hlt
      · exact (hL_in ⟨i - 1, by omega⟩).2
  have hc_not : ∀ s : Fin m, ∀ t ∈ Set.Ioo (c s) (c (s + 1)), t ∉ S := by
    intro s t ht htS
    have hcs_ge : a ≤ c s := by
      by_cases h0 : (s : ℕ) = 0
      · rw [h0, hc0]
      · exact (hc_lt 0 s (Nat.pos_of_ne_zero h0) s.isLt.le).le.trans_eq' hc0.symm
    have hcs1_le : c ((s : ℕ) + 1) ≤ b := by
      by_cases h1 : (s : ℕ) + 1 = m
      · rw [h1, hcm]
      · exact (hc_lt ((s : ℕ) + 1) m (by omega) le_rfl).le.trans_eq hcm
    have ht_ab : a < t ∧ t < b := ⟨hcs_ge.trans_lt ht.1, ht.2.trans_le hcs1_le⟩
    have htS₀ : t ∈ S₀ := Finset.mem_filter.mpr ⟨htS, ht_ab⟩
    have htL : t ∈ L := (Finset.mem_sort (r := (· ≤ ·))).mpr htS₀
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp htL
    have hidx_val : (idx : ℕ) + 1 ≤ k := by omega
    have hc_eq : c ((idx : ℕ) + 1) = t := by
      dsimp only [c]
      rw [dif_neg (by omega), dif_pos hidx_val]
      simpa using hidx
    rcases lt_trichotomy ((idx : ℕ) + 1) (s : ℕ) with hlt | heq | hgt
    · have h1 := hc_lt _ _ hlt s.isLt.le
      rw [hc_eq] at h1
      linarith [ht.1]
    · have h1 : c ((idx : ℕ) + 1) = c s := by rw [heq]
      rw [hc_eq] at h1
      linarith [ht.1]
    · have hle : (s : ℕ) + 1 ≤ (idx : ℕ) + 1 := hgt
      by_cases heq2 : (s : ℕ) + 1 = (idx : ℕ) + 1
      · have h1 : c (s + 1) = t := by rw [heq2, hc_eq]
        linarith [ht.2]
      · have h1 := hc_lt (s + 1) ((idx : ℕ) + 1) (by omega) (by omega)
        rw [hc_eq] at h1
        linarith [ht.2]
  have hcover : Set.Ioo a b \ (S : Set ℝ) ⊆ ⋃ s : Fin m, Set.Ioo (c s) (c (s + 1)) := by
    intro t ht
    let K : Finset ℕ := (Finset.range (m + 1)).filter (fun j => t < c j)
    have hm_mem : m ∈ K := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self m), by rw [hcm]; exact ht.1.2⟩
    let j := K.min' ⟨m, hm_mem⟩
    have hj_mem : j ∈ K := Finset.min'_mem K ⟨m, hm_mem⟩
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1)
    have hj_gt : t < c j := (Finset.mem_filter.mp hj_mem).2
    have hj_pos : 0 < j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      rw [hj0, hc0] at hj_gt
      linarith [ht.1.1]
    let s : Fin m := ⟨j - 1, by omega⟩
    have hs1 : (s : ℕ) + 1 = j := by dsimp only [s]; omega
    have hs_le : c s ≤ t := by
      by_contra hlt
      push_neg at hlt
      have hs_mem : (s : ℕ) ∈ K := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hlt⟩
      have hmin := Finset.min'_le K s hs_mem
      omega
    have hs_ne : c s ≠ t := by
      intro hceq
      by_cases hs0 : (s : ℕ) = 0
      · rw [hs0, hc0] at hceq
        linarith [ht.1.1]
      · have hs_le_k : (s : ℕ) ≤ k := by omega
        have hcs_eq : c s = L[(s : ℕ) - 1]'(by omega) := by
          dsimp only [c]; rw [dif_neg hs0, dif_pos hs_le_k]
        have hmemL : t ∈ L := hceq ▸ hcs_eq ▸ List.get_mem L ⟨(s : ℕ) - 1, by omega⟩
        have hmemS₀ : t ∈ S₀ := (Finset.mem_sort (r := (· ≤ ·))).mp hmemL
        exact ht.2 (Finset.mem_filter.mp hmemS₀).1
    refine Set.mem_iUnion.mpr ⟨s, lt_of_le_of_ne hs_le hs_ne, ?_⟩
    rwa [hs1]
  exact ⟨m, hm, c, hc0, hcm, hc_lt, hc_not, hcover⟩

private lemma rootMultiplicityEqOneOfDerivNeZero {p : ℂ[X]} (hp : p ≠ 0) {z : ℂ}
    (hz : p.eval z = 0) (hd : p.derivative.eval z ≠ 0) :
    p.rootMultiplicity z = 1 := by
  have hge1 : 1 ≤ p.rootMultiplicity z :=
    (Polynomial.rootMultiplicity_pos hp).mpr hz
  by_contra hne
  have hge2 : 2 ≤ p.rootMultiplicity z := by omega
  have hdvd : (Polynomial.X - Polynomial.C z) ^ 2 ∣ p :=
    (pow_dvd_pow (Polynomial.X - Polynomial.C z) hge2).trans (Polynomial.pow_rootMultiplicity_dvd p z)
  obtain ⟨r, hr⟩ := hdvd
  have hderiv : p.derivative =
      2 * (Polynomial.X - Polynomial.C z) * r + (Polynomial.X - Polynomial.C z) ^ 2 * r.derivative := by
    rw [hr, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
    simp only [Nat.cast_ofNat, pow_one, map_ofNat]
    ring
  have hdz : p.derivative.eval z = 0 := by
    rw [hderiv]
    simp
  exact hd hdz

private lemma regularFiberChart {p : ℂ[X]} {n : ℕ} (hp : p.Monic) (hd : p.natDegree = n)
    (hn : 1 ≤ n) (w₀ : ℂ) (hreg : ∀ z : ℂ, p.eval z = w₀ → p.derivative.eval z ≠ 0) :
    ∃ (δ ε : ℝ) (z : Fin n → ℂ) (g : Fin n → ℂ → ℂ),
      0 < δ ∧ 0 < ε ∧
      (∀ i j : Fin n, i ≠ j → Disjoint (Metric.ball (z i) ε) (Metric.ball (z j) ε)) ∧
      (∀ j : Fin n, ∀ w ∈ Metric.ball w₀ δ,
        g j w ∈ Metric.ball (z j) ε ∧ p.eval (g j w) = w ∧
        p.derivative.eval (g j w) ≠ 0 ∧
        HasStrictDerivAt (g j) (p.derivative.eval (g j w))⁻¹ w) ∧
      (∀ ζ : ℂ, p.eval ζ ∈ Metric.ball w₀ δ → ∃ j : Fin n, ζ = g j (p.eval ζ)) := by
  classical
  let q : ℂ[X] := p - Polynomial.C w₀
  have hq_monic : q.Monic := hp.sub_of_left (by
    calc (Polynomial.C w₀).degree ≤ 0 := Polynomial.degree_C_le
      _ < (n : WithBot ℕ) := by exact_mod_cast hn
      _ = p.degree := by rw [← hd, Polynomial.degree_eq_natDegree hp.ne_zero])
  have hq_deg : q.natDegree = n := by dsimp only [q]; rw [Polynomial.natDegree_sub_C, hd]
  have hq_splits : q.Splits := IsAlgClosed.splits q
  have hq_card : q.roots.card = n := by rw [← hq_deg]; exact IsAlgClosed.card_roots_eq_natDegree
  have hq_nodup : q.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    rw [Polynomial.count_roots]
    by_cases ha : q.eval a = 0
    · have hpa : p.eval a = w₀ := by
        simpa [q, sub_eq_zero] using ha
      have hda : q.derivative.eval a ≠ 0 := by
        have hdq : q.derivative = p.derivative := by
          dsimp only [q]; rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero]
        rw [hdq]; exact hreg a hpa
      exact (rootMultiplicityEqOneOfDerivNeZero hq_monic.ne_zero ha hda).le
    · rw [Polynomial.rootMultiplicity_eq_zero ha]
      exact zero_le_one
  have hfin_card : q.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup hq_nodup, hq_card]
  let equiv : q.roots.toFinset ≃ Fin n := Fintype.equivFinOfCardEq (by simp [hfin_card])
  let z : Fin n → ℂ := fun j => (equiv.symm j).1
  have hz_inj : Function.Injective z := fun i j h =>
    equiv.symm.injective (Subtype.ext h)
  have hz_eval : ∀ j : Fin n, p.eval (z j) = w₀ := fun j => by
    have hmem : z j ∈ q.roots := Multiset.mem_toFinset.mp (equiv.symm j).2
    simpa [q, sub_eq_zero] using (Polynomial.mem_roots hq_monic.ne_zero).mp hmem
  have hz_all : ∀ ζ : ℂ, p.eval ζ = w₀ → ∃ j : Fin n, ζ = z j := fun ζ hζ => by
    have hmem : ζ ∈ q.roots.toFinset := Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hq_monic.ne_zero).mpr (by simp [q, hζ]))
    refine ⟨equiv ⟨ζ, hmem⟩, ?_⟩
    dsimp only [z]
    simp
  have hq_prod : q = (q.roots.map fun r => Polynomial.X - Polynomial.C r).prod := by
    have h := hq_splits.eq_prod_roots
    rw [hq_monic.leadingCoeff, Polynomial.C_1, one_mul] at h
    exact h
  have hsep : ∀ j : Fin n, ∃ εj > 0,
      (∀ k : Fin n, k ≠ j → 2 * εj < dist (z j) (z k)) ∧
      (∀ x ∈ Metric.ball (z j) εj, p.derivative.eval x ≠ 0) := by
    intro j
    have hdj : p.derivative.eval (z j) ≠ 0 := hreg (z j) (hz_eval j)
    obtain ⟨εd, hεd_pos, hεd⟩ := Metric.continuousAt_iff.mp p.derivative.continuous.continuousAt
      ‖p.derivative.eval (z j)‖ (norm_pos_iff.mpr hdj)
    let others : Finset (Fin n) := Finset.univ.erase j
    let εs : ℝ := if h : others.Nonempty then
      others.inf' h (fun k => dist (z j) (z k) / 3) else 1
    have hεs_pos : 0 < εs := by
      dsimp only [εs]
      split_ifs with h
      · refine (Finset.lt_inf'_iff _).mpr fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        exact div_pos (dist_pos.mpr fun heq => hkj (hz_inj heq.symm)) (by norm_num)
      · norm_num
    refine ⟨min εd εs, lt_min hεd_pos hεs_pos, fun k hkj => ?_, fun x hx => ?_⟩
    · have hk_mem : k ∈ others := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
      have hk_ne : others.Nonempty := ⟨k, hk_mem⟩
      have hle : εs ≤ dist (z j) (z k) / 3 := by
        dsimp only [εs]; rw [dif_pos hk_ne]; exact Finset.inf'_le _ hk_mem
      have hpos : 0 < dist (z j) (z k) := dist_pos.mpr fun heq => hkj (hz_inj heq.symm)
      linarith [min_le_right εd εs]
    · have h1 := hεd ((Metric.mem_ball.mp hx).trans_le (min_le_left _ _))
      intro h0
      rw [h0, Complex.dist_eq, zero_sub, norm_neg] at h1
      exact h1.false
  choose ε_f hε_pos hε_sep hε_deriv using hsep
  let hf : ∀ j : Fin n, HasStrictDerivAt (fun x => p.eval x) (p.derivative.eval (z j)) (z j) :=
    fun j => p.hasStrictDerivAt (z j)
  let g : Fin n → ℂ → ℂ := fun j =>
    (hf j).localInverse (fun x => p.eval x) (p.derivative.eval (z j)) (z j) (hreg (z j) (hz_eval j))
  have hleft : ∀ j : Fin n, ∀ᶠ x in 𝓝 (z j), g j (p.eval x) = x := fun j =>
    (hf j).eventually_left_inverse (hreg (z j) (hz_eval j))
  have hright : ∀ j : Fin n, ∀ᶠ w in 𝓝 w₀, p.eval (g j w) = w := fun j => by
    simpa only [hz_eval j] using (hf j).eventually_right_inverse (hreg (z j) (hz_eval j))
  have hg_cont : ∀ j : Fin n, ContinuousAt (g j) w₀ := fun j => by
    simpa only [hz_eval j] using
      ((hf j).to_localInverse (hreg (z j) (hz_eval j))).hasDerivAt.continuousAt
  have hg_at_w0 : ∀ j : Fin n, g j w₀ = z j := fun j => by
    have h1 := (hleft j).self_of_nhds
    rwa [hz_eval j] at h1
  have hleft_ball : ∀ j : Fin n, ∃ εj' > 0, εj' ≤ ε_f j ∧
      ∀ x ∈ Metric.ball (z j) εj', g j (p.eval x) = x := by
    intro j
    obtain ⟨εj', hεj'_pos, hεj'⟩ := Metric.eventually_nhds_iff.mp (hleft j)
    exact ⟨min εj' (ε_f j), lt_min hεj'_pos (hε_pos j), min_le_right _ _,
      fun x hx => hεj' (hx.trans_le (min_le_left _ _))⟩
  choose ε'_f hε'_pos hε'_le hε'_left using hleft_ball
  let ε : ℝ := (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ ε'_f
  have hε_p : 0 < ε := (Finset.lt_inf'_iff _).mpr fun j _ => hε'_pos j
  have hε_le_f : ∀ j : Fin n, ε ≤ ε'_f j := fun j =>
    Finset.inf'_le _ (Finset.mem_univ j)
  have hright_ball : ∀ j : Fin n, ∃ δj > 0,
      ∀ w ∈ Metric.ball w₀ δj, p.eval (g j w) = w ∧ g j w ∈ Metric.ball (z j) ε := by
    intro j
    obtain ⟨δj₁, hδj₁_pos, hδj₁⟩ := Metric.eventually_nhds_iff.mp (hright j)
    obtain ⟨δj₂, hδj₂_pos, hδj₂⟩ := Metric.continuousAt_iff.mp (hg_cont j) ε hε_p
    refine ⟨min δj₁ δj₂, lt_min hδj₁_pos hδj₂_pos, fun w hw => ⟨?_, ?_⟩⟩
    · exact hδj₁ (hw.trans_le (min_le_left _ _))
    · rw [Metric.mem_ball, ← hg_at_w0 j]
      exact hδj₂ (hw.trans_le (min_le_right _ _))
  choose δ_f hδ_pos hδ_right using hright_ball
  let δ₀ : ℝ := (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ δ_f
  have hδ₀_p : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun j _ => hδ_pos j
  let δ : ℝ := min δ₀ (ε ^ n)
  have hδ_p : 0 < δ := lt_min hδ₀_p (pow_pos hε_p n)
  refine ⟨δ, ε, z, g, hδ_p, hε_p, ?_, ?_, ?_⟩
  · intro i j hij
    refine Set.disjoint_iff.mpr fun x ⟨hxi, hxj⟩ => ?_
    have hε_le_i : ε ≤ ε_f i := (hε_le_f i).trans (hε'_le i)
    have hsep_i : 2 * ε_f i < dist (z i) (z j) := hε_sep i j hij.symm
    have htri : dist (z i) (z j) ≤ dist (z i) x + dist x (z j) := dist_triangle _ _ _
    have hx1 : dist (z i) x < ε := by simpa [dist_comm] using hxi
    have hx2 : dist x (z j) < ε := hxj
    linarith
  · intro j w hw
    have hw_δj : w ∈ Metric.ball w₀ (δ_f j) :=
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hw).trans_le ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))))
    have hgj := hδ_right j w hw_δj
    have hgj_eps' : g j w ∈ Metric.ball (z j) (ε'_f j) :=
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hgj.2).trans_le (hε_le_f j))
    have hgj_ball_ej : g j w ∈ Metric.ball (z j) (ε_f j) :=
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hgj_eps').trans_le (hε'_le j))
    have hd_ne : p.derivative.eval (g j w) ≠ 0 := hε_deriv j _ hgj_ball_ej
    have hball_nhds : Metric.ball (z j) (ε'_f j) ∈ 𝓝 (g j w) :=
      Metric.isOpen_ball.mem_nhds hgj_eps'
    have hleft_loc : ∀ᶠ x in 𝓝 (g j w), g j (p.eval x) = x :=
      Filter.Eventually.mono hball_nhds fun x hx => hε'_left j x hx
    have hsd : HasStrictDerivAt (g j) (p.derivative.eval (g j w))⁻¹ w := by
      have h1 := (p.hasStrictDerivAt (g j w)).to_local_left_inverse hd_ne hleft_loc
      rwa [hgj.1] at h1
    exact ⟨hgj.2, hgj.1, hd_ne, hsd⟩
  · intro ζ hζ
    have hdist_lt : ‖p.eval ζ - w₀‖ < ε ^ n :=
      by simpa only [Complex.dist_eq] using (Metric.mem_ball.mp hζ).trans_le (min_le_right _ _)
    have hmult_norm : ∀ M : Multiset ℂ, ‖M.prod‖ = (M.map norm).prod := fun M =>
      Multiset.induction_on M (by simp) fun a s ih => by simp [norm_mul, ih]
    have hprod : ‖p.eval ζ - w₀‖ = (q.roots.map fun r => ‖ζ - r‖).prod := by
      have hev : p.eval ζ - w₀ = q.eval ζ := by simp [q]
      rw [hev]
      conv_lhs => rw [hq_prod]
      rw [Polynomial.eval_multiset_prod, hmult_norm, Multiset.map_map, Multiset.map_map]
      congr 1
      exact Multiset.map_congr rfl fun r _ => by simp
    have hex_r : ∃ r ∈ q.roots, ‖ζ - r‖ < ε := by
      by_contra hnone
      push_neg at hnone
      have hpow_le : ε ^ n ≤ (q.roots.map fun r => ‖ζ - r‖).prod := by
        have hle : ∀ x ∈ q.roots.map fun r => ‖ζ - r‖, ε ≤ x := by
          intro x hx
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
          exact hnone r hr
        have hcard_m : (q.roots.map fun r => ‖ζ - r‖).card = n := by simp [hq_card]
        have hmult_pow : ∀ (k : ℕ) (M : Multiset ℝ),
            (∀ x ∈ M, ε ≤ x) → M.card = k → 0 < k → ε ^ k ≤ M.prod := by
          intro k M
          revert k
          refine Multiset.induction_on M ?_ ?_
          · intro k _ hcard hk0; simp at hcard_m; simp at hcard; omega
          · intro a s ih k hle' hcard' hk'
            rcases k with _ | m
            · omega
            · simp only [Multiset.card_cons, Nat.succ.injEq] at hcard'
              have ha : ε ≤ a := hle' a (Multiset.mem_cons_self a s)
              have hs_le : ∀ r ∈ s, ε ≤ r := fun r hr => hle' r (Multiset.mem_cons_of_mem hr)
              by_cases hm0 : m = 0
              · subst hm0
                have hs0 : s = 0 := Multiset.card_eq_zero.mp hcard'
                subst hs0
                simpa using ha
              · have hih' := ih m hs_le hcard' (Nat.pos_of_ne_zero hm0)
                rw [Multiset.prod_cons, pow_succ']
                exact mul_le_mul ha hih' (pow_nonneg hε_p.le m) (hε_p.le.trans ha)
        exact hmult_pow n _ hle hcard_m hn
      linarith [hprod, hpow_le, hdist_lt]
    obtain ⟨r, hr, hr_dist⟩ := hex_r
    have hr_eval : p.eval r = w₀ := by
      simpa [q, sub_eq_zero] using (Polynomial.mem_roots hq_monic.ne_zero).mp hr
    obtain ⟨j, hj⟩ := hz_all r hr_eval
    subst hj
    have hζ_mem : ζ ∈ Metric.ball (z j) (ε'_f j) :=
      Metric.mem_ball.mpr (by simpa only [Complex.dist_eq] using hr_dist.trans_le (hε_le_f j))
    exact ⟨j, (hε'_left j ζ hζ_mem).symm⟩

private noncomputable def rescaledPoly (Q : ℂ[X]) (n : ℕ) (r : ℝ) : ℂ[X] :=
  Polynomial.C ((r : ℂ)⁻¹ ^ n) * Q.comp (Polynomial.C (r : ℂ) * Polynomial.X)

private lemma rescaledPoly_props {Q : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hQ : Q.Monic) (hdQ : Q.natDegree = n)
    (hcrit : ∀ z : ℂ, Q.derivative.eval z = 0 → ‖Q.eval z‖ ≤ 1)
    {r : ℝ} (hr : 1 < r) :
    (rescaledPoly Q n r).Monic ∧
    (rescaledPoly Q n r).natDegree = n ∧
    (∀ w : ℂ, (rescaledPoly Q n r).eval w = (r : ℂ)⁻¹ ^ n * Q.eval ((r : ℂ) * w)) ∧
    (∀ c : ℂ, (rescaledPoly Q n r).derivative.eval c = 0 →
      ‖(rescaledPoly Q n r).eval c‖ ≤ r⁻¹ ^ n) := by
  classical
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hrc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hinv_ne : (r : ℂ)⁻¹ ^ n ≠ 0 := pow_ne_zero n (inv_ne_zero hrc_ne)
  let L : ℂ[X] := Polynomial.C (r : ℂ) * Polynomial.X
  have hL_deg : L.natDegree = 1 := Polynomial.natDegree_C_mul_X (r : ℂ) hrc_ne
  have hL_lc : L.leadingCoeff = (r : ℂ) := Polynomial.leadingCoeff_C_mul_X (r : ℂ)
  have hcomp_deg : (Q.comp L).natDegree = n := by
    rw [Polynomial.natDegree_comp, hdQ, hL_deg, mul_one]
  have hcomp_lc : (Q.comp L).leadingCoeff = (r : ℂ) ^ n := by
    rw [Polynomial.leadingCoeff_comp (by rw [hL_deg]; exact one_ne_zero),
      hQ.leadingCoeff, hdQ, hL_lc, one_mul]
  have hr_monic : (rescaledPoly Q n r).Monic := by
    dsimp only [rescaledPoly, Polynomial.Monic]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hcomp_lc, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero n hrc_ne)]
  have hr_deg : (rescaledPoly Q n r).natDegree = n := by
    dsimp only [rescaledPoly]
    rw [Polynomial.natDegree_C_mul hinv_ne, hcomp_deg]
  have hr_eval : ∀ w : ℂ, (rescaledPoly Q n r).eval w = (r : ℂ)⁻¹ ^ n * Q.eval ((r : ℂ) * w) := by
    intro w
    simp [rescaledPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
  refine ⟨hr_monic, hr_deg, hr_eval, fun c hc => ?_⟩
  have hd1 : HasDerivAt (fun x => (rescaledPoly Q n r).eval x)
      ((rescaledPoly Q n r).derivative.eval c) c := (rescaledPoly Q n r).hasDerivAt c
  have hd2 : HasDerivAt (fun x => (r : ℂ)⁻¹ ^ n * Q.eval ((r : ℂ) * x))
      ((r : ℂ)⁻¹ ^ n * (Q.derivative.eval ((r : ℂ) * c) * (r : ℂ))) c := by
    have hlin : HasDerivAt (fun x : ℂ => (r : ℂ) * x) (r : ℂ) c := by
      simpa using (hasDerivAt_id c).const_mul (r : ℂ)
    exact ((Q.hasDerivAt ((r : ℂ) * c)).comp c hlin).const_mul ((r : ℂ)⁻¹ ^ n)
  have hd_eq : (rescaledPoly Q n r).derivative.eval c =
      (r : ℂ)⁻¹ ^ n * (Q.derivative.eval ((r : ℂ) * c) * (r : ℂ)) :=
    hd1.unique (hd2.congr_of_eventuallyEq (Eventually.of_forall fun x => hr_eval x))
  rw [hc] at hd_eq
  have hQdc : Q.derivative.eval ((r : ℂ) * c) = 0 := by
    have hmul : (r : ℂ)⁻¹ ^ n * (r : ℂ) ≠ 0 := mul_ne_zero hinv_ne hrc_ne
    have : (r : ℂ)⁻¹ ^ n * (r : ℂ) * Q.derivative.eval ((r : ℂ) * c) = 0 := by
      linear_combination -hd_eq
    exact (mul_eq_zero.mp this).resolve_left hmul
  rw [hr_eval c, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  calc r⁻¹ ^ n * ‖Q.eval ((r : ℂ) * c)‖ ≤ r⁻¹ ^ n * 1 :=
        mul_le_mul_of_nonneg_left (hcrit _ hQdc) (pow_nonneg (inv_nonneg.mpr hr_pos.le) n)
    _ = r⁻¹ ^ n := mul_one _

private lemma arcSet_Q_r_measure_Ioo_le {n : ℕ} (hn : 3 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ {w | 1 < ‖w‖})
    (hb : BijOn φ {w | 1 < ‖w‖} {z | 1 < ‖Q.eval z‖})
    (he : ∀ w, 1 < ‖w‖ → Q.eval (φ w) = w ^ n)
    {r : ℝ} (hr : 1 < r) {α β : ℝ} (hαβ : α < β)
    (hsub_Ioo : Set.Ioo α β ⊆ Set.Ioo 0 (2 * Real.pi))
    {δ : ℝ} (hδ_pos : 0 ≤ δ) (hβα : β - α ≤ δ) :
    (μH[1] : Measure ℂ) (arcSet (rescaledPoly Q n r) (Set.Ioo α β)) ≤
      ENNReal.ofReal (8 * (n : ℝ) ^ 2 * δ ^ (1 / (n : ℝ))) := by
  classical
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hrc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hn_pos : 0 < n := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hQr_props : (rescaledPoly Q n r).Monic ∧ (rescaledPoly Q n r).natDegree = n ∧
      (∀ w, (rescaledPoly Q n r).eval w = (r : ℂ)⁻¹ ^ n * Q.eval ((r : ℂ) * w)) := by
    have hL : (Polynomial.C (r : ℂ) * Polynomial.X).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X (r : ℂ) hrc_ne
    have hL_lc : (Polynomial.C (r : ℂ) * Polynomial.X).leadingCoeff = (r : ℂ) :=
      Polynomial.leadingCoeff_C_mul_X (r : ℂ)
    have hcomp_deg : (Q.comp (Polynomial.C (r : ℂ) * Polynomial.X)).natDegree = n := by
      rw [Polynomial.natDegree_comp, hdQ, hL, mul_one]
    have hcomp_lc : (Q.comp (Polynomial.C (r : ℂ) * Polynomial.X)).leadingCoeff = (r : ℂ) ^ n := by
      rw [Polynomial.leadingCoeff_comp (by rw [hL]; exact one_ne_zero),
        hQ.leadingCoeff, hdQ, hL_lc, one_mul]
    have hmon : (rescaledPoly Q n r).Monic := by
      dsimp only [rescaledPoly, Polynomial.Monic]
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hcomp_lc, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero n hrc_ne)]
    have hdeg : (rescaledPoly Q n r).natDegree = n := by
      dsimp only [rescaledPoly]
      rw [Polynomial.natDegree_C_mul (pow_ne_zero n (inv_ne_zero hrc_ne)), hcomp_deg]
    refine ⟨hmon, hdeg, fun w => by simp [rescaledPoly]⟩
  let Qr := rescaledPoly Q n r
  have hQr_monic : Qr.Monic := hQr_props.1
  have hQr_deg : Qr.natDegree = n := hQr_props.2.1
  have hQr_eval : ∀ w, Qr.eval w = (r : ℂ)⁻¹ ^ n * Q.eval ((r : ℂ) * w) := hQr_props.2.2
  let W : Fin n → ℝ → ℂ := fun k t =>
    (r : ℂ) * Complex.exp ((((t + 2 * Real.pi * (k : ℝ)) / (n : ℝ) : ℝ) : ℂ) * Complex.I)
  let γ : Fin n → ℝ → ℂ := fun k t => (r : ℂ)⁻¹ * φ (W k t)
  have hW_norm : ∀ k t, ‖W k t‖ = r := fun k t => by
    dsimp only [W]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hW_mem : ∀ k t, 1 < ‖W k t‖ := fun k t => by rw [hW_norm]; exact hr
  have hW_pow : ∀ k t, (W k t) ^ n = (r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I) := by
    intro k t
    dsimp only [W]
    rw [mul_pow, ← Complex.exp_nat_mul]
    congr 1
    have harg : (n : ℂ) * ((((t + 2 * Real.pi * (k : ℝ)) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        (t : ℂ) * Complex.I + (k : ℕ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hn_c]
    rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  have hQr_γ : ∀ k t, Qr.eval (γ k t) = Complex.exp ((t : ℂ) * Complex.I) := by
    intro k t
    dsimp only [γ]
    rw [hQr_eval, mul_inv_cancel_left₀ hrc_ne, he _ (hW_mem k t), hW_pow]
    rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero n hrc_ne)]
  have hcover : arcSet Qr (Set.Ioo α β) ⊆ ⋃ k : Fin n, γ k '' Set.Ioo α β := by
    rintro z ⟨t, ht, hzt⟩
    have hQ_rz : Q.eval ((r : ℂ) * z) = (r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I) := by
      rw [hQr_eval, inv_pow] at hzt
      calc Q.eval ((r : ℂ) * z) = (r : ℂ) ^ n * (((r : ℂ) ^ n)⁻¹ * Q.eval ((r : ℂ) * z)) := by
            rw [mul_inv_cancel_left₀ (pow_ne_zero n hrc_ne)]
        _ = (r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I) := by rw [hzt]
    have hQ_gt : 1 < ‖Q.eval ((r : ℂ) * z)‖ := by
      rw [hQ_rz, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact one_lt_pow₀ hr hn_pos.ne'
    obtain ⟨w, hw1, hwφ⟩ := hb.surjOn hQ_gt
    have hw_pow : w ^ n = (r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I) := by
      rw [← he w hw1, hwφ, hQ_rz]
    let u₀ : ℂ := (r : ℂ) * Complex.exp (((t / (n : ℝ) : ℝ) : ℂ) * Complex.I)
    have hu₀_ne : u₀ ≠ 0 := mul_ne_zero hrc_ne (Complex.exp_ne_zero _)
    have hu₀_pow : u₀ ^ n = (r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I) := by
      dsimp only [u₀]
      rw [mul_pow, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      field_simp [hn_c]
    have hζ_pow : (w / u₀) ^ n = 1 := by
      rw [div_pow, hw_pow, hu₀_pow, div_self (mul_ne_zero (pow_ne_zero n hrc_ne) (Complex.exp_ne_zero _))]
    have hpri := Complex.isPrimitiveRoot_exp n hn_pos.ne'
    haveI : NeZero n := ⟨hn_pos.ne'⟩
    obtain ⟨i, hi_lt, hi_eq⟩ := hpri.eq_pow_of_pow_eq_one hζ_pow
    let k : Fin n := ⟨i, hi_lt⟩
    have hw_eq : w = W k t := by
      have hw_mul : w = u₀ * (Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))) ^ i := by
        rw [hi_eq, mul_div_cancel₀ _ hu₀_ne]
      rw [hw_mul]
      dsimp only [u₀, W, k]
      rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
      congr 1
      congr 1
      push_cast
      field_simp [hn_c]
    refine Set.mem_iUnion.mpr ⟨k, t, ht, ?_⟩
    dsimp only [γ]
    rw [← hw_eq, hwφ, inv_mul_cancel_left₀ hrc_ne]
  let ε₀ : ℝ := (β - α) / 2
  have hε₀_pos : 0 < ε₀ := half_pos (sub_pos.mpr hαβ)
  let u_seq : ℕ → ℝ := fun m => α + ε₀ / ((m + 2 : ℕ) : ℝ)
  let v_seq : ℕ → ℝ := fun m => β - ε₀ / ((m + 2 : ℕ) : ℝ)
  have huv_lt : ∀ m : ℕ, u_seq m < v_seq m := fun m => by
    have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
    have h1 : ε₀ / ((m + 2 : ℕ) : ℝ) ≤ ε₀ / 2 := div_le_div_of_nonneg_left hε₀_pos.le (by norm_num) hm2
    dsimp only [u_seq, v_seq]
    dsimp only [ε₀] at h1 ⊢
    linarith
  have huv_sub : ∀ m : ℕ, Set.Icc (u_seq m) (v_seq m) ⊆ Set.Ioo α β := fun m t ht => by
    have hm_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hstep_pos : 0 < ε₀ / ((m + 2 : ℕ) : ℝ) := div_pos hε₀_pos hm_pos
    exact ⟨by dsimp only [u_seq] at ht; linarith [ht.1], by dsimp only [v_seq] at ht; linarith [ht.2]⟩
  have hIoo_eq : Set.Ioo α β = ⋃ m : ℕ, Set.Icc (u_seq m) (v_seq m) := by
    ext t
    constructor
    · intro ht
      obtain ⟨m, hm⟩ := exists_nat_gt (ε₀ / min (t - α) (β - t))
      have hm_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hmin_pos : 0 < min (t - α) (β - t) := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
      have hstep : ε₀ / ((m + 2 : ℕ) : ℝ) < min (t - α) (β - t) := by
        have hm' : ε₀ / min (t - α) (β - t) < ((m + 2 : ℕ) : ℝ) := by
          have : (m : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m < m + 2)
          linarith
        exact (div_lt_iff₀ hm_pos).mpr ((div_lt_iff₀ hmin_pos).mp hm' |>.trans_eq (mul_comm _ _))
      exact Set.mem_iUnion.mpr ⟨m, by linarith [min_le_left (t - α) (β - t)],
        by linarith [min_le_right (t - α) (β - t)]⟩
    · intro ht
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ht
      exact huv_sub m hm
  have hmon : Monotone (fun m : ℕ => ⋃ k : Fin n, γ k '' Set.Icc (u_seq m) (v_seq m)) := by
    intro m₁ m₂ hm
    refine Set.iUnion_mono fun k => Set.image_mono fun t ht => ?_
    have hle : ((m₁ + 2 : ℕ) : ℝ) ≤ ((m₂ + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m₁ + 2 ≤ m₂ + 2)
    have hd : ε₀ / ((m₂ + 2 : ℕ) : ℝ) ≤ ε₀ / ((m₁ + 2 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left hε₀_pos.le (by positivity) hle
    exact ⟨by dsimp only [u_seq] at *; linarith [ht.1], by dsimp only [v_seq] at *; linarith [ht.2]⟩
  have hunion_eq : (⋃ k : Fin n, γ k '' Set.Ioo α β) =
      ⋃ m : ℕ, ⋃ k : Fin n, γ k '' Set.Icc (u_seq m) (v_seq m) := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_image, hIoo_eq]
    constructor
    · rintro ⟨k, t, ⟨m, hm⟩, rfl⟩; exact ⟨m, k, t, hm, rfl⟩
    · rintro ⟨m, k, t, hm, rfl⟩; exact ⟨k, t, ⟨m, hm⟩, rfl⟩
  refine (measure_mono hcover).trans ?_
  rw [hunion_eq, hmon.measure_iUnion]
  refine iSup_le fun m => ?_
  let u := u_seq m
  let v := v_seq m
  have huv : u < v := huv_lt m
  have huv_Ioo : Set.Icc u v ⊆ Set.Ioo 0 (2 * Real.pi) := fun t ht => hsub_Ioo (huv_sub m ht)
  let W' : Fin n → ℝ → ℂ := fun k t =>
    W k t * Complex.I * (((n : ℝ)⁻¹ : ℝ) : ℂ)
  let γ' : Fin n → ℝ → ℂ := fun k t =>
    (r : ℂ)⁻¹ * (deriv φ (W k t) * W' k t)
  have hW_deriv : ∀ k : Fin n, ∀ t : ℝ, HasDerivAt (W k) (W' k t) t := by
    intro k t
    have harg_d : HasDerivAt
        (fun s : ℝ => (((s + 2 * Real.pi * (k : ℝ)) / (n : ℝ) : ℝ) : ℂ) * Complex.I)
        ((((n : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s + 2 * Real.pi * (k : ℝ)) / (n : ℝ)) (n : ℝ)⁻¹ t := by
        simpa [div_eq_mul_inv] using
          ((hasDerivAt_id t).add_const (2 * Real.pi * (k : ℝ))).mul_const ((n : ℝ)⁻¹)
      have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
      simpa using h2.mul_const Complex.I
    have hexp_d := (Complex.hasDerivAt_exp _).scomp t harg_d
    have hW_d := hexp_d.const_mul (r : ℂ)
    exact hW_d.congr_deriv (by dsimp only [W, W']; rw [smul_eq_mul]; ring)
  have hγ_deriv : ∀ k : Fin n, ∀ t : ℝ, HasDerivAt (γ k) (γ' k t) t := fun k t => by
    have hφ_at : HasDerivAt φ (deriv φ (W k t)) (W k t) :=
      (AnalyticAt.differentiableAt (hφ (W k t) (hW_mem k t))).hasDerivAt
    exact ((hφ_at.comp t (hW_deriv k t)).const_mul (r : ℂ)⁻¹).congr_deriv (by
      dsimp only [γ'])
  have hγ'_cont : ∀ k : Fin n, Continuous (γ' k) := fun k => by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hW_c : ContinuousAt (W k) t := (hW_deriv k t).continuousAt
    have hdφ_c : ContinuousAt (deriv φ) (W k t) := (hφ (W k t) (hW_mem k t)).deriv.continuousAt
    have hW'_c : ContinuousAt (W' k) t := by
      dsimp only [W']
      exact (hW_c.mul continuousAt_const).mul continuousAt_const
    exact continuousAt_const.mul ((hdφ_c.comp hW_c).mul hW'_c)
  have hγ_inj_pair : ∀ k₁ k₂ : Fin n, ∀ t₁ ∈ Set.Icc u v, ∀ t₂ ∈ Set.Icc u v,
      γ k₁ t₁ = γ k₂ t₂ → k₁ = k₂ ∧ t₁ = t₂ := by
    intro k₁ k₂ t₁ ht₁ t₂ ht₂ heq
    have hev1 := hQr_γ k₁ t₁
    have hev2 := hQr_γ k₂ t₂
    rw [heq] at hev1
    have hexp : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((t₂ : ℂ) * Complex.I) :=
      hev1.symm.trans hev2
    have ht_eq : t₁ = t₂ := exp_mul_I_injOn_Ioo (huv_Ioo ht₁) (huv_Ioo ht₂) hexp
    subst ht_eq
    have hφ_eq : φ (W k₁ t₁) = φ (W k₂ t₁) := by
      dsimp only [γ] at heq
      exact mul_left_cancel₀ (inv_ne_zero hrc_ne) heq
    have hW_eq : W k₁ t₁ = W k₂ t₁ :=
      hb.injOn (hW_mem k₁ t₁) (hW_mem k₂ t₁) hφ_eq
    have hexp_k : Complex.exp ((((t₁ + 2 * Real.pi * (k₁ : ℝ)) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((t₁ + 2 * Real.pi * (k₂ : ℝ)) / (n : ℝ) : ℝ) : ℂ) * Complex.I) :=
      mul_left_cancel₀ hrc_ne hW_eq
    have hmem_k : ∀ j : Fin n, (t₁ + 2 * Real.pi * (j : ℝ)) / (n : ℝ) ∈ Set.Ioo 0 (2 * Real.pi) := fun j => by
      have ht_in := huv_Ioo ht₁
      have ht1_pos : 0 < t₁ := ht_in.1
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      have hj1 : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
      constructor
      · positivity
      · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
        nlinarith [ht_in.2, Real.pi_pos]
    have harg_eq := exp_mul_I_injOn_Ioo (hmem_k k₁) (hmem_k k₂) hexp_k
    have hk_eq_r : (k₁ : ℝ) = (k₂ : ℝ) := by
      have h1 : (t₁ + 2 * Real.pi * (k₁ : ℝ)) = (t₁ + 2 * Real.pi * (k₂ : ℝ)) := by
        calc t₁ + 2 * Real.pi * (k₁ : ℝ) = ((t₁ + 2 * Real.pi * (k₁ : ℝ)) / (n : ℝ)) * (n : ℝ) := by
              field_simp [hn0]
          _ = ((t₁ + 2 * Real.pi * (k₂ : ℝ)) / (n : ℝ)) * (n : ℝ) := by rw [harg_eq]
          _ = t₁ + 2 * Real.pi * (k₂ : ℝ) := by field_simp [hn0]
      nlinarith [Real.pi_pos]
    have hk_eq : k₁ = k₂ := Fin.ext (by exact_mod_cast hk_eq_r)
    exact ⟨hk_eq, rfl⟩
  have hpiece_eq : ∀ k : Fin n,
      (μH[1] : Measure ℂ) (γ k '' Set.Icc u v) =
        ENNReal.ofReal (∫ t in u..v, ‖γ' k t‖) := fun k =>
    hausdorffMeasure_one_image_Icc_eq_integral huv.le
      (fun t₁ ht₁ t₂ ht₂ h => (hγ_inj_pair k k t₁ ht₁ t₂ ht₂ h).2)
      (fun t _ => hγ_deriv k t) (hγ'_cont k).continuousOn
  have hunion_le : (μH[1] : Measure ℂ) (⋃ k : Fin n, γ k '' Set.Icc u v) ≤
      ∑ k : Fin n, ENNReal.ofReal (∫ t in u..v, ‖γ' k t‖) := by
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    exact Finset.sum_le_sum fun k _ => (hpiece_eq k).le
  have hsum_ofReal : ∑ k : Fin n, ENNReal.ofReal (∫ t in u..v, ‖γ' k t‖) =
      ENNReal.ofReal (∑ k : Fin n, ∫ t in u..v, ‖γ' k t‖) :=
    (ENNReal.ofReal_sum_of_nonneg fun k _ =>
      intervalIntegral.integral_nonneg huv.le fun _ _ => norm_nonneg _).symm
  rw [hsum_ofReal] at hunion_le
  refine hunion_le.trans (ENNReal.ofReal_le_ofReal ?_)
  -- Bound norm by |Re'| + |Im'| and apply Banach indicatrix
  have hnorm_le : ∀ w : ℂ, ‖w‖ ≤ |w.re| + |w.im| := fun w => by
    calc ‖w‖ = ‖(w.re : ℂ) + (w.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(w.re : ℂ)‖ + ‖(w.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |w.re| + |w.im| := by simp [Complex.norm_real, Real.norm_eq_abs]
  have hsplit_int : ∑ k : Fin n, ∫ t in u..v, ‖γ' k t‖ ≤
      (∑ k : Fin n, ∫ t in u..v, |(γ' k t).re|) + (∑ k : Fin n, ∫ t in u..v, |(γ' k t).im|) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hint1 : IntervalIntegrable (fun t => |(γ' k t).re|) volume u v :=
      (Complex.continuous_re.comp (hγ'_cont k)).abs.intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun t => |(γ' k t).im|) volume u v :=
      (Complex.continuous_im.comp (hγ'_cont k)).abs.intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_mono_on huv.le
      ((hγ'_cont k).norm.intervalIntegrable _ _) (hint1.add hint2) fun t _ => hnorm_le _
  have hre_deriv : ∀ k : Fin n, ∀ t ∈ Set.Icc u v,
      HasDerivAt (fun s => (γ k s).re) (γ' k t).re t := fun k t _ =>
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hγ_deriv k t)).congr_deriv rfl
  have him_deriv : ∀ k : Fin n, ∀ t ∈ Set.Icc u v,
      HasDerivAt (fun s => (γ k s).im) (γ' k t).im t := fun k t _ =>
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hγ_deriv k t)).congr_deriv rfl
  have heval_near : ∀ k : Fin n, ∀ t ∈ Set.Icc u v,
      ‖Qr.eval (γ k t) - Complex.exp ((u : ℂ) * Complex.I)‖ ≤ δ := by
    intro k t ht
    rw [hQr_γ k t]
    have hftc : Complex.exp ((t : ℂ) * Complex.I) - Complex.exp ((u : ℂ) * Complex.I) =
        ∫ s in u..t, Complex.exp ((s : ℂ) * Complex.I) * Complex.I := by
      have hd : ∀ s ∈ Set.uIcc u t,
          HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
            (Complex.exp ((s : ℂ) * Complex.I) * Complex.I) s := fun s _ => by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I s := by
          simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)).mul_const Complex.I
        exact ((Complex.hasDerivAt_exp ((s : ℂ) * Complex.I)).scomp s h1).congr_deriv
          (by rw [smul_eq_mul, mul_comm])
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((Complex.continuous_ofReal.mul continuous_const).cexp.mul continuous_const).intervalIntegrable _ _)).symm
    rw [hftc]
    calc ‖∫ s in u..t, Complex.exp ((s : ℂ) * Complex.I) * Complex.I‖
        ≤ ∫ s in u..t, ‖Complex.exp ((s : ℂ) * Complex.I) * Complex.I‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ = t - u := by
          simp_rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
          simp [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ β - α := by
          have := huv_sub m ht
          have hu_in := huv_sub m ⟨le_rfl, huv.le⟩
          linarith [this.2, hu_in.1]
      _ ≤ δ := hβα
  obtain ⟨Roots, hRoots_card, hRoots⟩ :=
    monic_sub_eval_le_exists_root hQr_monic hQr_deg (by omega)
      (Complex.exp ((u : ℂ) * Complex.I)) hδ_pos
  let S_re : Set ℝ := ⋃ w ∈ Roots, Set.Icc (w.re - δ ^ (1 / (n : ℝ))) (w.re + δ ^ (1 / (n : ℝ)))
  let S_im : Set ℝ := ⋃ w ∈ Roots, Set.Icc (w.im - δ ^ (1 / (n : ℝ))) (w.im + δ ^ (1 / (n : ℝ)))
  have hSre_meas : MeasurableSet S_re :=
    Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc
  have hSim_meas : MeasurableSet S_im :=
    Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc
  have hL_nn : 0 ≤ 2 * (n : ℝ) * δ ^ (1 / (n : ℝ)) := by positivity
  have hSre_vol : volume S_re ≤ ENNReal.ofReal (2 * (n : ℝ) * δ ^ (1 / (n : ℝ))) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hterm : ∀ w ∈ Roots, volume (Set.Icc (w.re - δ ^ (1 / (n : ℝ))) (w.re + δ ^ (1 / (n : ℝ)))) ≤
        ENNReal.ofReal (2 * δ ^ (1 / (n : ℝ))) := fun w _ => by
      rw [Real.volume_Icc]
      refine ENNReal.ofReal_le_ofReal (by linarith)
    calc ∑ w ∈ Roots, volume (Set.Icc (w.re - δ ^ (1 / (n : ℝ))) (w.re + δ ^ (1 / (n : ℝ))))
        ≤ ∑ _w ∈ Roots, ENNReal.ofReal (2 * δ ^ (1 / (n : ℝ))) := Finset.sum_le_sum hterm
      _ = (Roots.card : ENNReal) * ENNReal.ofReal (2 * δ ^ (1 / (n : ℝ))) := by simp
      _ ≤ (n : ENNReal) * ENNReal.ofReal (2 * δ ^ (1 / (n : ℝ))) := by gcongr
      _ = ENNReal.ofReal (n : ℝ) * ENNReal.ofReal (2 * δ ^ (1 / (n : ℝ))) := by
          rw [ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal (2 * (n : ℝ) * δ ^ (1 / (n : ℝ))) := by
          rw [← ENNReal.ofReal_mul (Nat.cast_nonneg n)]; ring_nf
  have hSim_vol : volume S_im ≤ ENNReal.ofReal (2 * (n : ℝ) * δ ^ (1 / (n : ℝ))) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hterm : ∀ w ∈ Roots, volume (Set.Icc (w.im - δ ^ (1 / (n : ℝ))) (w.im + δ ^ (1 / (n : ℝ)))) ≤
        ENNReal.ofReal (2 * δ ^ (1 / (n : ℝ))) := fun w _ => by
      rw [Real.volume_Icc]
      refine ENNReal.ofReal_le_ofReal (by linarith)
    calc ∑ w ∈ Roots, volume (Set.Icc (w.im - δ ^ (1 / (n : ℝ))) (w.im + δ ^ (1 / (n : ℝ))))
        ≤ ∑ _w ∈ Roots, ENNReal.ofReal (2 * δ ^ (1 / (n : ℝ))) := Finset.sum_le_sum hterm
      _ = (Roots.card : ENNReal) * ENNReal.ofReal (2 * δ ^ (1 / (n : ℝ))) := by simp
      _ ≤ (n : ENNReal) * ENNReal.ofReal (2 * δ ^ (1 / (n : ℝ))) := by gcongr
      _ = ENNReal.ofReal (n : ℝ) * ENNReal.ofReal (2 * δ ^ (1 / (n : ℝ))) := by
          rw [ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal (2 * (n : ℝ) * δ ^ (1 / (n : ℝ))) := by
          rw [← ENNReal.ofReal_mul (Nat.cast_nonneg n)]; ring_nf
  have hSre_mem : ∀ k : Fin n, ∀ t ∈ Set.Icc u v, (γ k t).re ∈ S_re := fun k t ht => by
    obtain ⟨w, hw, hwdist⟩ := hRoots (γ k t) (heval_near k t ht)
    refine Set.mem_biUnion hw ?_
    have hre : |(γ k t - w).re| ≤ ‖γ k t - w‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, abs_le] at hre
    exact ⟨by linarith, by linarith⟩
  have hSim_mem : ∀ k : Fin n, ∀ t ∈ Set.Icc u v, (γ k t).im ∈ S_im := fun k t ht => by
    obtain ⟨w, hw, hwdist⟩ := hRoots (γ k t) (heval_near k t ht)
    refine Set.mem_biUnion hw ?_
    have him : |(γ k t - w).im| ≤ ‖γ k t - w‖ := Complex.abs_im_le_norm _
    rw [Complex.sub_im, abs_le] at him
    exact ⟨by linarith, by linarith⟩
  have hre_card : ∀ y : ℝ, ∃ F : Finset (Fin n × ℝ),
      (∀ k : Fin n, ∀ t ∈ Set.Icc u v, (γ k t).re = y → (k, t) ∈ F) ∧ F.card ≤ 2 * n := by
    intro y
    obtain ⟨Fℂ, hFℂ_card, hFℂ⟩ := lemniscate_inter_re_subset_finset hQr_monic (by omega : 1 ≤ Qr.natDegree) y
    rw [hQr_deg] at hFℂ_card
    let Sℂ : Finset ℂ := Fℂ.filter (fun z => ∃ p : Fin n × ℝ, p.2 ∈ Set.Icc u v ∧ γ p.1 p.2 = z)
    let F : Finset (Fin n × ℝ) := Sℂ.attach.image
      (fun z => (Finset.mem_filter.mp z.2).2.choose)
    refine ⟨F, fun k t ht hre => ?_, ?_⟩
    · have hlem : γ k t ∈ Erdos114.lemniscate Qr :=
        arcSet_subset_lemniscate Qr (Set.Icc u v) ⟨t, ht, hQr_γ k t⟩
      have hmemℂ : γ k t ∈ Fℂ := hFℂ (γ k t) hlem hre
      have hex : ∃ p : Fin n × ℝ, p.2 ∈ Set.Icc u v ∧ γ p.1 p.2 = γ k t := ⟨(k, t), ht, rfl⟩
      have hmemS : γ k t ∈ Sℂ := Finset.mem_filter.mpr ⟨hmemℂ, hex⟩
      have hspec := (Finset.mem_filter.mp hmemS).2.choose_spec
      have hch := hγ_inj_pair _ k _ hspec.1 t ht hspec.2
      have hch_eq : (Finset.mem_filter.mp hmemS).2.choose = (k, t) := Prod.ext hch.1 hch.2
      refine Finset.mem_image.mpr ⟨⟨γ k t, hmemS⟩, Finset.mem_attach _ _, hch_eq⟩
    · calc F.card ≤ Sℂ.attach.card := Finset.card_image_le
        _ = Sℂ.card := Finset.card_attach
        _ ≤ Fℂ.card := Finset.card_filter_le _ _
        _ ≤ 2 * n := hFℂ_card
  have him_card : ∀ y : ℝ, ∃ F : Finset (Fin n × ℝ),
      (∀ k : Fin n, ∀ t ∈ Set.Icc u v, (γ k t).im = y → (k, t) ∈ F) ∧ F.card ≤ 2 * n := by
    intro y
    obtain ⟨Fℂ, hFℂ_card, hFℂ⟩ := lemniscate_inter_im_subset_finset hQr_monic (by omega : 1 ≤ Qr.natDegree) y
    rw [hQr_deg] at hFℂ_card
    let Sℂ : Finset ℂ := Fℂ.filter (fun z => ∃ p : Fin n × ℝ, p.2 ∈ Set.Icc u v ∧ γ p.1 p.2 = z)
    let F : Finset (Fin n × ℝ) := Sℂ.attach.image
      (fun z => (Finset.mem_filter.mp z.2).2.choose)
    refine ⟨F, fun k t ht him => ?_, ?_⟩
    · have hlem : γ k t ∈ Erdos114.lemniscate Qr :=
        arcSet_subset_lemniscate Qr (Set.Icc u v) ⟨t, ht, hQr_γ k t⟩
      have hmemℂ : γ k t ∈ Fℂ := hFℂ (γ k t) hlem him
      have hex : ∃ p : Fin n × ℝ, p.2 ∈ Set.Icc u v ∧ γ p.1 p.2 = γ k t := ⟨(k, t), ht, rfl⟩
      have hmemS : γ k t ∈ Sℂ := Finset.mem_filter.mpr ⟨hmemℂ, hex⟩
      have hspec := (Finset.mem_filter.mp hmemS).2.choose_spec
      have hch := hγ_inj_pair _ k _ hspec.1 t ht hspec.2
      have hch_eq : (Finset.mem_filter.mp hmemS).2.choose = (k, t) := Prod.ext hch.1 hch.2
      refine Finset.mem_image.mpr ⟨⟨γ k t, hmemS⟩, Finset.mem_attach _ _, hch_eq⟩
    · calc F.card ≤ Sℂ.attach.card := Finset.card_image_le
        _ = Sℂ.card := Finset.card_attach
        _ ≤ Fℂ.card := Finset.card_filter_le _ _
        _ ≤ 2 * n := hFℂ_card
  have hre_bd := sum_integral_abs_deriv_le huv hn_pos hre_deriv
    (fun k => (Complex.continuous_re.comp (hγ'_cont k)).continuousOn)
    hSre_meas hL_nn hSre_vol hSre_mem (N := 2 * n) hre_card
  have him_bd := sum_integral_abs_deriv_le huv hn_pos him_deriv
    (fun k => (Complex.continuous_im.comp (hγ'_cont k)).continuousOn)
    hSim_meas hL_nn hSim_vol hSim_mem (N := 2 * n) him_card
  calc ∑ k : Fin n, ∫ t in u..v, ‖γ' k t‖
      ≤ (∑ k : Fin n, ∫ t in u..v, |(γ' k t).re|) + (∑ k : Fin n, ∫ t in u..v, |(γ' k t).im|) :=
        hsplit_int
    _ ≤ ((2 * n : ℕ) : ℝ) * (2 * (n : ℝ) * δ ^ (1 / (n : ℝ))) +
        ((2 * n : ℕ) : ℝ) * (2 * (n : ℝ) * δ ^ (1 / (n : ℝ))) := add_le_add hre_bd him_bd
    _ = 8 * (n : ℝ) ^ 2 * δ ^ (1 / (n : ℝ)) := by push_cast; ring

private lemma arcSet_good_Icc_Q_r_bound {n : ℕ} (hn : 3 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {a b : ℝ} (hab : a < b) (hsub : Set.Icc a b ⊆ Set.Ioo 0 (2 * Real.pi))
    (hreg : ∀ t ∈ Set.Icc a b, ∀ z : ℂ, Q.eval z = Complex.exp ((t : ℂ) * Complex.I) →
      Q.derivative.eval z ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₁ : ℝ, 1 < r₁ ∧ ∀ r : ℝ, r ∈ Set.Ioo 1 r₁ →
      (μH[1] : Measure ℂ) (arcSet (rescaledPoly Q n r) (Set.Icc a b)) ≤
        (μH[1] : Measure ℂ) (arcSet Q (Set.Icc a b)) + ENNReal.ofReal ε := by
  classical
  have hchart : ∀ t : {x // x ∈ Set.Icc a b},
      ∃ (δ ε_b : ℝ) (z : Fin n → ℂ) (g : Fin n → ℂ → ℂ),
        0 < δ ∧ 0 < ε_b ∧
        (∀ i j : Fin n, i ≠ j → Disjoint (Metric.ball (z i) ε_b) (Metric.ball (z j) ε_b)) ∧
        (∀ j : Fin n, ∀ w ∈ Metric.ball (Complex.exp ((t.1 : ℂ) * Complex.I)) δ,
          g j w ∈ Metric.ball (z j) ε_b ∧ Q.eval (g j w) = w ∧
          Q.derivative.eval (g j w) ≠ 0 ∧
          HasStrictDerivAt (g j) (Q.derivative.eval (g j w))⁻¹ w) ∧
        (∀ ζ : ℂ, Q.eval ζ ∈ Metric.ball (Complex.exp ((t.1 : ℂ) * Complex.I)) δ →
          ∃ j : Fin n, ζ = g j (Q.eval ζ)) := fun t =>
    regularFiberChart hQ hdQ (by omega) (Complex.exp ((t.1 : ℂ) * Complex.I)) (hreg t.1 t.2)
  choose δ_c ε_c z_c g_c hδ_c_pos hε_c_pos hdisj_c hmap_c hsurj_c using hchart
  let U_c : {x // x ∈ Set.Icc a b} → Set ℝ := fun t =>
    (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I)) ⁻¹'
      Metric.ball (Complex.exp ((t.1 : ℂ) * Complex.I)) (δ_c t / 2)
  have hU_open : ∀ t, IsOpen (U_c t) := fun t =>
    Metric.isOpen_ball.preimage (by fun_prop)
  have hU_cover : Set.Icc a b ⊆ ⋃ t : {x // x ∈ Set.Icc a b}, U_c t := fun s hs =>
    Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (half_pos (hδ_c_pos ⟨s, hs⟩))⟩
  obtain ⟨Δ, hΔ_pos, hΔ⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hU_open hU_cover
  obtain ⟨M, hM_gt⟩ := exists_nat_gt ((b - a) / Δ)
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0, Nat.cast_zero] at hM_gt
    have : 0 < (b - a) / Δ := div_pos (sub_pos.mpr hab) hΔ_pos
    linarith
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstep_lt : (b - a) / (M : ℝ) < Δ := (div_lt_iff₀ hM_real).mpr (((div_lt_iff₀ hΔ_pos).mp hM_gt).trans_eq (mul_comm _ _))
  let u_k : Fin M → ℝ := fun k => gridPt a b M k
  let v_k : Fin M → ℝ := fun k => gridPt a b M (k + 1)
  have huv_k : ∀ k : Fin M, u_k k < v_k k := fun k => by
    dsimp only [u_k, v_k]
    have h1 := gridPt_succ_sub a b hM_pos k
    have h2 : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hab) hM_real
    linarith
  have hsub_k : ∀ k : Fin M, Set.Icc (u_k k) (v_k k) ⊆ Set.Icc a b := fun k =>
    Set.Icc_subset_Icc (gridPt_mem_Icc hab.le hM_pos k.isLt.le).1
      (gridPt_mem_Icc hab.le hM_pos k.isLt).2
  have hball_k : ∀ k : Fin M, ∃ t₀ : {x // x ∈ Set.Icc a b},
      Set.Icc (u_k k) (v_k k) ⊆ U_c t₀ := by
    intro k
    let mid : ℝ := (u_k k + v_k k) / 2
    have hmid_mem : mid ∈ Set.Icc a b := hsub_k k
      (by dsimp only [mid]; exact ⟨by linarith [(huv_k k)], by linarith [(huv_k k)]⟩)
    obtain ⟨t₀, ht₀⟩ := hΔ mid hmid_mem
    refine ⟨t₀, fun t ht => ht₀ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have hsub_eq : v_k k - u_k k = (b - a) / (M : ℝ) := gridPt_succ_sub a b hM_pos k
    rw [abs_lt]
    dsimp only [mid]
    constructor <;> linarith [ht.1, ht.2, hsub_eq, hstep_lt]
  choose t_of ht_of using hball_k
  let δ_min : ℝ := (Finset.univ : Finset (Fin M)).inf'
    ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩ (fun k => δ_c (t_of k) / 2)
  have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff _).mpr fun k _ => half_pos (hδ_c_pos _)
  have hr_cont : ContinuousAt (fun r : ℝ => r ^ n - 1) 1 := by fun_prop
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := Metric.continuousAt_iff.mp hr_cont (δ_min / 2) (half_pos hδ_min_pos)
  let r₀ : ℝ := 1 + ρ₀ / 2
  have hr₀_gt : 1 < r₀ := by dsimp only [r₀]; linarith
  have hpow_near : ∀ r ∈ Set.Icc (1 : ℝ) r₀, |r ^ n - 1| < δ_min / 2 := fun r hr => by
    have hd : dist r 1 < ρ₀ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hr.1], by dsimp only [r₀] at hr; linarith [hr.2]⟩
    simpa [Real.dist_eq] using hρ₀ hd
  have hball_in : ∀ k : Fin M, ∀ r ∈ Set.Icc (1 : ℝ) r₀, ∀ t ∈ Set.Icc (u_k k) (v_k k),
      (r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I) ∈
        Metric.ball (Complex.exp (((t_of k).1 : ℂ) * Complex.I)) (δ_c (t_of k)) := by
    intro k r hr t ht
    have ht_in : Complex.exp ((t : ℂ) * Complex.I) ∈
        Metric.ball (Complex.exp (((t_of k).1 : ℂ) * Complex.I)) (δ_c (t_of k) / 2) :=
      ht_of k ht
    have hdiff : ‖(r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I) -
        Complex.exp ((t : ℂ) * Complex.I)‖ < δ_min / 2 := by
      have heq : (r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I) =
          (((r ^ n - 1 : ℝ) : ℂ)) * Complex.exp ((t : ℂ) * Complex.I) := by
        push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hpow_near r hr
    have hle_min : δ_min ≤ δ_c (t_of k) / 2 := Finset.inf'_le _ (Finset.mem_univ k)
    rw [Metric.mem_ball, Complex.dist_eq] at ht_in ⊢
    calc ‖(r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I) -
          Complex.exp (((t_of k).1 : ℂ) * Complex.I)‖
        ≤ ‖(r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I)‖ +
          ‖Complex.exp ((t : ℂ) * Complex.I) - Complex.exp (((t_of k).1 : ℂ) * Complex.I)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < δ_min / 2 + δ_c (t_of k) / 2 := add_lt_add hdiff ht_in
      _ ≤ δ_c (t_of k) := by linarith
  -- Exact arcSet measure formula on each subinterval Icc (u_k k) (v_k k) for r in Icc 1 r₀
  let integrand : Fin M → Fin n → ℝ → ℝ → ℝ := fun k j r t =>
    r ^ (n - 1) * ‖Q.derivative.eval (g_c (t_of k) j ((r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I)))‖⁻¹
  have harc_formula : ∀ k : Fin M, ∀ r ∈ Set.Icc (1 : ℝ) r₀,
      (μH[1] : Measure ℂ) (arcSet (if r = 1 then Q else rescaledPoly Q n r)
        (Set.Icc (u_k k) (v_k k))) =
        ENNReal.ofReal (∑ j : Fin n, ∫ t in u_k k..v_k k, integrand k j r t) := by
    intro k r hr
    have hr_pos : 0 < r := by linarith [hr.1]
    have hrc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    let P_r : ℂ[X] := if r = 1 then Q else rescaledPoly Q n r
    have hP_eval : ∀ z : ℂ, P_r.eval z = (r : ℂ)⁻¹ ^ n * Q.eval ((r : ℂ) * z) := fun z => by
      dsimp only [P_r]
      split_ifs with h1
      · subst h1; simp
      · have hL : (Polynomial.C (r : ℂ) * Polynomial.X).eval z = (r : ℂ) * z := by simp
        simp [rescaledPoly, hL]
    let γ : Fin n → ℝ → ℂ := fun j t =>
      (r : ℂ)⁻¹ * g_c (t_of k) j ((r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I))
    let γ' : Fin n → ℝ → ℂ := fun j t =>
      (r : ℂ)⁻¹ * ((Q.derivative.eval (g_c (t_of k) j ((r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I))))⁻¹ *
        ((r : ℂ) ^ n * (Complex.exp ((t : ℂ) * Complex.I) * Complex.I)))
    have hP_set : arcSet P_r (Set.Icc (u_k k) (v_k k)) =
        ⋃ j : Fin n, γ j '' Set.Icc (u_k k) (v_k k) := by
      ext z
      constructor
      · rintro ⟨t, ht, hzt⟩
        have hmem_ball := hball_in k r hr t ht
        have hQ_eq : Q.eval ((r : ℂ) * z) = (r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I) := by
          rw [hP_eval, inv_pow] at hzt
          calc Q.eval ((r : ℂ) * z) = (r : ℂ) ^ n * (((r : ℂ) ^ n)⁻¹ * Q.eval ((r : ℂ) * z)) := by
                rw [mul_inv_cancel_left₀ (pow_ne_zero n hrc_ne)]
            _ = (r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I) := by rw [hzt]
        obtain ⟨j, hj⟩ := hsurj_c (t_of k) ((r : ℂ) * z) (hQ_eq.symm ▸ hmem_ball)
        refine Set.mem_iUnion.mpr ⟨j, t, ht, ?_⟩
        dsimp only [γ]
        rw [hQ_eq] at hj
        rw [← hj, inv_mul_cancel_left₀ hrc_ne]
      · intro hz
        obtain ⟨j, t, ht, rfl⟩ := Set.mem_iUnion.mp hz
        refine ⟨t, ht, ?_⟩
        rw [hP_eval]
        dsimp only [γ]
        rw [mul_inv_cancel_left₀ hrc_ne, (hmap_c (t_of k) j _ (hball_in k r hr t ht)).2.1,
          inv_pow, inv_mul_cancel_left₀ (pow_ne_zero n hrc_ne)]
    have hγ_deriv : ∀ j : Fin n, ∀ t ∈ Set.Icc (u_k k) (v_k k), HasDerivAt (γ j) (γ' j t) t := by
      intro j t ht
      have hw_mem := hball_in k r hr t ht
      have hg_d := HasStrictDerivAt.hasDerivAt (hmap_c (t_of k) j _ hw_mem).2.2.2
      have harg_d : HasDerivAt (fun s : ℝ => (r : ℂ) ^ n * Complex.exp ((s : ℂ) * Complex.I))
          ((r : ℂ) ^ n * (Complex.exp ((t : ℂ) * Complex.I) * Complex.I)) t := by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
        exact ((Complex.hasDerivAt_exp _).scomp t h1).const_mul ((r : ℂ) ^ n) |>.congr_deriv (by
          rw [smul_eq_mul]; ring)
      exact ((hg_d.comp t harg_d).const_mul (r : ℂ)⁻¹).congr_deriv (by
        dsimp only [γ'])
    have hγ'_cont : ∀ j : Fin n, ContinuousOn (γ' j) (Set.Icc (u_k k) (v_k k)) := fun j t ht => by
      have hw_mem := hball_in k r hr t ht
      have hg_c : ContinuousAt (g_c (t_of k) j) ((r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I)) :=
        (hmap_c (t_of k) j _ hw_mem).2.2.2.hasDerivAt.continuousAt
      have hexp_c : ContinuousAt (fun s : ℝ => (r : ℂ) ^ n * Complex.exp ((s : ℂ) * Complex.I)) t := by
        fun_prop
      have hd_ne : Q.derivative.eval (g_c (t_of k) j ((r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I))) ≠ 0 :=
        (hmap_c (t_of k) j _ hw_mem).2.2.1
      have hcomp_g : ContinuousAt (fun s : ℝ => g_c (t_of k) j ((r : ℂ) ^ n * Complex.exp ((s : ℂ) * Complex.I))) t :=
        ContinuousAt.comp hg_c hexp_c
      have hinv_c : ContinuousAt (fun s : ℝ =>
          (Q.derivative.eval (g_c (t_of k) j ((r : ℂ) ^ n * Complex.exp ((s : ℂ) * Complex.I))))⁻¹) t :=
        (ContinuousAt.comp Q.derivative.continuous.continuousAt hcomp_g).inv₀ hd_ne
      have htot : ContinuousAt (γ' j) t :=
        continuousAt_const.mul (hinv_c.mul (continuousAt_const.mul ((by fun_prop : Continuous (fun s : ℝ =>
          Complex.exp ((s : ℂ) * Complex.I) * Complex.I)).continuousAt)))
      exact htot.continuousWithinAt
    have hγ_inj : ∀ j : Fin n, Set.InjOn (γ j) (Set.Icc (u_k k) (v_k k)) := by
      intro j t₁ ht₁ t₂ ht₂ heq
      have hev1 := (hmap_c (t_of k) j _ (hball_in k r hr t₁ ht₁)).2.1
      have hev2 := (hmap_c (t_of k) j _ (hball_in k r hr t₂ ht₂)).2.1
      have hgeq : g_c (t_of k) j ((r : ℂ) ^ n * Complex.exp ((t₁ : ℂ) * Complex.I)) =
          g_c (t_of k) j ((r : ℂ) ^ n * Complex.exp ((t₂ : ℂ) * Complex.I)) := by
        dsimp only [γ] at heq
        exact mul_left_cancel₀ (inv_ne_zero hrc_ne) heq
      have hQ1 : Q.eval (g_c (t_of k) j ((r : ℂ) ^ n * Complex.exp ((t₁ : ℂ) * Complex.I))) =
          Q.eval (g_c (t_of k) j ((r : ℂ) ^ n * Complex.exp ((t₂ : ℂ) * Complex.I))) :=
        congrArg Q.eval hgeq
      rw [hev1, hev2] at hQ1
      have hexp : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((t₂ : ℂ) * Complex.I) :=
        mul_left_cancel₀ (pow_ne_zero n hrc_ne) hQ1
      exact exp_mul_I_injOn_Ioo (hsub (hsub_k k ht₁)) (hsub (hsub_k k ht₂)) hexp
    have hγ_disj : PairwiseDisjoint (Finset.univ : Finset (Fin n)) (fun j => γ j '' Set.Icc (u_k k) (v_k k)) := by
      intro i _ j _ hij
      refine Set.disjoint_iff.mpr fun z ⟨⟨t₁, ht₁, h1⟩, ⟨t₂, ht₂, h2⟩⟩ => ?_
      have hrz1 : (r : ℂ) * z ∈ Metric.ball (z_c (t_of k) i) (ε_c (t_of k)) := by
        rw [← h1]; dsimp only [γ]; rw [mul_inv_cancel_left₀ hrc_ne]
        exact (hmap_c (t_of k) i _ (hball_in k r hr t₁ ht₁)).1
      have hrz2 : (r : ℂ) * z ∈ Metric.ball (z_c (t_of k) j) (ε_c (t_of k)) := by
        rw [← h2]; dsimp only [γ]; rw [mul_inv_cancel_left₀ hrc_ne]
        exact (hmap_c (t_of k) j _ (hball_in k r hr t₂ ht₂)).1
      exact Set.disjoint_left.mp (hdisj_c (t_of k) i j hij) hrz1 hrz2
    have hγ_meas : ∀ j ∈ (Finset.univ : Finset (Fin n)), MeasurableSet (γ j '' Set.Icc (u_k k) (v_k k)) := by
      intro j _
      have hcont : ContinuousOn (γ j) (Set.Icc (u_k k) (v_k k)) := fun t ht =>
        (hγ_deriv j t ht).continuousAt.continuousWithinAt
      exact (isCompact_Icc.image_of_continuousOn hcont).isClosed.measurableSet
    have hnorm_γ' : ∀ j : Fin n, ∀ t ∈ Set.Icc (u_k k) (v_k k), ‖γ' j t‖ = integrand k j r t := by
      intro j t _
      dsimp only [γ', integrand]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one, mul_one]
      have hpow_eq : r⁻¹ * (‖Q.derivative.eval (g_c (t_of k) j ((r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I)))‖⁻¹ *
          r ^ n) =
          r ^ (n - 1) * ‖Q.derivative.eval (g_c (t_of k) j ((r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I)))‖⁻¹ := by
        have hpn : r ^ n = r ^ (n - 1) * r := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        rw [hpn]
        field_simp [hr_pos.ne']
      exact hpow_eq
    have hpiece : ∀ j : Fin n,
        (μH[1] : Measure ℂ) (γ j '' Set.Icc (u_k k) (v_k k)) =
          ENNReal.ofReal (∫ t in u_k k..v_k k, integrand k j r t) := by
      intro j
      rw [hausdorffMeasure_one_image_Icc_eq_integral (huv_k k).le (hγ_inj j) (hγ_deriv j) (hγ'_cont j)]
      congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (huv_k k).le] at ht
      exact hnorm_γ' j t ht
    rw [hP_set, show (⋃ j : Fin n, γ j '' Set.Icc (u_k k) (v_k k)) =
        ⋃ j ∈ (Finset.univ : Finset (Fin n)), γ j '' Set.Icc (u_k k) (v_k k) by simp]
    rw [measure_biUnion_finset hγ_disj hγ_meas]
    simp_rw [hpiece]
    exact (ENNReal.ofReal_sum_of_nonneg fun j _ =>
      intervalIntegral.integral_nonneg (huv_k k).le fun t _ => by
        dsimp only [integrand]; positivity).symm
  -- Also arcSet Q (Icc a b) = sum over k of arcSet Q (Icc (u_k k) (v_k k))
  have hQ_split : (μH[1] : Measure ℂ) (arcSet Q (Set.Icc a b)) =
      ∑ k : Fin M, (μH[1] : Measure ℂ) (arcSet Q (Set.Icc (u_k k) (v_k k))) := by
    have hset : arcSet Q (Set.Icc a b) =
        ⋃ k ∈ (Finset.univ : Finset (Fin M)), arcSet Q (Set.Icc (u_k k) (v_k k)) := by
      ext z
      rw [Set.mem_iUnion₂]
      constructor
      · rintro ⟨t, ht, hzt⟩
        rw [Icc_eq_iUnion_gridPt hab.le hM_pos, Set.mem_iUnion] at ht
        obtain ⟨k, hk⟩ := ht
        exact ⟨k, Finset.mem_univ k, t, hk, hzt⟩
      · rintro ⟨k, _, t, hk, hzt⟩
        refine ⟨t, ?_, hzt⟩
        rw [Icc_eq_iUnion_gridPt hab.le hM_pos, Set.mem_iUnion]
        exact ⟨k, hk⟩
    have hmeas : ∀ k ∈ (Finset.univ : Finset (Fin M)),
        NullMeasurableSet (arcSet Q (Set.Icc (u_k k) (v_k k))) (μH[1]) := fun k _ =>
      (arcSet_isClosed Q isCompact_Icc).measurableSet.nullMeasurableSet
    have hdisj : Set.Pairwise (Finset.univ : Finset (Fin M))
        (Function.onFun (AEDisjoint (μH[1])) (fun k => arcSet Q (Set.Icc (u_k k) (v_k k)))) := by
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun, AEDisjoint]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · by_cases hadj : (k₁ : ℕ) + 1 = (k₂ : ℕ)
        · have hfin : (arcSet Q (Set.Icc (u_k k₁) (v_k k₁)) ∩
              arcSet Q (Set.Icc (u_k k₂) (v_k k₂))).Finite := by
            have hvk : v_k k₁ = u_k k₂ := by dsimp only [v_k, u_k]; rw [hadj]
            rw [hvk]
            exact arcSet_Icc_inter_finite hQ (by omega)
              (hvk ▸ (huv_k k₁).le) (huv_k k₂).le
              (hsub (hsub_k k₁ ⟨le_rfl, (huv_k k₁).le⟩)).1
              (hsub (hsub_k k₂ ⟨(huv_k k₂).le, le_rfl⟩)).2
          exact hausdorffMeasure_one_finite_eq_zero hfin
        · have hempty : arcSet Q (Set.Icc (u_k k₁) (v_k k₁)) ∩
              arcSet Q (Set.Icc (u_k k₂) (v_k k₂)) = ∅ := by
            ext z
            simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
            rintro ⟨t₁, ht₁, hz₁⟩ ⟨t₂, ht₂, hz₂⟩
            have heq := exp_mul_I_injOn_Ioo (hsub (hsub_k k₁ ht₁)) (hsub (hsub_k k₂ ht₂)) (hz₁.symm.trans hz₂)
            have hle : v_k k₁ < u_k k₂ := by
              dsimp only [v_k, u_k]
              have h1 : gridPt a b M (k₁ + 1) < gridPt a b M k₂ := by
                have hd : (gridPt a b M k₂) - gridPt a b M (k₁ + 1) ≥ (b - a) / (M : ℝ) := by
                  have hlt2 : (k₁ : ℕ) + 1 + 1 ≤ (k₂ : ℕ) := by omega
                  have hmono := gridPt_mono hab.le hM_pos hlt2
                  linarith [gridPt_succ_sub a b hM_pos (k₁ + 1)]
                have hp : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hab) hM_real
                linarith
              exact h1
            linarith [ht₁.2, ht₂.1]
          rw [hempty, measure_empty]
      · by_cases hadj : (k₂ : ℕ) + 1 = (k₁ : ℕ)
        · have hfin : (arcSet Q (Set.Icc (u_k k₂) (v_k k₂)) ∩
              arcSet Q (Set.Icc (u_k k₁) (v_k k₁))).Finite := by
            have hvk : v_k k₂ = u_k k₁ := by dsimp only [v_k, u_k]; rw [hadj]
            rw [hvk]
            exact arcSet_Icc_inter_finite hQ (by omega)
              (hvk ▸ (huv_k k₂).le) (huv_k k₁).le
              (hsub (hsub_k k₂ ⟨le_rfl, (huv_k k₂).le⟩)).1
              (hsub (hsub_k k₁ ⟨(huv_k k₁).le, le_rfl⟩)).2
          rw [Set.inter_comm]
          exact hausdorffMeasure_one_finite_eq_zero hfin
        · have hempty : arcSet Q (Set.Icc (u_k k₁) (v_k k₁)) ∩
              arcSet Q (Set.Icc (u_k k₂) (v_k k₂)) = ∅ := by
            ext z
            simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
            rintro ⟨t₁, ht₁, hz₁⟩ ⟨t₂, ht₂, hz₂⟩
            have heq := exp_mul_I_injOn_Ioo (hsub (hsub_k k₁ ht₁)) (hsub (hsub_k k₂ ht₂)) (hz₁.symm.trans hz₂)
            have hle : v_k k₂ < u_k k₁ := by
              dsimp only [v_k, u_k]
              have hd : (gridPt a b M k₁) - gridPt a b M (k₂ + 1) ≥ (b - a) / (M : ℝ) := by
                have hlt2 : (k₂ : ℕ) + 1 + 1 ≤ (k₁ : ℕ) := by omega
                have hmono := gridPt_mono hab.le hM_pos hlt2
                linarith [gridPt_succ_sub a b hM_pos (k₂ + 1)]
              have hp : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hab) hM_real
              linarith
            linarith [ht₁.1, ht₂.2]
          rw [hempty, measure_empty]
    rw [hset]
    exact measure_biUnion_finset₀ hdisj hmeas
  -- Uniform continuity of integrand k j on (Icc 1 r₀) ×ˢ (Icc (u_k k) (v_k k))
  have hint_conv : ∀ k : Fin M, ∀ j : Fin n, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r₀ - 1 ∧
      ∀ r ∈ Set.Ioo 1 (1 + ρ),
        ∫ t in u_k k..v_k k, integrand k j r t ≤
          (∫ t in u_k k..v_k k, integrand k j 1 t) + ε / ((M : ℝ) * (n : ℝ)) := by
    intro k j
    let K : Set (ℝ × ℝ) := Set.Icc 1 r₀ ×ˢ Set.Icc (u_k k) (v_k k)
    have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hK_cont : ContinuousOn (fun p : ℝ × ℝ => integrand k j p.1 p.2) K := by
      intro p hp
      have hw_mem := hball_in k p.1 hp.1 p.2 hp.2
      have hg_c : ContinuousAt (g_c (t_of k) j) ((p.1 : ℂ) ^ n * Complex.exp ((p.2 : ℂ) * Complex.I)) :=
        (hmap_c (t_of k) j _ hw_mem).2.2.2.hasDerivAt.continuousAt
      have harg_c : ContinuousAt (fun q : ℝ × ℝ => (q.1 : ℂ) ^ n * Complex.exp ((q.2 : ℂ) * Complex.I)) p := by
        fun_prop
      have hd_ne : Q.derivative.eval (g_c (t_of k) j ((p.1 : ℂ) ^ n * Complex.exp ((p.2 : ℂ) * Complex.I))) ≠ 0 :=
        (hmap_c (t_of k) j _ hw_mem).2.2.1
      have hnorm_ne : ‖Q.derivative.eval (g_c (t_of k) j ((p.1 : ℂ) ^ n * Complex.exp ((p.2 : ℂ) * Complex.I)))‖ ≠ 0 :=
        norm_ne_zero_iff.mpr hd_ne
      have hcomp_g : ContinuousAt (fun q : ℝ × ℝ => g_c (t_of k) j ((q.1 : ℂ) ^ n * Complex.exp ((q.2 : ℂ) * Complex.I))) p :=
        ContinuousAt.comp hg_c harg_c
      have hinv_c : ContinuousAt (fun q : ℝ × ℝ =>
          ‖Q.derivative.eval (g_c (t_of k) j ((q.1 : ℂ) ^ n * Complex.exp ((q.2 : ℂ) * Complex.I)))‖⁻¹) p :=
        ((ContinuousAt.comp Q.derivative.continuous.continuousAt hcomp_g).norm).inv₀ hnorm_ne
      have hpow_c : ContinuousAt (fun q : ℝ × ℝ => q.1 ^ (n - 1)) p := by fun_prop
      exact (hpow_c.mul hinv_c).continuousWithinAt
    have huc := hK_cpt.uniformContinuousOn_of_continuous hK_cont
    let η : ℝ := ε / ((M : ℝ) * (n : ℝ) * (v_k k - u_k k))
    have hη_pos : 0 < η := by have := huv_k k; positivity
    obtain ⟨δu, hδu_pos, hδu⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
    refine ⟨min δu (r₀ - 1), lt_min hδu_pos (sub_pos.mpr hr₀_gt), min_le_right _ _, fun r hr => ?_⟩
    have hr_Icc : r ∈ Set.Icc 1 r₀ := ⟨hr.1.le, by linarith [hr.2, min_le_right δu (r₀ - 1)]⟩
    have hr1_Icc : (1 : ℝ) ∈ Set.Icc 1 r₀ := ⟨le_rfl, hr₀_gt.le⟩
    have hpt_bd : ∀ t ∈ Set.Icc (u_k k) (v_k k), integrand k j r t ≤ integrand k j 1 t + η := fun t ht => by
      have hdist : dist (r, t) (1, t) < δu := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, max_eq_left (abs_nonneg _),
          abs_of_pos (sub_pos.mpr hr.1)]
        linarith [hr.2, min_le_left δu (r₀ - 1)]
      have h1 := hδu (r, t) ⟨hr_Icc, ht⟩ (1, t) ⟨hr1_Icc, ht⟩ hdist
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    have hc1 : ContinuousOn (integrand k j r) (Set.Icc (u_k k) (v_k k)) := fun t ht =>
      (hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ h => ⟨hr_Icc, h⟩) t ht
    have hc2 : ContinuousOn (fun t => integrand k j 1 t + η) (Set.Icc (u_k k) (v_k k)) :=
      (hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ h => ⟨hr1_Icc, h⟩).add
        continuousOn_const
    calc ∫ t in u_k k..v_k k, integrand k j r t
        ≤ ∫ t in u_k k..v_k k, (integrand k j 1 t + η) :=
          intervalIntegral.integral_mono_on (huv_k k).le
            (hc1.intervalIntegrable_of_Icc (huv_k k).le)
            (hc2.intervalIntegrable_of_Icc (huv_k k).le) hpt_bd
      _ = (∫ t in u_k k..v_k k, integrand k j 1 t) + η * (v_k k - u_k k) := by
          have hc1_1 : ContinuousOn (integrand k j 1) (Set.Icc (u_k k) (v_k k)) := fun t ht =>
            (hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ h => ⟨hr1_Icc, h⟩) t ht
          rw [intervalIntegral.integral_add (hc1_1.intervalIntegrable_of_Icc (huv_k k).le) intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ = (∫ t in u_k k..v_k k, integrand k j 1 t) + ε / ((M : ℝ) * (n : ℝ)) := by
          congr 1
          dsimp only [η]
          have hvu : v_k k - u_k k ≠ 0 := (sub_pos.mpr (huv_k k)).ne'
          field_simp [hM_real.ne', hn0, hvu]
  choose ρ_kj hρ_kj_pos hρ_kj_le hρ_kj using hint_conv
  let ρ_min : ℝ := (Finset.univ : Finset (Fin M × Fin n)).inf'
    ⟨(⟨0, hM_pos⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩ (fun p => ρ_kj p.1 p.2)
  have hρ_min_pos : 0 < ρ_min := (Finset.lt_inf'_iff _).mpr fun p _ => hρ_kj_pos p.1 p.2
  refine ⟨1 + ρ_min, by linarith, fun r hr => ?_⟩
  have hr_Icc : r ∈ Set.Icc (1 : ℝ) r₀ := by
    have hle : ρ_min ≤ r₀ - 1 :=
      (Finset.inf'_le (fun p : Fin M × Fin n => ρ_kj p.1 p.2)
        (Finset.mem_univ (⟨0, hM_pos⟩, ⟨0, by omega⟩))).trans (hρ_kj_le _ _)
    exact ⟨hr.1.le, by linarith [hr.2]⟩
  have hQ_r_split : (μH[1] : Measure ℂ) (arcSet (rescaledPoly Q n r) (Set.Icc a b)) ≤
      ∑ k : Fin M, (μH[1] : Measure ℂ) (arcSet (rescaledPoly Q n r) (Set.Icc (u_k k) (v_k k))) := by
    have hset : arcSet (rescaledPoly Q n r) (Set.Icc a b) =
        ⋃ k : Fin M, arcSet (rescaledPoly Q n r) (Set.Icc (u_k k) (v_k k)) := by
      ext z
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨t, ht, hzt⟩
        rw [Icc_eq_iUnion_gridPt hab.le hM_pos, Set.mem_iUnion] at ht
        obtain ⟨k, hk⟩ := ht
        exact ⟨k, t, hk, hzt⟩
      · rintro ⟨k, t, hk, hzt⟩
        refine ⟨t, ?_, hzt⟩
        rw [Icc_eq_iUnion_gridPt hab.le hM_pos, Set.mem_iUnion]
        exact ⟨k, hk⟩
    rw [hset]
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
  have hterm_le : ∀ k : Fin M,
      (μH[1] : Measure ℂ) (arcSet (rescaledPoly Q n r) (Set.Icc (u_k k) (v_k k))) ≤
        (μH[1] : Measure ℂ) (arcSet Q (Set.Icc (u_k k) (v_k k))) + ENNReal.ofReal (ε / (M : ℝ)) := by
    intro k
    have h1 := harc_formula k r hr_Icc
    rw [if_neg hr.1.ne'] at h1
    have h2 := harc_formula k 1 ⟨le_rfl, hr₀_gt.le⟩
    rw [if_pos rfl] at h2
    rw [h1, h2]
    have hsum_le : ∑ j : Fin n, ∫ t in u_k k..v_k k, integrand k j r t ≤
        (∑ j : Fin n, ∫ t in u_k k..v_k k, integrand k j 1 t) + ε / (M : ℝ) := by
      calc ∑ j : Fin n, ∫ t in u_k k..v_k k, integrand k j r t
          ≤ ∑ j : Fin n, ((∫ t in u_k k..v_k k, integrand k j 1 t) + ε / ((M : ℝ) * (n : ℝ))) := by
            refine Finset.sum_le_sum fun j _ => hρ_kj k j r ⟨hr.1, ?_⟩
            have hle : ρ_min ≤ ρ_kj k j := Finset.inf'_le (fun p : Fin M × Fin n => ρ_kj p.1 p.2)
              (Finset.mem_univ (k, j))
            linarith [hr.2]
        _ = (∑ j : Fin n, ∫ t in u_k k..v_k k, integrand k j 1 t) +
              (n : ℝ) * (ε / ((M : ℝ) * (n : ℝ))) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
        _ = (∑ j : Fin n, ∫ t in u_k k..v_k k, integrand k j 1 t) + ε / (M : ℝ) := by
            congr 1; field_simp [hM_real.ne', hn0]
    have hnn : 0 ≤ ∑ j : Fin n, ∫ t in u_k k..v_k k, integrand k j 1 t :=
      Finset.sum_nonneg fun j _ => intervalIntegral.integral_nonneg (huv_k k).le fun _ _ => by
        dsimp only [integrand]; positivity
    calc ENNReal.ofReal (∑ j : Fin n, ∫ t in u_k k..v_k k, integrand k j r t)
        ≤ ENNReal.ofReal ((∑ j : Fin n, ∫ t in u_k k..v_k k, integrand k j 1 t) + ε / (M : ℝ)) :=
          ENNReal.ofReal_le_ofReal hsum_le
      _ = ENNReal.ofReal (∑ j : Fin n, ∫ t in u_k k..v_k k, integrand k j 1 t) +
            ENNReal.ofReal (ε / (M : ℝ)) := ENNReal.ofReal_add hnn (by positivity)
  calc (μH[1] : Measure ℂ) (arcSet (rescaledPoly Q n r) (Set.Icc a b))
      ≤ ∑ k : Fin M, (μH[1] : Measure ℂ) (arcSet (rescaledPoly Q n r) (Set.Icc (u_k k) (v_k k))) :=
        hQ_r_split
    _ ≤ ∑ k : Fin M, ((μH[1] : Measure ℂ) (arcSet Q (Set.Icc (u_k k) (v_k k))) +
          ENNReal.ofReal (ε / (M : ℝ))) := Finset.sum_le_sum fun k _ => hterm_le k
    _ = (∑ k : Fin M, (μH[1] : Measure ℂ) (arcSet Q (Set.Icc (u_k k) (v_k k)))) +
          (M : ENNReal) * ENNReal.ofReal (ε / (M : ℝ)) := by
        simp [Finset.sum_add_distrib]
    _ = (μH[1] : Measure ℂ) (arcSet Q (Set.Icc a b)) + ENNReal.ofReal ε := by
        rw [← hQ_split, ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul hM_real.le]
        congr 2
        field_simp [hM_real.ne']

private lemma exterior_perimeter_liminf_le_lemniscateLength {n : ℕ} (hn : 3 ≤ n)
    {Q : ℂ[X]} (hQ : Q.Monic) (hdQ : Q.natDegree = n)
    (hcrit : ∀ z : ℂ, Q.derivative.eval z = 0 → ‖Q.eval z‖ ≤ 1)
    {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ {w | 1 < ‖w‖})
    (hb : BijOn φ {w | 1 < ‖w‖} {z | 1 < ‖Q.eval z‖})
    (he : ∀ w, 1 < ‖w‖ → Q.eval (φ w) = w ^ n)
    {f : ℝ → ℝ} (hf_cont : ContinuousAt f 1) (hf_nn : ∀ r : ℝ, 1 < r → 0 ≤ f r)
    (hperim : ∀ r : ℝ, 1 < r →
      ENNReal.ofReal (2 * Real.pi * (1 + f r)) ≤
        (μH[1] : Measure ℂ) {z : ℂ | ‖Q.eval z‖ = r ^ n}) :
    ENNReal.ofReal (2 * Real.pi * (1 + f 1)) ≤ Erdos114.lemniscateLength Q := by
  by_cases htop : Erdos114.lemniscateLength Q = ⊤
  · rw [htop]; exact le_top
  rw [← ENNReal.ofReal_toReal htop]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨S, hS_in, hS_bad⟩ := badAngles_finset hQ (by omega)
  obtain ⟨m, hm_pos, c, hc0, hcm, hc_lt, hc_not, hcover⟩ :=
    partition_Ioo_diff_finset Real.two_pi_pos S
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hmin_gap : ∀ s : Fin m, 0 < c (s + 1) - c s := fun s =>
    sub_pos.mpr (hc_lt s (s + 1) (Nat.lt_succ_self _) s.isLt)
  let gap_min : ℝ := (Finset.univ : Finset (Fin m)).inf'
    ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ (fun s => (c (s + 1) - c s) / 4)
  have hgap_pos : 0 < gap_min := (Finset.lt_inf'_iff _).mpr fun s _ => by
    have := hmin_gap s; positivity
  let α_small : ℝ := (ε / (8 * (m : ℝ) * (8 * (n : ℝ) ^ 2))) ^ n
  have hα_pos : 0 < α_small := pow_pos (by positivity) n
  let η : ℝ := min (gap_min / 2) (min (α_small / 2) (1 / 4))
  have hη_pos : 0 < η := lt_min (half_pos hgap_pos) (lt_min (half_pos hα_pos) (by norm_num))
  have hη_gap : ∀ s : Fin m, 4 * η < c (s + 1) - c s := fun s => by
    have h1 : η ≤ gap_min / 2 := min_le_left _ _
    have h2 : gap_min ≤ (c (s + 1) - c s) / 4 := Finset.inf'_le _ (Finset.mem_univ s)
    linarith
  have hsmall_bd : 8 * (n : ℝ) ^ 2 * (2 * η) ^ (1 / (n : ℝ)) ≤ ε / (8 * (m : ℝ)) := by
    have h2η_le : 2 * η ≤ α_small := by
      have h1 : η ≤ α_small / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hrpow_le : (2 * η) ^ (1 / (n : ℝ)) ≤ α_small ^ (1 / (n : ℝ)) :=
      Real.rpow_le_rpow (by positivity) h2η_le (by positivity)
    have hα_rpow : α_small ^ (1 / (n : ℝ)) = ε / (8 * (m : ℝ) * (8 * (n : ℝ) ^ 2)) := by
      dsimp only [α_small]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_one_div_cancel hn0, Real.rpow_one]
    calc 8 * (n : ℝ) ^ 2 * (2 * η) ^ (1 / (n : ℝ))
        ≤ 8 * (n : ℝ) ^ 2 * (ε / (8 * (m : ℝ) * (8 * (n : ℝ) ^ 2))) := by
          gcongr; exact hrpow_le.trans_eq hα_rpow
      _ = ε / (8 * (m : ℝ)) := by
          have hn2 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
          field_simp [hm_real.ne', hn2]
  let J : Fin m → Set ℝ := fun s => Set.Icc (c s + η) (c (s + 1) - η)
  have hJ_lt : ∀ s : Fin m, c s + η < c (s + 1) - η := fun s => by linarith [hη_gap s]
  have hc_ge0 : ∀ i : ℕ, i ≤ m → 0 ≤ c i := fun i hi => by
    by_cases hi0 : i = 0
    · rw [hi0, hc0]
    · exact (hc0 ▸ (hc_lt 0 i (Nat.pos_of_ne_zero hi0) hi).le)
  have hc_le2pi : ∀ i : ℕ, i ≤ m → c i ≤ 2 * Real.pi := fun i hi => by
    by_cases him : i = m
    · rw [him, hcm]
    · exact (hcm ▸ (hc_lt i m (lt_of_le_of_ne hi him) le_rfl).le)
  have hJ_sub_Ioo : ∀ s : Fin m, J s ⊆ Set.Ioo 0 (2 * Real.pi) := fun s t ht =>
    ⟨by linarith [ht.1, hc_ge0 s s.isLt.le], by linarith [ht.2, hc_le2pi (s + 1) s.isLt]⟩
  have hJ_reg : ∀ s : Fin m, ∀ t ∈ J s, ∀ z : ℂ,
      Q.eval z = Complex.exp ((t : ℂ) * Complex.I) → Q.derivative.eval z ≠ 0 := fun s t ht z hze hzd => by
    have ht_in : t ∈ Set.Ioo (c s) (c (s + 1)) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hc_not s t ht_in (hS_bad t (hJ_sub_Ioo s ht) ⟨z, hze, hzd⟩)
  have hgood_ex : ∀ s : Fin m, ∃ r₁ : ℝ, 1 < r₁ ∧ ∀ r ∈ Set.Ioo 1 r₁,
      (μH[1] : Measure ℂ) (arcSet (rescaledPoly Q n r) (J s)) ≤
        (μH[1] : Measure ℂ) (arcSet Q (J s)) + ENNReal.ofReal (ε / (4 * (m : ℝ))) := fun s =>
    arcSet_good_Icc_Q_r_bound hn hQ hdQ (hJ_lt s) (hJ_sub_Ioo s) (hJ_reg s) (by positivity)
  choose r_s hr_s_gt hr_s using hgood_ex
  let r_good : ℝ := (Finset.univ : Finset (Fin m)).inf' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ r_s
  have hr_good_gt : 1 < r_good := (Finset.lt_inf'_iff _).mpr fun s _ => hr_s_gt s
  have hr_conv_C : ContinuousAt (fun r : ℝ => 2 * Real.pi * (1 + f r)) 1 :=
    continuousAt_const.mul (continuousAt_const.add hf_cont)
  obtain ⟨ρC, hρC_pos, hρC⟩ := Metric.continuousAt_iff.mp hr_conv_C (ε / 4) (by positivity)
  let L_Q : ℝ := (Erdos114.lemniscateLength Q).toReal
  have hL_Q_nn : 0 ≤ L_Q := ENNReal.toReal_nonneg
  let ρ_scale : ℝ := (ε / 4) / (L_Q + ε / 2 + 1)
  have hρ_scale_pos : 0 < ρ_scale := by positivity
  let r : ℝ := 1 + min ((r_good - 1) / 2) (min (ρC / 2) (ρ_scale / 2))
  have hr_gt1 : 1 < r := by
    have h1 : 0 < min ((r_good - 1) / 2) (min (ρC / 2) (ρ_scale / 2)) :=
      lt_min (half_pos (sub_pos.mpr hr_good_gt)) (lt_min (half_pos hρC_pos) (half_pos hρ_scale_pos))
    linarith
  classical
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have hr_lt_good : r < r_good := by
    have h1 : min ((r_good - 1) / 2) (min (ρC / 2) (ρ_scale / 2)) ≤ (r_good - 1) / 2 := min_le_left _ _
    linarith
  have hr_ρC : dist r 1 < ρC := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr_gt1)]
    have h1 : min ((r_good - 1) / 2) (min (ρC / 2) (ρ_scale / 2)) ≤ ρC / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hr_ρscale : r - 1 < ρ_scale := by
    have h1 : min ((r_good - 1) / 2) (min (ρC / 2) (ρ_scale / 2)) ≤ ρ_scale / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hC_step : 2 * Real.pi * (1 + f 1) ≤ 2 * Real.pi * (1 + f r) + ε / 4 := by
    have h1 := hρC hr_ρC
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  let Qr := rescaledPoly Q n r
  have hQr_props := rescaledPoly_props (by omega : 1 ≤ n) hQ hdQ hcrit hr_gt1
  have hQr_monic : Qr.Monic := hQr_props.1
  have hQr_deg : Qr.natDegree = n := hQr_props.2.1
  have hQr_eval : ∀ w, Qr.eval w = (r : ℂ)⁻¹ ^ n * Q.eval ((r : ℂ) * w) := hQr_props.2.2.1
  have hset_scale : {z : ℂ | ‖Q.eval z‖ = r ^ n} = (r : ℂ) • Erdos114.lemniscate Qr := by
    have hrc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_smul_set_iff_inv_smul_mem₀ hrc_ne, smul_eq_mul]
    change ‖Q.eval z‖ = r ^ n ↔ ‖Qr.eval ((r : ℂ)⁻¹ * z)‖ = 1
    rw [hQr_eval, mul_inv_cancel_left₀ hrc_ne, norm_mul, norm_pow, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hr_pos.le, inv_pow,
      inv_mul_eq_one₀ (pow_ne_zero n hr_pos.ne'), eq_comm]
  have hmeas_scale : (μH[1] : Measure ℂ) {z : ℂ | ‖Q.eval z‖ = r ^ n} =
      ENNReal.ofReal r * Erdos114.lemniscateLength Qr := by
    have hrc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    rw [hset_scale, MeasureTheory.Measure.hausdorffMeasure_smul₀ zero_le_one hrc_ne]
    rw [NNReal.rpow_one, ENNReal.smul_def, smul_eq_mul]
    congr 1
    have hnn : ‖(r : ℂ)‖₊ = ⟨r, hr_pos.le⟩ := Subtype.ext (by simp [Real.norm_of_nonneg hr_pos.le])
    rw [hnn, ENNReal.ofReal_eq_coe_nnreal hr_pos.le]
    exact congrArg ENNReal.ofNNReal (Subtype.ext rfl)
  -- Cover lemniscate Qr
  let I_L : Fin m → Set ℝ := fun s => Set.Ioo (c s) (c s + 2 * η)
  let I_R : Fin m → Set ℝ := fun s => Set.Ioo (c (s + 1) - 2 * η) (c (s + 1))
  have hQr_cover : Erdos114.lemniscate Qr ⊆
      {z : ℂ | Qr.eval z = 1} ∪
      (⋃ t ∈ S, {z : ℂ | Qr.eval z = Complex.exp ((t : ℂ) * Complex.I)}) ∪
      (⋃ s : Fin m, arcSet Qr (J s)) ∪
      (⋃ s : Fin m, arcSet Qr (I_L s)) ∪
      (⋃ s : Fin m, arcSet Qr (I_R s)) := by
    intro z hz
    rcases lemniscate_subset_zero_union_arcSet_Ioo Qr hz with h0 | ⟨t, ht_Ioo, hzt⟩
    · left; left; left; left; exact h0
    · by_cases htS : t ∈ S
      · left; left; left; right; exact Set.mem_biUnion htS hzt
      · obtain ⟨s, hs⟩ := Set.mem_iUnion.mp (hcover ⟨ht_Ioo, htS⟩)
        by_cases hL : t < c s + η
        · left; right; exact Set.mem_iUnion.mpr ⟨s, t, ⟨hs.1, by linarith⟩, hzt⟩
        · by_cases hR : c (s + 1) - η < t
          · right; exact Set.mem_iUnion.mpr ⟨s, t, ⟨by linarith, hs.2⟩, hzt⟩
          · left; left; right; exact Set.mem_iUnion.mpr ⟨s, t, ⟨by linarith, by linarith⟩, hzt⟩
  have hzero0 : (μH[1] : Measure ℂ) {z : ℂ | Qr.eval z = 1} = 0 :=
    hausdorffMeasure_one_finite_eq_zero (finite_preimage_eval hQr_monic (by omega) 1)
  have hzeroS : (μH[1] : Measure ℂ) (⋃ t ∈ S, {z : ℂ | Qr.eval z = Complex.exp ((t : ℂ) * Complex.I)}) = 0 :=
    measure_biUnion_null_iff S.countable_toSet |>.mpr fun t _ =>
      hausdorffMeasure_one_finite_eq_zero (finite_preimage_eval hQr_monic (by omega) _)
  have hsmall_L : ∀ s : Fin m, (μH[1] : Measure ℂ) (arcSet Qr (I_L s)) ≤
      ENNReal.ofReal (ε / (8 * (m : ℝ))) := fun s =>
    (arcSet_Q_r_measure_Ioo_le hn hQ hdQ hφ hb he hr_gt1 (by linarith : c s < c s + 2 * η)
      (fun t ht => ⟨(hc_ge0 s s.isLt.le).trans_lt ht.1,
        ht.2.trans_le (by linarith [hη_gap s, hc_le2pi (s + 1) s.isLt])⟩)
      (by positivity) (by linarith)).trans (ENNReal.ofReal_le_ofReal hsmall_bd)
  have hsmall_R : ∀ s : Fin m, (μH[1] : Measure ℂ) (arcSet Qr (I_R s)) ≤
      ENNReal.ofReal (ε / (8 * (m : ℝ))) := fun s =>
    (arcSet_Q_r_measure_Ioo_le hn hQ hdQ hφ hb he hr_gt1
      (by linarith : c (s + 1) - 2 * η < c (s + 1))
      (fun t ht => ⟨(hc_ge0 s s.isLt.le).trans_lt (by linarith [hη_gap s, ht.1]),
        ht.2.trans_le (hc_le2pi (s + 1) s.isLt)⟩)
      (by positivity) (by linarith)).trans (ENNReal.ofReal_le_ofReal hsmall_bd)
  have hgood_sum_Q : ∑ s : Fin m, (μH[1] : Measure ℂ) (arcSet Q (J s)) ≤
      Erdos114.lemniscateLength Q := by
    have hdisj : PairwiseDisjoint (Finset.univ : Finset (Fin m)) (fun s => arcSet Q (J s)) := by
      intro s₁ _ s₂ _ hne
      refine Set.disjoint_iff.mpr fun z ⟨⟨t₁, ht₁, hz₁⟩, ⟨t₂, ht₂, hz₂⟩⟩ => ?_
      have heq := exp_mul_I_injOn_Ioo (hJ_sub_Ioo s₁ ht₁) (hJ_sub_Ioo s₂ ht₂) (hz₁.symm.trans hz₂)
      subst heq
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hle : c (s₁ + 1) ≤ c s₂ := by
          by_cases heq' : (s₁ : ℕ) + 1 = (s₂ : ℕ)
          · rw [heq']
          · exact (hc_lt (s₁ + 1) s₂ (by omega) s₂.isLt.le).le
        linarith [ht₁.2, ht₂.1]
      · have hle : c (s₂ + 1) ≤ c s₁ := by
          by_cases heq' : (s₂ : ℕ) + 1 = (s₁ : ℕ)
          · rw [heq']
          · exact (hc_lt (s₂ + 1) s₁ (by omega) s₁.isLt.le).le
        linarith [ht₂.2, ht₁.1]
    have hmeas : ∀ s ∈ (Finset.univ : Finset (Fin m)), MeasurableSet (arcSet Q (J s)) := fun s _ =>
      (arcSet_isClosed Q isCompact_Icc).measurableSet
    rw [← measure_biUnion_finset hdisj hmeas]
    refine measure_mono ?_
    rintro z hz
    obtain ⟨s, _, hzs⟩ := Set.mem_iUnion₂.mp hz
    exact arcSet_subset_lemniscate Q (J s) hzs
  have hgood_sum_Qr : (μH[1] : Measure ℂ) (⋃ s : Fin m, arcSet Qr (J s)) ≤
      Erdos114.lemniscateLength Q + ENNReal.ofReal (ε / 4) := by
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    have hle : ∑ s : Fin m, (μH[1] : Measure ℂ) (arcSet Qr (J s)) ≤
        ∑ s : Fin m, ((μH[1] : Measure ℂ) (arcSet Q (J s)) + ENNReal.ofReal (ε / (4 * (m : ℝ)))) := by
      refine Finset.sum_le_sum fun s _ => hr_s s r ⟨hr_gt1, ?_⟩
      exact hr_lt_good.trans_le (Finset.inf'_le _ (Finset.mem_univ s))
    refine hle.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul hm_real.le]
    have hmul_eq : (m : ℝ) * (ε / (4 * (m : ℝ))) = ε / 4 := by field_simp [hm_real.ne']
    rw [hmul_eq]
    gcongr
  have hL_Qr_le : Erdos114.lemniscateLength Qr ≤ Erdos114.lemniscateLength Q + ENNReal.ofReal (ε / 2) := by
    calc Erdos114.lemniscateLength Qr
        ≤ (μH[1] : Measure ℂ) {z : ℂ | Qr.eval z = 1} +
          (μH[1] : Measure ℂ) (⋃ t ∈ S, {z : ℂ | Qr.eval z = Complex.exp ((t : ℂ) * Complex.I)}) +
          (μH[1] : Measure ℂ) (⋃ s : Fin m, arcSet Qr (J s)) +
          (μH[1] : Measure ℂ) (⋃ s : Fin m, arcSet Qr (I_L s)) +
          (μH[1] : Measure ℂ) (⋃ s : Fin m, arcSet Qr (I_R s)) := by
            calc (μH[1] : Measure ℂ) (Erdos114.lemniscate Qr)
                ≤ (μH[1] : Measure ℂ) ({z : ℂ | Qr.eval z = 1} ∪
                    (⋃ t ∈ S, {z : ℂ | Qr.eval z = Complex.exp ((t : ℂ) * Complex.I)}) ∪
                    (⋃ s : Fin m, arcSet Qr (J s)) ∪
                    (⋃ s : Fin m, arcSet Qr (I_L s)) ∪
                    (⋃ s : Fin m, arcSet Qr (I_R s))) := measure_mono hQr_cover
              _ ≤ (μH[1] : Measure ℂ) ({z : ℂ | Qr.eval z = 1} ∪
                    (⋃ t ∈ S, {z : ℂ | Qr.eval z = Complex.exp ((t : ℂ) * Complex.I)}) ∪
                    (⋃ s : Fin m, arcSet Qr (J s)) ∪
                    (⋃ s : Fin m, arcSet Qr (I_L s))) +
                  (μH[1] : Measure ℂ) (⋃ s : Fin m, arcSet Qr (I_R s)) := measure_union_le _ _
              _ ≤ ((μH[1] : Measure ℂ) ({z : ℂ | Qr.eval z = 1} ∪
                    (⋃ t ∈ S, {z : ℂ | Qr.eval z = Complex.exp ((t : ℂ) * Complex.I)}) ∪
                    (⋃ s : Fin m, arcSet Qr (J s))) +
                  (μH[1] : Measure ℂ) (⋃ s : Fin m, arcSet Qr (I_L s))) +
                  (μH[1] : Measure ℂ) (⋃ s : Fin m, arcSet Qr (I_R s)) := by gcongr; exact measure_union_le _ _
              _ ≤ (((μH[1] : Measure ℂ) ({z : ℂ | Qr.eval z = 1} ∪
                    (⋃ t ∈ S, {z : ℂ | Qr.eval z = Complex.exp ((t : ℂ) * Complex.I)})) +
                  (μH[1] : Measure ℂ) (⋃ s : Fin m, arcSet Qr (J s))) +
                  (μH[1] : Measure ℂ) (⋃ s : Fin m, arcSet Qr (I_L s))) +
                  (μH[1] : Measure ℂ) (⋃ s : Fin m, arcSet Qr (I_R s)) := by gcongr; exact measure_union_le _ _
              _ ≤ _ := by gcongr; exact measure_union_le _ _
      _ = (μH[1] : Measure ℂ) (⋃ s : Fin m, arcSet Qr (J s)) +
          (μH[1] : Measure ℂ) (⋃ s : Fin m, arcSet Qr (I_L s)) +
          (μH[1] : Measure ℂ) (⋃ s : Fin m, arcSet Qr (I_R s)) := by
            rw [hzero0, hzeroS, zero_add, zero_add]
      _ ≤ (Erdos114.lemniscateLength Q + ENNReal.ofReal (ε / 4)) +
          ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8) := by
            refine add_le_add (add_le_add hgood_sum_Qr ?_) ?_
            · refine (measure_iUnion_le _).trans ?_
              rw [tsum_fintype]
              refine (Finset.sum_le_sum fun s _ => hsmall_L s).trans ?_
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul hm_real.le]
              have hme : (m : ℝ) * (ε / (8 * (m : ℝ))) = ε / 8 := by field_simp [hm_real.ne']
              rw [hme]
            · refine (measure_iUnion_le _).trans ?_
              rw [tsum_fintype]
              refine (Finset.sum_le_sum fun s _ => hsmall_R s).trans ?_
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul hm_real.le]
              have hme : (m : ℝ) * (ε / (8 * (m : ℝ))) = ε / 8 := by field_simp [hm_real.ne']
              rw [hme]
      _ = Erdos114.lemniscateLength Q + ENNReal.ofReal (ε / 2) := by
            rw [add_assoc, add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            ring_nf
  have hQr_ne_top : Erdos114.lemniscateLength Qr ≠ ⊤ := by
    have hlt : Erdos114.lemniscateLength Q + ENNReal.ofReal (ε / 2) < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr htop, ENNReal.ofReal_lt_top⟩
    exact ne_of_lt (hL_Qr_le.trans_lt hlt)
  have hQr_real_le : (Erdos114.lemniscateLength Qr).toReal ≤ L_Q + ε / 2 := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htop, ENNReal.ofReal_ne_top⟩) hL_Qr_le
    rwa [ENNReal.toReal_add htop ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at h1
  have hperim_real : 2 * Real.pi * (1 + f r) ≤ r * (Erdos114.lemniscateLength Qr).toReal := by
    have h1 := hperim r hr_gt1
    rw [hmeas_scale] at h1
    have hmul_ne_top : ENNReal.ofReal r * Erdos114.lemniscateLength Qr ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQr_ne_top
    have h2 := ENNReal.toReal_mono hmul_ne_top h1
    have hf_r_nn : 0 ≤ 2 * Real.pi * (1 + f r) := mul_nonneg Real.two_pi_pos.le (by linarith [hf_nn r hr_gt1])
    rwa [ENNReal.toReal_ofReal hf_r_nn, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hr_pos.le] at h2
  have hr_err : (r - 1) * (L_Q + ε / 2) ≤ ε / 4 := by
    have hle1 : L_Q + ε / 2 ≤ L_Q + ε / 2 + 1 := by linarith
    have h1 : (r - 1) * (L_Q + ε / 2) ≤ ρ_scale * (L_Q + ε / 2 + 1) := by
      exact mul_le_mul hr_ρscale.le hle1 (by linarith) (by positivity)
    have h2 : ρ_scale * (L_Q + ε / 2 + 1) = ε / 4 := by
      dsimp only [ρ_scale]
      have hpos : 0 < L_Q + ε / 2 + 1 := by positivity
      field_simp [hpos.ne']
    linarith
  calc 2 * Real.pi * (1 + f 1)
      ≤ 2 * Real.pi * (1 + f r) + ε / 4 := hC_step
    _ ≤ r * (Erdos114.lemniscateLength Qr).toReal + ε / 4 := by linarith
    _ ≤ r * (L_Q + ε / 2) + ε / 4 := by gcongr
    _ = (L_Q + ε / 2) + (r - 1) * (L_Q + ε / 2) + ε / 4 := by ring
    _ ≤ L_Q + ε := by linarith


/-! ## Section 5: Parseval tsum energy bound and exterior fibre-average identity -/

private lemma parseval_tsum_le_n_div_pi {n : ℕ} (hn : 3 ≤ n) {Q : ℂ[X]}
    (hQ : Q.Monic) (hdQ : Q.natDegree = n)
    (hcrit : ∀ z : ℂ, Q.derivative.IsRoot z → ‖Q.eval z‖ ≤ 1)
    (hU : Erdos114.lemniscateLength Q ≤ ENNReal.ofReal (2 * Real.pi + 2 * (n : ℝ)))
    {φ g : ℂ → ℂ} {c : ℕ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ {w | 1 < ‖w‖})
    (hb : BijOn φ {w | 1 < ‖w‖} {z | 1 < ‖Q.eval z‖})
    (he : ∀ w, 1 < ‖w‖ → Q.eval (φ w) = w ^ n)
    (hg_sq : ∀ w, 1 < ‖w‖ → g w ^ 2 = deriv φ w)
    (hc0 : c 0 = 1)
    (hsum : ∀ w, 1 < ‖w‖ → HasSum (fun k : ℕ => c k * w⁻¹ ^ k) (g w)) :
    Summable (fun j : ℕ => ‖c (j + 2)‖ ^ 2) ∧
      (∑' j : ℕ, ‖c (j + 2)‖ ^ 2) ≤ (n : ℝ) / Real.pi := by
  have hfin_le : ∀ N : ℕ, ∑ j ∈ Finset.range N, ‖c (j + 2)‖ ^ 2 ≤ (n : ℝ) / Real.pi := by
    intro N
    let f : ℝ → ℝ := fun r => ∑ j ∈ Finset.range N, ‖c (j + 2)‖ ^ 2 / r ^ (2 * (j + 2))
    have hf_cont : ContinuousAt f 1 := by
      dsimp only [f]
      exact tendsto_finset_sum _ fun j _ =>
        continuousAt_const.div (continuousAt_id.pow (2 * (j + 2))) (by simp)
    have hf_nn : ∀ r : ℝ, 1 < r → 0 ≤ f r := fun r _ =>
      Finset.sum_nonneg fun j _ => by positivity
    have hperim : ∀ r : ℝ, 1 < r →
        ENNReal.ofReal (2 * Real.pi * (1 + f r)) ≤
          (μH[1] : Measure ℂ) {z : ℂ | ‖Q.eval z‖ = r ^ n} := by
      intro r hr
      have hparseval := parseval_exterior_lower_range N (le_refl (1 : ℝ)) hr hg_sq hc0 hsum
      rw [exterior_level_perimeter (by omega : 0 < n) hφ hb he hr]
      have hcont_int : ContinuousOn (fun θ : ℝ => r * ‖deriv φ (circleMap 0 r θ)‖)
          (Set.Icc 0 (2 * Real.pi)) := by
        have hrp : 0 < r := zero_lt_one.trans hr
        refine continuousOn_const.mul (Continuous.continuousOn ?_)
        refine continuous_iff_continuousAt.mpr fun θ => ?_
        have hW_mem : 1 < ‖circleMap 0 r θ‖ := by
          simpa [circleMap_zero, abs_of_pos hrp] using hr
        exact (hφ _ hW_mem).deriv.continuousAt.norm.comp (hasDerivAt_circleMap 0 r θ).continuousAt
      have hlint : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (r * ‖deriv φ (circleMap 0 r θ)‖) =
          ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi), r * ‖deriv φ (circleMap 0 r θ)‖) := by
        rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
          MeasureTheory.ofReal_integral_eq_lintegral_ofReal
            (hcont_int.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
            (Filter.Eventually.of_forall fun _ => by positivity)]
      rw [hlint]
      exact ENNReal.ofReal_le_ofReal hparseval
    have hlow := exterior_perimeter_liminf_le_lemniscateLength hn hQ hdQ hcrit hφ hb he hf_cont hf_nn hperim
    have hle_enn : ENNReal.ofReal (2 * Real.pi * (1 + f 1)) ≤
        ENNReal.ofReal (2 * Real.pi + 2 * (n : ℝ)) := hlow.trans hU
    have hle_real := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * Real.pi + 2 * (n : ℝ))).mp hle_enn
    have hf1 : f 1 = ∑ j ∈ Finset.range N, ‖c (j + 2)‖ ^ 2 := by simp [f]
    rw [hf1] at hle_real
    have hmul_eq : 2 * Real.pi * ((n : ℝ) / Real.pi) = 2 * (n : ℝ) := by
      field_simp [Real.pi_ne_zero]
    have hmul_le : 2 * Real.pi * (∑ j ∈ Finset.range N, ‖c (j + 2)‖ ^ 2) ≤
        2 * Real.pi * ((n : ℝ) / Real.pi) := by
      rw [hmul_eq]; linarith
    exact le_of_mul_le_mul_left hmul_le Real.two_pi_pos
  exact ⟨summable_of_sum_range_le (fun _ => sq_nonneg _) hfin_le,
    Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) hfin_le⟩

private lemma fibre_average_identity {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQ : Q.Monic) (hdQ : Q.natDegree = n)
    {φ g : ℂ → ℂ} {c : ℕ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ {w | 1 < ‖w‖})
    (hb : BijOn φ {w | 1 < ‖w‖} {z | 1 < ‖Q.eval z‖})
    (he : ∀ w, 1 < ‖w‖ → Q.eval (φ w) = w ^ n)
    (hg_sq : ∀ w, 1 < ‖w‖ → g w ^ 2 = deriv φ w)
    (hc0 : c 0 = 1) (hc1 : c 1 = 0)
    (hsum : ∀ w, 1 < ‖w‖ → HasSum (fun k : ℕ => c k * w⁻¹ ^ k) (g w))
    {ρ : ℝ} (hρ : 1 < ρ) (θ : ℝ) :
    ((Q - C ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).roots.map
      (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum =
      (ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
        ∑ ν : Fin n,
          ‖(1 : ℂ) + ∑' j : ℕ,
            c (j + 2) *
              ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
              Complex.exp (-Complex.I *
                ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
                  (n : ℝ) : ℝ) : ℂ))‖ ^ 2 := by
  classical
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ne : n ≠ 0 := by omega
  have hn_ne_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
  let w : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  let u : Fin n → ℂ := fun ν =>
    ((ρ ^ (1 / (n : ℝ)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ))
  have hu_norm : ∀ ν : Fin n, ‖u ν‖ = ρ ^ (1 / (n : ℝ)) := fun ν => by
    dsimp [u]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hρ_pos.le _),
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hu_gt1 : ∀ ν : Fin n, 1 < ‖u ν‖ := fun ν => by
    rw [hu_norm ν]
    exact Real.one_lt_rpow hρ (by positivity)
  have hu_ne : ∀ ν : Fin n, u ν ≠ 0 := fun ν =>
    norm_ne_zero_iff.mp (zero_lt_one.trans (hu_gt1 ν)).ne'
  have hu_pow : ∀ ν : Fin n, (u ν) ^ n = w := fun ν => by
    dsimp [u, w]
    rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le,
      one_div_mul_cancel hn_pos.ne', Real.rpow_one, ← Complex.exp_nat_mul]
    congr 1
    have harg : (n : ℂ) * (Complex.I * (((θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ)) =
        Complex.I * (θ : ℂ) + ((ν : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hn_ne_c]
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hu_inj : Function.Injective u := fun ν₁ ν₂ h => by
    dsimp [u] at h
    have hcoeff_ne : ((ρ ^ (1 / (n : ℝ)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hρ_pos _).ne'
    have hexp := mul_left_cancel₀ hcoeff_ne h
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨m, hm⟩ := hexp
    have him := congr_arg Complex.im hm
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, mul_zero, add_zero, zero_add, sub_zero, Complex.add_im, Complex.intCast_im,
      Complex.mul_re, Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at him
    have hsub : (θ + 2 * Real.pi * ((ν₁ : ℕ) : ℝ)) / (n : ℝ) -
        (θ + 2 * Real.pi * ((ν₂ : ℕ) : ℝ)) / (n : ℝ) = (m : ℝ) * (2 * Real.pi) := by linarith
    have h2 : ((ν₁ : ℕ) : ℝ) - ((ν₂ : ℕ) : ℝ) = (m : ℝ) * (n : ℝ) := by
      have h3 : (2 * Real.pi) * (((ν₁ : ℕ) : ℝ) - ((ν₂ : ℕ) : ℝ)) =
          (2 * Real.pi) * ((m : ℝ) * (n : ℝ)) := by
        field_simp [hn_pos.ne'] at hsub
        linarith
      exact mul_left_cancel₀ Real.two_pi_pos.ne' h3
    have hm0 : m = 0 := by
      have hk1 : ((ν₁ : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast ν₁.isLt
      have hk2 : ((ν₂ : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast ν₂.isLt
      have hν1_nn : (0 : ℝ) ≤ (ν₁ : ℕ) := by positivity
      have hν2_nn : (0 : ℝ) ≤ (ν₂ : ℕ) := by positivity
      have hm_lt : (m : ℝ) < 1 := by
        nlinarith [hk1, hk2, hν1_nn, hν2_nn, h2]
      have hm_gt : (-1 : ℝ) < (m : ℝ) := by
        nlinarith [hk1, hk2, hν1_nn, hν2_nn, h2]
      have hm_ltZ : m < 1 := by exact_mod_cast hm_lt
      have hm_gtZ : -1 < m := by exact_mod_cast hm_gt
      omega
    rw [hm0, Int.cast_zero, zero_mul, sub_eq_zero] at h2
    exact Fin.ext (Nat.cast_injective h2)
  let z : Fin n → ℂ := fun ν => φ (u ν)
  have hz_inj : Function.Injective z := fun ν₁ ν₂ h =>
    hu_inj (hb.injOn (hu_gt1 ν₁) (hu_gt1 ν₂) h)
  have hz_eval : ∀ ν : Fin n, Q.eval (z ν) = w := fun ν =>
    (he (u ν) (hu_gt1 ν)).trans (hu_pow ν)
  let p : ℂ[X] := Q - C w
  have hp_deg : p.natDegree = n := by rw [Polynomial.natDegree_sub_C, hdQ]
  have hp_mon : p.Monic := by
    have hdeg_lt : (C w).degree < Q.degree := by
      rw [Polynomial.degree_eq_natDegree hQ.ne_zero, hdQ]
      exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast hn)
    exact hQ.sub_of_left hdeg_lt
  have hp_sp : p.Splits := IsAlgClosed.splits p
  have hp_card : p.roots.card = n := by rw [← hp_deg]; exact hp_sp.natDegree_eq_card_roots.symm
  let S_fin : Finset ℂ := Finset.univ.image z
  have hS_card : S_fin.card = n := by
    dsimp [S_fin]; rw [Finset.card_image_of_injective _ hz_inj, Finset.card_fin]
  have hS_sub : S_fin.val ≤ p.roots := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ S_fin
    · simp only [S_fin, Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨ν, rfl⟩ := hx
      have hroot : p.IsRoot (z ν) := by simp [IsRoot, p, hz_eval ν]
      have hmem : z ν ∈ p.roots := (mem_roots hp_mon.ne_zero).mpr hroot
      have hcnt1 : S_fin.val.count (z ν) = 1 := Multiset.count_eq_one_of_mem S_fin.nodup (by simp [S_fin])
      have hcnt2 : 1 ≤ p.roots.count (z ν) := Multiset.count_pos.mpr hmem
      omega
    · have hcnt0 : S_fin.val.count x = 0 := Multiset.count_eq_zero.mpr hx
      omega
  have hroots_eq : p.roots = S_fin.val :=
    (Multiset.eq_of_le_of_card_le hS_sub (by simp [hp_card, hS_card])).symm
  change (p.roots.map (fun x => (‖Q.derivative.eval x‖)⁻¹)).sum = _
  rw [hroots_eq]
  change (S_fin.val.map (fun x => (‖Q.derivative.eval x‖)⁻¹)).sum = _
  rw [← Finset.sum_eq_multiset_sum, Finset.sum_image (fun ν₁ _ ν₂ _ h => hz_inj h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hD_open : IsOpen {x : ℂ | 1 < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hcomp : HasDerivAt (fun x => Q.eval (φ x)) (Q.derivative.eval (z ν) * deriv φ (u ν)) (u ν) :=
    (Q.hasDerivAt (z ν)).comp (u ν) (hφ (u ν) (hu_gt1 ν)).differentiableAt.hasDerivAt
  have heq : (fun x => Q.eval (φ x)) =ᶠ[𝓝 (u ν)] (fun x => x ^ n) :=
    Filter.eventually_of_mem (hD_open.mem_nhds (hu_gt1 ν)) fun x hx => he x hx
  have hpow : HasDerivAt (fun x : ℂ => x ^ n) ((n : ℂ) * (u ν) ^ (n - 1)) (u ν) :=
    hasDerivAt_pow n (u ν)
  have hmul_deriv : Q.derivative.eval (z ν) * deriv φ (u ν) = (n : ℂ) * (u ν) ^ (n - 1) :=
    (hcomp.congr_of_eventuallyEq heq.symm).unique hpow
  have hnorm_deriv : ‖Q.derivative.eval (z ν)‖ * ‖deriv φ (u ν)‖ = (n : ℝ) * ‖u ν‖ ^ (n - 1) := by
    rw [← norm_mul, hmul_deriv, norm_mul, Complex.norm_natCast, norm_pow]
  have hrhs_pos : 0 < (n : ℝ) * ‖u ν‖ ^ (n - 1) :=
    mul_pos hn_pos (pow_pos (norm_pos_iff.mpr (hu_ne ν)) _)
  have hQd_ne : ‖Q.derivative.eval (z ν)‖ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hnorm_deriv
    linarith
  have hinv_eq : (‖Q.derivative.eval (z ν)‖)⁻¹ =
      ((‖u ν‖ ^ (n - 1))⁻¹ / (n : ℝ)) * ‖deriv φ (u ν)‖ := by
    have hpow_ne : ‖u ν‖ ^ (n - 1) ≠ 0 := pow_ne_zero _ (norm_pos_iff.mpr (hu_ne ν)).ne'
    field_simp [hn_pos.ne', hpow_ne, hQd_ne]
    linarith [hnorm_deriv]
  have hrpow_inv : (‖u ν‖ ^ (n - 1))⁻¹ = ρ ^ (1 / (n : ℝ) - 1) := by
    rw [hu_norm ν, ← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le, ← Real.rpow_neg hρ_pos.le]
    congr 1
    push_cast [hn]
    field_simp [hn_pos.ne']
    ring
  have hderiv_sq : ‖deriv φ (u ν)‖ = ‖g (u ν)‖ ^ 2 := by
    rw [← norm_pow, hg_sq (u ν) (hu_gt1 ν)]
  have hs := hsum (u ν) (hu_gt1 ν)
  have hs2 : HasSum (fun j : ℕ => c (j + 2) * (u ν)⁻¹ ^ (j + 2))
      (g (u ν) - ∑ i ∈ Finset.range 2, c i * (u ν)⁻¹ ^ i) :=
    (hasSum_nat_add_iff' 2).mpr hs
  have hsum2 : ∑ i ∈ Finset.range 2, c i * (u ν)⁻¹ ^ i = 1 := by
    simp [Finset.sum_range_succ, hc0, hc1]
  have hg_val : g (u ν) = (1 : ℂ) + ∑' j : ℕ, c (j + 2) * (u ν)⁻¹ ^ (j + 2) := by
    rw [hs2.tsum_eq, hsum2]
    ring
  have hterm_eq : ∀ j : ℕ, c (j + 2) * (u ν)⁻¹ ^ (j + 2) =
      c (j + 2) * ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
        Complex.exp (-Complex.I *
          ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ)) := fun j => by
    have hu_inv_pow : (u ν)⁻¹ ^ (j + 2) =
        ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
          Complex.exp (-Complex.I *
            ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ)) := by
      dsimp [u]
      rw [mul_inv, mul_pow]
      have hpart1 : (((ρ ^ (1 / (n : ℝ)) : ℝ) : ℂ)⁻¹) ^ (j + 2) =
          ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Real.rpow_natCast,
          ← Real.rpow_neg hρ_pos.le, ← Real.rpow_mul hρ_pos.le]
        congr 1
        congr 1
        push_cast
        ring
      have hpart2 : (Complex.exp (Complex.I * (((θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ)))⁻¹ ^ (j + 2) =
          Complex.exp (-Complex.I *
            ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ)) := by
        rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hpart1, hpart2]
    rw [hu_inv_pow, ← mul_assoc]
  rw [hinv_eq, hrpow_inv, hderiv_sq, hg_val]
  simp_rw [hterm_eq]

lemma prove_h1 :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro hUniv n hn τ F P hτ0 hτ1 hFm hFd hFc hFcv hP0 hflow S
  obtain ⟨hP1c, hP1cv⟩ := Erdos114MobiusH2.P1_critVals_le_one hn τ F P hFm hFd hFc hFcv hP0 hflow
  obtain ⟨hP1m, hP1d, _⟩ := hflow 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hcrit_eval : ∀ z : ℂ, (P 1).derivative.eval z = 0 → ‖(P 1).eval z‖ ≤ 1 := fun z hz =>
    hP1cv z hz
  obtain ⟨φ, G, hφ, hb, he, hG, hG0, hG', hinf⟩ :=
    normalized_exterior_map (by omega : 0 < n) hP1m hP1d hP1c hcrit_eval
  obtain ⟨g, _, _, _, hg_sq, _, c, hc0, hc1, hsum⟩ :=
    exists_exterior_deriv_sqrt (by omega : 1 ≤ n) hφ he hG hG0 hG' hinf (le_refl (1 : ℝ))
  have hU_P1 : Erdos114.lemniscateLength (P 1) ≤ ENNReal.ofReal (2 * Real.pi + 2 * (n : ℝ)) :=
    hUniv n hn (P 1) hP1m hP1d hP1c hP1cv
  obtain ⟨hSumm, hLe⟩ :=
    parseval_tsum_le_n_div_pi (by omega : 3 ≤ n) hP1m hP1d hcrit_eval hU_P1 hφ hb he hg_sq hc0 hsum
  refine ⟨c, hSumm, hLe, fun ρ hρ θ => ?_⟩
  exact fibre_average_identity (by omega : 1 ≤ n) hP1m hP1d hφ hb he hg_sq hc0 hc1 hsum hρ θ

end Erdos114ExtParseval

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 :=
  Erdos114ExtParseval.prove_h1
