import OMAReductions.R_OeisA115257_conjecture_R1_H1_R1

open Polynomial OeisA115257
open OMA.R_OeisA115257_conjecture_R1
open OMA.R_OeisA115257_conjecture_R1_H1_R1

namespace OMA.R_OeisA115257_conjecture_R1_H1_R1_H1_R1

private noncomputable def F (n : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (n + 1), C ((Nat.centralBinom (n - i) : ℤ) ^ 2) * X ^ i

-- Source: reductions/OeisA115257.conjecture.R1.H1.R1.lean
-- Adapt the reciprocal_map and polyP_factor_degree_gap arguments to retain the integral factor.
private theorem liftFactor (n : ℕ) {g : ℚ[X]} (hd : g.natDegree = 2)
    (hdivP : g ∣ polyP n) :
    ∃ A B : ℤ[X], A.Monic ∧ B.Monic ∧ F n = A * B ∧ A.natDegree = 2 := by
  obtain ⟨f, hgf⟩ := hdivP
  have hp0 : (polyP n).coeff 0 = 1 := by
    simpa [Nat.centralBinom] using coeff_family false n 0
  have hg0 : g.coeff 0 ≠ 0 := by
    intro hz
    rw [hgf, mul_coeff_zero, hz, zero_mul] at hp0
    norm_num at hp0
  have hFm : (F n).Monic :=
    A115257Lift.monic_revInt (fun k => (Nat.centralBinom k : ℤ) ^ 2) n (by decide)
  have hFmap : (F n).map (algebraMap ℤ ℚ) = (polyP n).reverse := by
    have h : (Nat.centralBinom n : ℤ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (by exact_mod_cast Nat.centralBinom_ne_zero n)
    change (F n).map (Int.castRingHom ℚ) = _
    simpa [F, polyP] using
      (A115257Lift.reverse_trunc_eq (fun k => (Nat.centralBinom k : ℤ) ^ 2) n h).symm
  have hdiv : g.reverse ∣ (F n).map (algebraMap ℤ ℚ) := by
    rw [hFmap, hgf, reverse_mul_of_domain]
    exact dvd_mul_right _ _
  have hgr0 : g.reverse ≠ 0 := fun h => hg0 (by rw [reverse_eq_zero.mp h, coeff_zero])
  have hc : g.reverse.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hgr0
  obtain ⟨A, hA⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hFm hdiv
  have hAmap : A.map (algebraMap ℤ ℚ) = g.reverse * C g.reverse.leadingCoeff⁻¹ := by
    calc
      _ = (A.map (algebraMap ℤ ℚ) * C g.reverse.leadingCoeff) * C g.reverse.leadingCoeff⁻¹ := by
        rw [mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, mul_one]
      _ = _ := by rw [hA]
  have hAm : A.Monic := ((IsFractionRing.injective ℤ ℚ).monic_map_iff).mpr
    (hAmap ▸ monic_mul_leadingCoeff_inv hgr0)
  have hdivMap : A.map (algebraMap ℤ ℚ) ∣ (F n).map (algebraMap ℤ ℚ) := by
    obtain ⟨Q, hQ⟩ := hdiv
    rw [hAmap]
    refine ⟨C g.reverse.leadingCoeff * Q, ?_⟩
    rw [← mul_assoc, mul_assoc g.reverse, ← C_mul, inv_mul_cancel₀ hc, C_1, mul_one, hQ]
  have hzero : (F n %ₘ A).map (algebraMap ℤ ℚ) = 0 := by
    rw [map_modByMonic _ hAm, modByMonic_eq_zero_iff_dvd (hAm.map _)]
    exact hdivMap
  have hdvd : A ∣ F n := (modByMonic_eq_zero_iff_dvd hAm).mp
    ((Polynomial.map_eq_zero_iff (IsFractionRing.injective ℤ ℚ)).mp hzero)
  obtain ⟨B, hAB⟩ := hdvd
  have hBm : B.Monic := hAm.of_mul_monic_left (hAB ▸ hFm)
  have hdeg : A.natDegree = g.natDegree := by
    rw [← hAm.natDegree_map (algebraMap ℤ ℚ), hAmap,
      natDegree_mul_C (inv_ne_zero hc), reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr hg0),
      Nat.sub_zero]
  exact ⟨A, B, hAm, hBm, hAB, hdeg.trans hd⟩

/-- Archimedean step. The consecutive central-binomial square ratios are below
16, suggesting the reciprocal root bound 16 and hence these Vieta bounds. -/
def H1 : Prop :=
  let F : ℕ → ℤ[X] := fun (n : ℕ) => ∑ i ∈ Finset.range (n + 1), C ((Nat.centralBinom (n - i) : ℤ) ^ 2) * X ^ i
  ∀ n : ℕ, 3 ≤ n → ∀ A : ℤ[X], A.Monic → A.natDegree = 2 → A ∣ F n →
    |A.coeff 1| < 32 ∧ |A.coeff 0| < 256

/-- Arithmetic step. Only a fixed finite box of quadratics remains.
The prime witnessing a nonzero remainder can depend on both n and A. -/
def H2 : Prop :=
  let F : ℕ → ℤ[X] := fun (n : ℕ) => ∑ i ∈ Finset.range (n + 1), C ((Nat.centralBinom (n - i) : ℤ) ^ 2) * X ^ i
  ∀ n : ℕ, 3 ≤ n → (∀ r : ℕ, 2 ^ r ≤ n → 4 < 2 ^ r → 2 ≤ n - 2 ^ r) →
    ∀ A : ℤ[X], A.Monic → A.natDegree = 2 →
      A.map (Int.castRingHom (ZMod 2)) = X ^ 2 →
      |A.coeff 1| < 32 → |A.coeff 0| < 256 →
      ∃ p : ℕ, p.Prime ∧
        ¬ A.map (Int.castRingHom (ZMod p)) ∣ (F n).map (Int.castRingHom (ZMod p))

theorem main : H1 → H2 → OMA.R_OeisA115257_conjecture_R1_H1_R1.H1 := by
  intro bounds witness n hn g _ hd hdiv
  have gap (r : ℕ) (hr : 2 ^ r ≤ n) (hbig : 4 < 2 ^ r) : 2 ≤ n - 2 ^ r := by
    by_contra! h
    exact polyP_factor_degree_gap r n hr (by omega : n - 2 ^ r < g.natDegree)
      (by omega) hdiv
  obtain ⟨A, B, hA, hB, hAB, hdeg⟩ := liftFactor n hd hdiv
  obtain ⟨W, hW⟩ := A115257Power.fP_form n
  have hF : F n = X ^ n + C 4 * W := by simpa [F] using hW
  have hred : (A * B).map (Int.castRingHom (ZMod 2)) = X ^ n := by
    have htwo : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
    have hfour : (4 : (ZMod 2)[X]) = 0 := by
      rw [show (4 : (ZMod 2)[X]) = 2 * 2 by norm_num, htwo, zero_mul]
    rw [← hAB, hF]
    simp [hfour]
  have hmod := (BinomialPowerTwo.red_eq_X_pow_of_mul hA hB hred).1
  rw [hdeg] at hmod
  obtain ⟨hb, hc⟩ := bounds n hn A hA hdeg ⟨B, hAB⟩
  obtain ⟨p, _, hp⟩ := witness n hn gap A hA hdeg hmod hb hc
  apply hp
  change A.map (Int.castRingHom (ZMod p)) ∣ (F n).map (Int.castRingHom (ZMod p))
  exact ⟨B.map (Int.castRingHom (ZMod p)), by rw [hAB, Polynomial.map_mul]⟩

end OMA.R_OeisA115257_conjecture_R1_H1_R1_H1_R1
