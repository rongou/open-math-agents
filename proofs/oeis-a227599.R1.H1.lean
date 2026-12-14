-- Credit: @MBimrose
import OMAReductions.R_oeis_a227599_R1

-- Proof of oeis-a227599.R1.H1 (the Fin 8 / dimension-7 integration analogue).
-- Adapted from proofs/oeis-a227598.R1.H1.lean in lefttosolve2/open-math-agents PR #210053
-- (head commit dc0fed9234d0ff3562a81ae928ab67f4847cff54), by the uniform shift
-- (Fin 6, Fin 7, 7, 8) -> (Fin 7, Fin 8, 8, 9) of that dimension-7 proof.
-- Uses the cube Fourier orthogonality lemmas from desk note #1009256
-- together with an exact MvPolynomial alternating-coefficient recurrence for sorted lattice paths
-- and Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde for the rectangular hook-length count.

open MeasureTheory Set Finset MvPolynomial
open scoped BigOperators

namespace OMA_A227599_H1

/-! ### Part 1: Cube Fourier Orthogonality (following desk note #1009256) -/

private lemma integral_char (k : ℤ) :
    (∫ x in Icc (-Real.pi) Real.pi, Complex.exp ((k : ℂ) * Complex.I * (x : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hk : k = 0
  · subst k
    simp
    ring
  · rw [if_neg hk, integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero)]
    have he := Complex.exp_int_mul_two_pi_mul_I k
    have hr : (k : ℂ) * Complex.I * (Real.pi : ℂ) =
        (k : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) + k * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    conv_lhs => lhs; lhs; rw [hr, Complex.exp_add, he, mul_one]
    simp

private lemma cube_char {d : ℕ} (k : Fin d → ℤ) :
    (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi},
      ∏ i, Complex.exp ((k i : ℂ) * Complex.I * (x i : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) ^ d else 0 := by
  classical
  have box : {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} =
      Set.univ.pi (fun _ => Icc (-Real.pi) Real.pi) := by
    ext x
    simp [abs_le, Pi.le_def, forall_and]
  rw [box, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun (i : Fin d) (x : ℝ) => Complex.exp ((k i : ℂ) * Complex.I * (x : ℂ)))]
  simp_rw [integral_char]
  by_cases hk : k = 0
  · subst k
    simp
  · rw [if_neg hk]
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by simpa [_root_.funext_iff] using hk
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private lemma finite_fourier_integral {d : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (k : ι → Fin d → ℤ) :
    (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi},
      ∑ j ∈ s, c j * ∏ i, Complex.exp ((k j i : ℂ) * Complex.I * (x i : ℂ))) =
      (∑ j ∈ s, if k j = 0 then c j else 0) * (2 * Real.pi : ℂ) ^ d := by
  classical
  have box : {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} =
      Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi) := by
    ext x
    simp [abs_le, Pi.le_def, forall_and]
  rw [integral_finsetSum, Finset.sum_mul]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul, cube_char]
    split <;> simp_all
  · intro j _
    rw [box]
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    fun_prop

/-! ### Part 2: Alternating Coefficients and the Weyl Integral Bridge -/

private noncomputable def coeffInt (F : MvPolynomial (Fin 8) ℤ) (e : Fin 8 → ℤ) : ℤ :=
  if ∀ i, 0 ≤ e i then F.coeff (Finsupp.equivFunOnFinite.symm (fun i => (e i).toNat)) else 0

private noncomputable def altCoeff (p : Fin 8 → ℕ) (F : MvPolynomial (Fin 8) ℤ) : ℤ :=
  ∑ π : Equiv.Perm (Fin 8), (Equiv.Perm.sign π : ℤ) *
    coeffInt F (fun i => (p i : ℤ) + (i : ℤ) - (π i : ℤ))

private lemma coeffInt_add (F G : MvPolynomial (Fin 8) ℤ) (e : Fin 8 → ℤ) :
    coeffInt (F + G) e = coeffInt F e + coeffInt G e := by
  unfold coeffInt
  split_ifs
  · exact MvPolynomial.coeff_add _ F G
  · ring

private lemma coeffInt_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 8) ℤ)
    (e : Fin 8 → ℤ) :
    coeffInt (∑ a ∈ s, f a) e = ∑ a ∈ s, coeffInt (f a) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffInt]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, coeffInt_add, ih, Finset.sum_insert ha]

private lemma altCoeff_add (p : Fin 8 → ℕ) (F G : MvPolynomial (Fin 8) ℤ) :
    altCoeff p (F + G) = altCoeff p F + altCoeff p G := by
  simp only [altCoeff, coeffInt_add, mul_add, Finset.sum_add_distrib]

private lemma altCoeff_sum {ι : Type*} (p : Fin 8 → ℕ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin 8) ℤ) :
    altCoeff p (∑ a ∈ s, f a) = ∑ a ∈ s, altCoeff p (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [altCoeff, coeffInt]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, altCoeff_add, ih, Finset.sum_insert ha]

private lemma coeffInt_X_pow_mul (i : Fin 8) (d : ℕ) (F : MvPolynomial (Fin 8) ℤ)
    (e : Fin 8 → ℤ) :
    coeffInt (X i ^ d * F) e = coeffInt F (Function.update e i (e i - d)) := by
  unfold coeffInt
  by_cases h1 : ∀ j, 0 ≤ e j
  · rw [if_pos h1]
    by_cases h2 : ∀ j, 0 ≤ Function.update e i (e i - d) j
    · rw [if_pos h2]
      have hdi : (d : ℤ) ≤ e i := by
        have := h2 i
        simp only [Function.update_self] at this
        omega
      let m1 : Fin 8 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => (e j).toNat)
      let m2 : Fin 8 →₀ ℕ := Finsupp.equivFunOnFinite.symm
        (fun j => (Function.update e i (e i - d) j).toNat)
      have hm : m1 = Finsupp.single i d + m2 := by
        ext j
        change (e j).toNat = (Finsupp.single i d j) + (Function.update e i (e i - d) j).toNat
        by_cases hj : j = i
        · subst hj
          simp only [Finsupp.single_eq_same, Function.update_self]
          have h1i := h1 j
          omega
        · simp [hj]
      change MvPolynomial.coeff m1 (X i ^ d * F) = MvPolynomial.coeff m2 F
      rw [MvPolynomial.X_pow_eq_monomial, hm, MvPolynomial.coeff_monomial_mul']
      simp
    · rw [if_neg h2]
      have hlt : e i < d := by
        by_contra hge
        push Not at hge
        apply h2
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self]
          omega
        · rw [Function.update_of_ne hj]
          exact h1 j
      rw [show X i ^ d = MvPolynomial.monomial (Finsupp.single i d) (1 : ℤ) by
            rw [MvPolynomial.X_pow_eq_monomial]]
      rw [MvPolynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      rcases x with ⟨x1, x2⟩
      rw [MvPolynomial.coeff_monomial]
      split_ifs with hx1
      · simp only at hx1
        subst hx1
        have hsum : Finsupp.single i d + x2 = Finsupp.equivFunOnFinite.symm (fun j => (e j).toNat) := by
          simpa using hx
        have hle_i := congrArg (fun f => f i) hsum
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle_i
        change d + x2 i = (e i).toNat at hle_i
        have h1i := h1 i
        omega
      · simp
  · rw [if_neg h1]
    rw [if_neg]
    intro h2
    apply h1
    intro j
    have hj2 := h2 j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self] at hj2
      omega
    · rwa [Function.update_of_ne hj] at hj2

private lemma coeffInt_rename (τ : Equiv.Perm (Fin 8)) (F : MvPolynomial (Fin 8) ℤ)
    (e : Fin 8 → ℤ) :
    coeffInt (MvPolynomial.rename τ F) e = coeffInt F (e ∘ τ) := by
  unfold coeffInt
  have hiff : (∀ i, 0 ≤ e i) ↔ (∀ i, 0 ≤ (e ∘ τ) i) :=
    ⟨fun h i => h (τ i), fun h i => by simpa using h (τ⁻¹ i)⟩
  by_cases h : ∀ i, 0 ≤ e i
  · rw [if_pos h, if_pos (hiff.mp h)]
    have hmap : Finsupp.equivFunOnFinite.symm (fun i => (e i).toNat) =
        Finsupp.mapDomain τ (Finsupp.equivFunOnFinite.symm (fun i => ((e ∘ τ) i).toNat)) := by
      ext j
      rw [Finsupp.mapDomain_equiv_apply]
      change (e j).toNat = (e (τ (τ⁻¹ j))).toNat
      simp
    rw [hmap, MvPolynomial.coeff_rename_mapDomain τ τ.injective]
  · rw [if_neg h, if_neg (mt hiff.mpr h)]

private lemma coeffInt_rename_eq (τ : Equiv.Perm (Fin 8)) (F : MvPolynomial (Fin 8) ℤ)
    (hF : MvPolynomial.rename τ F = F) (e : Fin 8 → ℤ) :
    coeffInt F (e ∘ τ) = coeffInt F e := by
  rw [← coeffInt_rename, hF]

private def angle7 (x : Fin 7 → ℝ) : Fin 8 → ℝ := Fin.cases 0 x
private noncomputable def z7 (x : Fin 7 → ℝ) (i : Fin 8) : ℂ := Complex.exp (Complex.I * angle7 x i)
private noncomputable def Z7 (x : Fin 7 → ℝ) : ℂ := ∏ i : Fin 8, z7 x i
private noncomputable def W7 (x : Fin 7 → ℝ) : ℝ :=
  ∏ i : Fin 8, ∏ j ∈ Finset.univ.erase i, ‖z7 x i - z7 x j‖

private lemma z7_zpow (x : Fin 7 → ℝ) (i : Fin 8) (m : ℤ) :
    (z7 x i) ^ m = Complex.exp ((m : ℂ) * Complex.I * (angle7 x i : ℂ)) := by
  unfold z7
  rw [← Complex.exp_int_mul]
  congr 1
  ring

private lemma z7_pow (x : Fin 7 → ℝ) (i : Fin 8) (m : ℕ) :
    (z7 x i) ^ m = Complex.exp ((m : ℂ) * Complex.I * (angle7 x i : ℂ)) := by
  simpa using z7_zpow x i (m : ℤ)

private lemma z7_conj (x : Fin 7 → ℝ) (i : Fin 8) :
    starRingEnd ℂ (z7 x i) = (z7 x i) ^ (-1 : ℤ) := by
  unfold z7
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private lemma z7_ne_zero (x : Fin 7 → ℝ) (i : Fin 8) : z7 x i ≠ 0 :=
  Complex.exp_ne_zero _

private lemma W7_eq_norm_sq_vandermonde (x : Fin 7 → ℝ) :
    (W7 x : ℂ) =
      ∑ σ : Equiv.Perm (Fin 8), ∑ τ : Equiv.Perm (Fin 8),
        ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ i : Fin 8, (z7 x i) ^ ((σ i : ℤ) - (τ i : ℤ)) := by
  let V : ℂ := ∏ i : Fin 8, ∏ j ∈ Finset.Ioi i, (z7 x j - z7 x i)
  have hW : W7 x = ‖V‖ ^ 2 := by
    have hsplit : ∀ i : Fin 8,
        ∏ j ∈ Finset.univ.erase i, ‖z7 x i - z7 x j‖ =
          (∏ j ∈ Finset.Iio i, ‖z7 x i - z7 x j‖) *
          (∏ j ∈ Finset.Ioi i, ‖z7 x i - z7 x j‖) := by
      intro i
      rw [← Finset.prod_union]
      · congr 1
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_Iio, Finset.mem_Ioi]
        exact ne_iff_lt_or_gt
      · rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_Iio, Finset.mem_Ioi] at hj1 hj2
        exact lt_asymm hj1 hj2
    have hW1 : W7 x = (∏ i : Fin 8, ∏ j ∈ Finset.Iio i, ‖z7 x i - z7 x j‖) *
        (∏ i : Fin 8, ∏ j ∈ Finset.Ioi i, ‖z7 x i - z7 x j‖) := by
      unfold W7
      simp_rw [hsplit, Finset.prod_mul_distrib]
    have hswap : (∏ i : Fin 8, ∏ j ∈ Finset.Iio i, ‖z7 x i - z7 x j‖) =
        ∏ i : Fin 8, ∏ j ∈ Finset.Ioi i, ‖z7 x j - z7 x i‖ := by
      rw [Finset.prod_sigma', Finset.prod_sigma']
      refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and] at hp ⊢
        exact hp
      · intro p1 _ p2 _ h
        cases p1; cases p2
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        simp [h.1, h.2]
      · intro q hq
        refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and] at hq ⊢
        exact hq
      · intro p _
        rfl
    have hrev : (∏ i : Fin 8, ∏ j ∈ Finset.Ioi i, ‖z7 x i - z7 x j‖) =
        ∏ i : Fin 8, ∏ j ∈ Finset.Ioi i, ‖z7 x j - z7 x i‖ := by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      exact norm_sub_rev _ _
    rw [hW1, hswap, hrev, ← sq]
    simp only [V, norm_prod]
  have hVc : (W7 x : ℂ) = V * starRingEnd ℂ V := by
    rw [hW]
    have hmul := Complex.mul_conj V
    rw [Complex.normSq_eq_norm_sq] at hmul
    exact hmul.symm
  have hVdet : V = ∑ σ : Equiv.Perm (Fin 8),
      (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin 8, (z7 x i) ^ (σ i : ℕ) := by
    have hv := Matrix.det_vandermonde (z7 x)
    have hdet : (Matrix.vandermonde (z7 x)).det =
        ∑ σ : Equiv.Perm (Fin 8), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin 8, (z7 x i) ^ (σ i : ℕ) := by
      rw [← Matrix.det_transpose, Matrix.det_apply']
      apply Finset.sum_congr rfl
      intro σ _
      simp [Matrix.vandermonde_apply]
    rw [← hdet, hv]
  have hVconj : starRingEnd ℂ V = ∑ τ : Equiv.Perm (Fin 8),
      (Equiv.Perm.sign τ : ℂ) * ∏ i : Fin 8, (z7 x i) ^ (-(τ i : ℤ)) := by
    rw [hVdet, map_sum]
    apply Finset.sum_congr rfl
    intro τ _
    rw [map_mul, map_intCast, map_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [map_pow, z7_conj, ← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  rw [hVc, hVconj, hVdet, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  push_cast
  have hprod : (∏ i : Fin 8, (z7 x i) ^ (σ i : ℕ)) * (∏ i : Fin 8, (z7 x i) ^ (-(τ i : ℤ))) =
      ∏ i : Fin 8, (z7 x i) ^ ((σ i : ℤ) - (τ i : ℤ)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← zpow_natCast, ← zpow_add₀ (z7_ne_zero x i), sub_eq_add_neg]
  calc
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin 8, (z7 x i) ^ (σ i : ℕ)) *
        (((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i : Fin 8, (z7 x i) ^ (-(τ i : ℤ)))
      = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ((∏ i : Fin 8, (z7 x i) ^ (σ i : ℕ)) * (∏ i : Fin 8, (z7 x i) ^ (-(τ i : ℤ)))) := by ring
    _ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ i : Fin 8, (z7 x i) ^ ((σ i : ℤ) - (τ i : ℤ)) := by rw [hprod]

private lemma prod_z7_zpow (x : Fin 7 → ℝ) (e : Fin 8 → ℤ) :
    (∏ i : Fin 8, (z7 x i) ^ (e i)) =
      ∏ j : Fin 7, Complex.exp ((e (Fin.succ j) : ℂ) * Complex.I * (x j : ℂ)) := by
  rw [Fin.prod_univ_succ]
  have h0 : (z7 x 0) ^ (e 0) = 1 := by
    rw [z7_zpow]
    simp [angle7]
  rw [h0, one_mul]
  apply Finset.prod_congr rfl
  intro j _
  rw [z7_zpow]
  simp [angle7]

private lemma weyl_integral_bridge (n : ℕ) (F : MvPolynomial (Fin 8) ℤ)
    (hHom : ∀ α ∈ F.support, ∑ i : Fin 8, α i = 8 * n)
    (hSym : ∀ τ : Equiv.Perm (Fin 8), MvPolynomial.rename τ F = F) :
    (∫ x in {x : Fin 7 → ℝ | ∀ i, |x i| ≤ Real.pi},
        W7 x * (MvPolynomial.eval₂ (Int.castRingHom ℂ) (z7 x) F / (Z7 x) ^ n).re) /
      ((Nat.factorial 8 : ℝ) * (2 * Real.pi) ^ 7) =
      (altCoeff (fun _ => n) F : ℝ) := by
  classical
  let box : Set (Fin 7 → ℝ) := {x : Fin 7 → ℝ | ∀ i, |x i| ≤ Real.pi}
  let idx : Finset (Equiv.Perm (Fin 8) × Equiv.Perm (Fin 8) × (Fin 8 →₀ ℕ)) :=
    Finset.univ ×ˢ (Finset.univ ×ˢ F.support)
  let c : Equiv.Perm (Fin 8) × Equiv.Perm (Fin 8) × (Fin 8 →₀ ℕ) → ℂ := fun t =>
    ((Equiv.Perm.sign t.1 * Equiv.Perm.sign t.2.1 * F.coeff t.2.2 : ℤ) : ℂ)
  let k : Equiv.Perm (Fin 8) × Equiv.Perm (Fin 8) × (Fin 8 →₀ ℕ) → Fin 7 → ℤ := fun t j =>
    (t.2.2 (Fin.succ j) : ℤ) + (t.1 (Fin.succ j) : ℤ) - (t.2.1 (Fin.succ j) : ℤ) - (n : ℤ)
  have hexpand : ∀ x : Fin 7 → ℝ,
      (W7 x : ℂ) * (MvPolynomial.eval₂ (Int.castRingHom ℂ) (z7 x) F / (Z7 x) ^ n) =
        ∑ t ∈ idx, c t * ∏ j : Fin 7, Complex.exp ((k t j : ℂ) * Complex.I * (x j : ℂ)) := by
    intro x
    rw [W7_eq_norm_sq_vandermonde, MvPolynomial.eval₂_eq']
    have hZ : ((Z7 x) ^ n)⁻¹ = ∏ i : Fin 8, (z7 x i) ^ (-(n : ℤ)) := by
      unfold Z7
      rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [zpow_neg, zpow_natCast]
    rw [div_eq_mul_inv, hZ]
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    simp only [idx, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.sum_congr rfl
    intro α _
    simp only [c, k, Int.cast_mul, eq_intCast]
    rw [← prod_z7_zpow x (fun i => (α i : ℤ) + (σ i : ℤ) - (τ i : ℤ) - (n : ℤ))]
    have hprod :
        (∏ i : Fin 8, (z7 x i) ^ ((σ i : ℤ) - (τ i : ℤ))) *
        ((∏ i : Fin 8, (z7 x i) ^ (α i : ℕ)) * (∏ i : Fin 8, (z7 x i) ^ (-(n : ℤ)))) =
        ∏ i : Fin 8, (z7 x i) ^ ((α i : ℤ) + (σ i : ℤ) - (τ i : ℤ) - (n : ℤ)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← zpow_natCast, ← zpow_add₀ (z7_ne_zero x i), ← zpow_add₀ (z7_ne_zero x i)]
      congr 1
      ring
    calc
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          (∏ i : Fin 8, (z7 x i) ^ ((σ i : ℤ) - (τ i : ℤ))) *
          ((((F.coeff α : ℤ) : ℂ) * ∏ i : Fin 8, (z7 x i) ^ (α i : ℕ)) *
            ∏ i : Fin 8, (z7 x i) ^ (-(n : ℤ)))
        = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((F.coeff α : ℤ) : ℂ) *
            ((∏ i : Fin 8, (z7 x i) ^ ((σ i : ℤ) - (τ i : ℤ))) *
              ((∏ i : Fin 8, (z7 x i) ^ (α i : ℕ)) *
                ∏ i : Fin 8, (z7 x i) ^ (-(n : ℤ)))) := by ring
      _ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((F.coeff α : ℤ) : ℂ) *
            ∏ i : Fin 8, (z7 x i) ^ ((α i : ℤ) + (σ i : ℤ) - (τ i : ℤ) - (n : ℤ)) := by
          rw [hprod]
  have hint_c : IntegrableOn (fun x => (W7 x : ℂ) *
      (MvPolynomial.eval₂ (Int.castRingHom ℂ) (z7 x) F / (Z7 x) ^ n)) box volume := by
    have hbox : box = Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi) := by
      ext x
      simp [box, abs_le, Pi.le_def, forall_and]
    rw [hbox]
    have hcont : Continuous (fun x => (W7 x : ℂ) *
        (MvPolynomial.eval₂ (Int.castRingHom ℂ) (z7 x) F / (Z7 x) ^ n)) := by
      simp_rw [hexpand]
      fun_prop
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hre : (∫ x in box, W7 x *
      (MvPolynomial.eval₂ (Int.castRingHom ℂ) (z7 x) F / (Z7 x) ^ n).re) =
      (∫ x in box, (W7 x : ℂ) *
        (MvPolynomial.eval₂ (Int.castRingHom ℂ) (z7 x) F / (Z7 x) ^ n)).re := by
    have hpt : ∀ x, W7 x * (MvPolynomial.eval₂ (Int.castRingHom ℂ) (z7 x) F / (Z7 x) ^ n).re =
        Complex.reCLM ((W7 x : ℂ) *
          (MvPolynomial.eval₂ (Int.castRingHom ℂ) (z7 x) F / (Z7 x) ^ n)) := by
      intro x
      simp [Complex.reCLM_apply, Complex.mul_re]
    simp_rw [hpt]
    exact Complex.reCLM.integral_comp_comm hint_c
  have hval_c : (∫ x in box, (W7 x : ℂ) *
      (MvPolynomial.eval₂ (Int.castRingHom ℂ) (z7 x) F / (Z7 x) ^ n)) =
      (((Nat.factorial 8 : ℤ) * altCoeff (fun _ => n) F : ℤ) : ℂ) * (2 * Real.pi : ℂ) ^ 7 := by
    simp_rw [hexpand]
    rw [finite_fourier_integral idx c k]
    congr 1
    simp only [idx, Finset.sum_product]
    have hinner : ∀ σ τ : Equiv.Perm (Fin 8),
        (∑ α ∈ F.support, if k (σ, τ, α) = 0 then c (σ, τ, α) else 0) =
          ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
            (coeffInt F (fun i => (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)) : ℂ) := by
      intro σ τ
      have hcond : ∀ α ∈ F.support,
          k (σ, τ, α) = 0 ↔ ∀ i : Fin 8, (α i : ℤ) = (n : ℤ) + (τ i : ℤ) - (σ i : ℤ) := by
        intro α hα
        constructor
        · intro hk
          have hsucc : ∀ j : Fin 7,
              (α (Fin.succ j) : ℤ) = (n : ℤ) + (τ (Fin.succ j) : ℤ) - (σ (Fin.succ j) : ℤ) := by
            intro j
            have hj := congrFun hk j
            simp only [k, Pi.zero_apply] at hj
            omega
          have hsum_α : ∑ i : Fin 8, (α i : ℤ) = 8 * (n : ℤ) := by
            have := hHom α hα
            exact_mod_cast this
          have hsum_σ : ∑ i : Fin 8, (σ i : ℤ) = ∑ i : Fin 8, (i : ℤ) :=
            Equiv.sum_comp σ (fun i : Fin 8 => (i : ℤ))
          have hsum_τ : ∑ i : Fin 8, (τ i : ℤ) = ∑ i : Fin 8, (i : ℤ) :=
            Equiv.sum_comp τ (fun i : Fin 8 => (i : ℤ))
          have hsum_e : ∑ i : Fin 8, ((α i : ℤ) + (σ i : ℤ) - (τ i : ℤ) - (n : ℤ)) = 0 := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            omega
          rw [Fin.sum_univ_succ] at hsum_e
          have hrest : ∑ j : Fin 7,
              ((α (Fin.succ j) : ℤ) + (σ (Fin.succ j) : ℤ) - (τ (Fin.succ j) : ℤ) - (n : ℤ)) = 0 := by
            apply Finset.sum_eq_zero
            intro j _
            have := hsucc j
            omega
          have h0 : (α 0 : ℤ) = (n : ℤ) + (τ 0 : ℤ) - (σ 0 : ℤ) := by omega
          intro i
          refine Fin.cases h0 hsucc i
        · intro hall
          ext j
          simp only [k, Pi.zero_apply]
          have := hall (Fin.succ j)
          omega
      have hsum_eq :
          (∑ α ∈ F.support, if k (σ, τ, α) = 0 then c (σ, τ, α) else 0) =
            ∑ α ∈ F.support, if (∀ i : Fin 8, (α i : ℤ) = (n : ℤ) + (τ i : ℤ) - (σ i : ℤ))
              then c (σ, τ, α) else 0 := by
        apply Finset.sum_congr rfl
        intro α hα
        rw [if_congr (hcond α hα) rfl rfl]
      rw [hsum_eq]
      unfold coeffInt
      by_cases hnn : ∀ i : Fin 8, 0 ≤ (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)
      · rw [if_pos hnn]
        let α0 : Fin 8 →₀ ℕ := Finsupp.equivFunOnFinite.symm
          (fun i => ((n : ℤ) + (τ i : ℤ) - (σ i : ℤ)).toNat)
        have hα0_eq : ∀ α : Fin 8 →₀ ℕ,
            (∀ i : Fin 8, (α i : ℤ) = (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)) ↔ α = α0 := by
          intro α
          constructor
          · intro h
            ext i
            have hi := h i
            have hnni := hnn i
            change α i = ((n : ℤ) + (τ i : ℤ) - (σ i : ℤ)).toNat
            omega
          · rintro rfl i
            have hnni := hnn i
            change (((n : ℤ) + (τ i : ℤ) - (σ i : ℤ)).toNat : ℤ) = (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)
            omega
        simp_rw [hα0_eq]
        rw [Finset.sum_ite_eq']
        by_cases hmem : α0 ∈ F.support
        · rw [if_pos hmem]
          simp [c, α0]
        · rw [if_neg hmem]
          have hc0 : F.coeff α0 = 0 := MvPolynomial.notMem_support_iff.mp hmem
          change 0 = ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) * ((F.coeff α0 : ℤ) : ℂ)
          rw [hc0]
          simp
      · rw [if_neg hnn]
        simp only [Int.cast_zero, mul_zero]
        apply Finset.sum_eq_zero
        intro α _
        rw [if_neg]
        intro h
        apply hnn
        intro i
        rw [← h i]
        exact Int.natCast_nonneg _
    have hsum_st :
        (∑ σ : Equiv.Perm (Fin 8), ∑ τ : Equiv.Perm (Fin 8),
          ∑ α ∈ F.support, if k (σ, τ, α) = 0 then c (σ, τ, α) else 0) =
        ∑ τ : Equiv.Perm (Fin 8), ∑ σ : Equiv.Perm (Fin 8),
          ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
            (coeffInt F (fun i => (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)) : ℂ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro τ _
      apply Finset.sum_congr rfl
      intro σ _
      exact hinner σ τ
    rw [hsum_st]
    have htau : ∀ τ : Equiv.Perm (Fin 8),
        (∑ σ : Equiv.Perm (Fin 8),
          ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
            (coeffInt F (fun i => (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)) : ℂ)) =
          (altCoeff (fun _ => n) F : ℂ) := by
      intro τ
      rw [altCoeff, Int.cast_sum]
      refine Fintype.sum_equiv (Equiv.mulRight τ).symm _ _ ?_
      intro σ
      let π : Equiv.Perm (Fin 8) := σ * τ⁻¹
      change ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
          (coeffInt F (fun i => (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)) : ℂ) =
        (((Equiv.Perm.sign π : ℤ) * coeffInt F (fun i => (n : ℤ) + (i : ℤ) - (π i : ℤ)) : ℤ) : ℂ)
      have hsgn : (Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) = (Equiv.Perm.sign π : ℤ) := by
        have h1 : σ = π * τ := by simp [π]
        rw [h1, map_mul]
        have hsq : ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ)) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
        calc
          ((Equiv.Perm.sign π * Equiv.Perm.sign τ : ℤˣ) : ℤ) * (Equiv.Perm.sign τ : ℤ)
            = (Equiv.Perm.sign π : ℤ) * ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ)) := by
                push_cast; ring
          _ = (Equiv.Perm.sign π : ℤ) := by rw [hsq, mul_one]
      have hcoeff : coeffInt F (fun i => (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)) =
          coeffInt F (fun i => (n : ℤ) + (i : ℤ) - (π i : ℤ)) := by
        have heq : (fun i => (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)) =
            (fun j : Fin 8 => (n : ℤ) + (j : ℤ) - (π j : ℤ)) ∘ τ := by
          ext i
          simp [π]
        rw [heq]
        exact coeffInt_rename_eq τ F (hSym τ) _
      rw [hsgn, hcoeff]
      push_cast
      rfl
    simp_rw [htau]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    simp [nsmul_eq_mul]
  rw [hre, hval_c]
  have hpi : (2 * Real.pi : ℂ) ^ 7 = (((2 * Real.pi) ^ 7 : ℝ) : ℂ) := by push_cast; rfl
  rw [hpi, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  push_cast
  have hfac : (Nat.factorial 8 : ℝ) ≠ 0 := by positivity
  have hpi6 : (2 * Real.pi) ^ 7 ≠ 0 := by positivity
  field_simp

/-! ### Part 3: Combinatorial Path Count Recurrence and Polynomial Identity -/

private noncomputable def SPoly : MvPolynomial (Fin 8) ℤ := ∑ i : Fin 8, X i

private noncomputable def Phi : ℕ → MvPolynomial (Fin 8) ℤ → MvPolynomial (Fin 8) ℤ
  | 0, _ => 1
  | m + 1, x => SPoly * (SPoly + x) ^ m

private noncomputable def PPoly (p : Fin 8 → ℕ) : MvPolynomial (Fin 8) ℤ :=
  ∏ i : Fin 8, Phi (p i) (X i)

private lemma SPoly_rename (τ : Equiv.Perm (Fin 8)) :
    MvPolynomial.rename τ SPoly = SPoly := by
  unfold SPoly
  rw [map_sum]
  simp_rw [MvPolynomial.rename_X]
  exact Equiv.sum_comp τ (fun i : Fin 8 => (X i : MvPolynomial (Fin 8) ℤ))

private lemma SPoly_ne_zero : SPoly ≠ 0 := by
  intro h
  have h0 := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 8) 1)) h
  rw [SPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at h0
  rw [Finset.sum_eq_single (0 : Fin 8)] at h0
  · simp [MvPolynomial.coeff_X] at h0
  · intro b _ hb
    rw [MvPolynomial.coeff_X]
    rw [if_neg]
    intro heq
    have := congrArg (fun f => f b) heq
    simp [hb] at this
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

private lemma phi_geom_sum (m : ℕ) (hm : 1 ≤ m) (x : MvPolynomial (Fin 8) ℤ) :
    ∑ q ∈ Finset.range m, Phi q x * x ^ (m - q) = x * (SPoly + x) ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  induction k with
  | zero =>
    simp [Phi]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hshift : ∑ q ∈ Finset.range (k + 1), Phi q x * x ^ (k + 2 - q) =
        x * ∑ q ∈ Finset.range (k + 1), Phi q x * x ^ (k + 1 - q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      have hqk : q < k + 1 := Finset.mem_range.mp hq
      have hexp : k + 2 - q = (k + 1 - q) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hshift, ih (by omega)]
    simp only [Nat.succ_sub_one, Phi]
    have hexp : k + 1 + 1 - (k + 1) = 1 := by omega
    rw [hexp, pow_one, pow_succ]
    ring

private lemma altCoeff_X_mul_vanish (p : Fin 8 → ℕ) (hp : Monotone p) (i : Fin 8)
    (hpi : p i = 0) (Q : MvPolynomial (Fin 8) ℤ) :
    altCoeff p (X i * Q) = 0 := by
  unfold altCoeff
  apply Finset.sum_eq_zero
  intro π _
  have hzero : coeffInt (X i * Q) (fun j => (p j : ℤ) + (j : ℤ) - (π j : ℤ)) = 0 := by
    have hpow : X i * Q = X i ^ 1 * Q := by simp
    rw [hpow, coeffInt_X_pow_mul]
    unfold coeffInt
    rw [if_neg]
    intro hall
    have hle_j : ∀ j : Fin 8, j.1 ≤ i.1 → (π j).1 ≤ j.1 := by
      intro j hj
      have hpj : p j = 0 := by
        have hle := hp (show j ≤ i from hj)
        omega
      have hnn := hall j
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, hpj, Nat.cast_zero, zero_add, Nat.cast_one] at hnn
        omega
      · simp only [Function.update_of_ne hji, hpj, Nat.cast_zero, zero_add] at hnn
        omega
    have hlt_i : (π i).1 < i.1 := by
      have hnn := hall i
      simp only [Function.update_self, hpi, Nat.cast_zero, zero_add, Nat.cast_one] at hnn
      omega
    let S : Finset (Fin 8) := Finset.univ.filter (fun j : Fin 8 => j.1 ≤ i.1)
    let T : Finset (Fin 8) := Finset.univ.filter (fun j : Fin 8 => j.1 < i.1)
    have hmaps : Set.MapsTo π S T := by
      intro j hj
      simp only [S, T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_cases hji : j = i
      · subst hji; exact hlt_i
      · have hlt : j.1 < i.1 := by omega
        have := hle_j j hj
        omega
    have hcard : S.card ≤ T.card := Finset.card_le_card_of_injOn π hmaps π.injective.injOn
    have hST : T ⊂ S := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro j hj
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        omega
      · intro heq
        have hiS : i ∈ S := by simp [S]
        rw [← heq] at hiS
        simp [T] at hiS
    have := Finset.card_lt_card hST
    omega
  rw [hzero, mul_zero]

private lemma altCoeff_swap_vanish (p : Fin 8 → ℕ) (i j : Fin 8) (hij : i ≠ j)
    (d : ℕ) (R : MvPolynomial (Fin 8) ℤ)
    (hR : MvPolynomial.rename (Equiv.swap i j) R = R)
    (heq : (p i : ℤ) + (i : ℤ) - (d : ℤ) = (p j : ℤ) + (j : ℤ)) :
    altCoeff p (X i ^ d * R) = 0 := by
  let τ : Equiv.Perm (Fin 8) := Equiv.swap i j
  have hterm : ∀ π : Equiv.Perm (Fin 8),
      (Equiv.Perm.sign π : ℤ) *
          coeffInt (X i ^ d * R) (fun k => (p k : ℤ) + (k : ℤ) - (π k : ℤ)) =
        - ((Equiv.Perm.sign (π * τ) : ℤ) *
          coeffInt (X i ^ d * R) (fun k => (p k : ℤ) + (k : ℤ) - ((π * τ) k : ℤ))) := by
    intro π
    have hsgn : (Equiv.Perm.sign (π * τ) : ℤ) = -(Equiv.Perm.sign π : ℤ) := by
      rw [map_mul, Equiv.Perm.sign_swap hij]
      push_cast
      ring
    rw [hsgn]
    rw [coeffInt_X_pow_mul, coeffInt_X_pow_mul]
    have hβ : Function.update (fun k => (p k : ℤ) + (k : ℤ) - ((π * τ) k : ℤ)) i
        ((p i : ℤ) + (i : ℤ) - ((π * τ) i : ℤ) - (d : ℤ)) =
      (Function.update (fun k => (p k : ℤ) + (k : ℤ) - (π k : ℤ)) i
        ((p i : ℤ) + (i : ℤ) - (π i : ℤ) - (d : ℤ))) ∘ τ := by
      ext k
      by_cases hki : k = i
      · subst hki
        simp only [Function.update_self, Function.comp_apply, τ, Equiv.Perm.mul_apply,
          Equiv.swap_apply_left]
        rw [Function.update_of_ne hij.symm]
        omega
      · rw [Function.update_of_ne hki]
        by_cases hkj : k = j
        · subst hkj
          simp only [Function.comp_apply, τ, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
            Function.update_self]
          omega
        · simp only [Function.comp_apply, τ, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne hki hkj, Function.update_of_ne hki]
    rw [hβ, coeffInt_rename_eq τ R hR]
    ring
  have hneg : altCoeff p (X i ^ d * R) = - altCoeff p (X i ^ d * R) := by
    unfold altCoeff
    calc
      ∑ π : Equiv.Perm (Fin 8), (Equiv.Perm.sign π : ℤ) *
          coeffInt (X i ^ d * R) (fun k => (p k : ℤ) + (k : ℤ) - (π k : ℤ))
        = ∑ π : Equiv.Perm (Fin 8), - ((Equiv.Perm.sign (π * τ) : ℤ) *
            coeffInt (X i ^ d * R) (fun k => (p k : ℤ) + (k : ℤ) - ((π * τ) k : ℤ))) := by
            apply Finset.sum_congr rfl; intro π _; exact hterm π
      _ = - ∑ π : Equiv.Perm (Fin 8), (Equiv.Perm.sign (π * τ) : ℤ) *
            coeffInt (X i ^ d * R) (fun k => (p k : ℤ) + (k : ℤ) - ((π * τ) k : ℤ)) := by
            rw [Finset.sum_neg_distrib]
      _ = - ∑ π : Equiv.Perm (Fin 8), (Equiv.Perm.sign π : ℤ) *
            coeffInt (X i ^ d * R) (fun k => (p k : ℤ) + (k : ℤ) - (π k : ℤ)) := by
            congr 1
            exact Equiv.sum_comp (Equiv.mulRight τ) (fun π : Equiv.Perm (Fin 8) =>
              (Equiv.Perm.sign π : ℤ) *
                coeffInt (X i ^ d * R) (fun k => (p k : ℤ) + (k : ℤ) - (π k : ℤ)))
  omega

private def lowerBound (p : Fin 8 → ℕ) (i : Fin 8) : ℕ :=
  if h : 0 < i.1 then p ⟨i.1 - 1, by omega⟩ else 0

private lemma altCoeff_PPoly_zero : altCoeff (fun _ => 0) (PPoly (fun _ => 0)) = 1 := by
  have hP0 : PPoly (fun _ => 0) = 1 := by simp [PPoly, Phi]
  rw [hP0]
  unfold altCoeff
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 8))]
  · have hzero_fn : (Finsupp.equivFunOnFinite.symm (fun _ : Fin 8 => (0 : ℕ))) = 0 := by
      ext i; rfl
    simp [coeffInt, hzero_fn, MvPolynomial.coeff_one]
  · intro π _ hπ
    have h0 : coeffInt 1 (fun i => ((0 : ℕ) : ℤ) + (i : ℤ) - (π i : ℤ)) = 0 := by
      unfold coeffInt
      by_cases hnn : ∀ i : Fin 8, 0 ≤ ((0 : ℕ) : ℤ) + (i : ℤ) - (π i : ℤ)
      · exfalso
        apply hπ
        ext i
        have hle : ∀ j : Fin 8, (π j).1 ≤ j.1 := by
          intro j
          have := hnn j
          omega
        have hsum : ∑ j : Fin 8, (π j).1 = ∑ j : Fin 8, j.1 :=
          Equiv.sum_comp π (fun j : Fin 8 => j.1)
        have heq := Finset.sum_eq_sum_iff_of_le (fun j _ => hle j) |>.mp hsum i (Finset.mem_univ i)
        simpa using heq
      · rw [if_neg hnn]
    rw [h0, mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private lemma altCoeff_PPoly_recurrence (p : Fin 8 → ℕ) (hp : Monotone p)
    (hpnz : p ≠ fun _ => 0) :
    altCoeff p (PPoly p) =
      ∑ i : Fin 8, ∑ q ∈ Finset.Ico (lowerBound p i) (p i),
        altCoeff (Function.update p i q) (PPoly (Function.update p i q)) := by
  classical
  -- Step A: SPoly divides PPoly p because some coordinate is positive
  have hex_pos : ∃ r : Fin 8, 0 < p r := by
    by_contra hall
    push Not at hall
    apply hpnz
    ext r
    have := hall r
    omega
  obtain ⟨r0, hr0⟩ := hex_pos
  obtain ⟨m0, hm0⟩ := Nat.exists_eq_succ_of_ne_zero hr0.ne'
  let Qp : MvPolynomial (Fin 8) ℤ :=
    (SPoly + X r0) ^ m0 * ∏ j ∈ Finset.univ.erase r0, Phi (p j) (X j)
  have hP_eq_SQ : PPoly p = SPoly * Qp := by
    unfold PPoly
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0), hm0, Phi]
    simp only [Qp]
    ring
  -- Step B: For every i with p i ≥ 1, sum over q ∈ range (p i)
  have hbranch_pos : ∀ i : Fin 8, 1 ≤ p i →
      SPoly * (∑ q ∈ Finset.range (p i), X i ^ (p i - q) * PPoly (Function.update p i q)) =
        X i * PPoly p := by
    intro i hpi
    have hfac : ∀ q ∈ Finset.range (p i),
        X i ^ (p i - q) * PPoly (Function.update p i q) =
          (∏ j ∈ Finset.univ.erase i, Phi (p j) (X j)) * (Phi q (X i) * X i ^ (p i - q)) := by
      intro q _
      unfold PPoly
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      rw [Function.update_self]
      have her : ∏ j ∈ Finset.univ.erase i, Phi (Function.update p i q j) (X j) =
          ∏ j ∈ Finset.univ.erase i, Phi (p j) (X j) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [her]
      ring
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, phi_geom_sum (p i) hpi (X i)]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p i ≠ 0)
    unfold PPoly
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hm, Phi]
    simp only [Nat.succ_sub_one]
    ring
  -- Step C: Exact polynomial identity after canceling SPoly
  have hpoly_id :
      PPoly p =
        (∑ i ∈ Finset.univ.filter (fun i : Fin 8 => 1 ≤ p i),
          ∑ q ∈ Finset.range (p i), X i ^ (p i - q) * PPoly (Function.update p i q)) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin 8 => p i = 0), X i * Qp := by
    apply mul_left_cancel₀ SPoly_ne_zero
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin 8 => 1 ≤ p i),
        SPoly * ∑ q ∈ Finset.range (p i), X i ^ (p i - q) * PPoly (Function.update p i q)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin 8 => 1 ≤ p i), X i * PPoly p := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hbranch_pos i (Finset.mem_filter.mp hi).2
    have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin 8 => p i = 0), SPoly * (X i * Qp)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin 8 => p i = 0), X i * PPoly p := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hP_eq_SQ]
      ring
    rw [h1, h2]
    have hunion : (Finset.univ.filter (fun i : Fin 8 => 1 ≤ p i)) ∪
        (Finset.univ.filter (fun i : Fin 8 => p i = 0)) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin 8 => 1 ≤ p i))
        (Finset.univ.filter (fun i : Fin 8 => p i = 0)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      omega
    rw [← Finset.sum_union hdisj, hunion, ← Finset.sum_mul]
    rfl
  -- Step D: Apply altCoeff to hpoly_id
  rw [hpoly_id, altCoeff_add, altCoeff_sum, altCoeff_sum]
  have hzero_part : (∑ i ∈ Finset.univ.filter (fun i : Fin 8 => p i = 0),
      altCoeff p (X i * Qp)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact altCoeff_X_mul_vanish p hp i (Finset.mem_filter.mp hi).2 Qp
  rw [hzero_part, add_zero]
  -- Step E: For each i, show the tail q < lowerBound p i vanishes and the head equals the recurrence
  have hshift_term : ∀ (i : Fin 8) (q : ℕ), q < p i →
      altCoeff p (X i ^ (p i - q) * PPoly (Function.update p i q)) =
        altCoeff (Function.update p i q) (PPoly (Function.update p i q)) := by
    intro i q hq
    unfold altCoeff
    apply Finset.sum_congr rfl
    intro π _
    rw [coeffInt_X_pow_mul]
    congr 2
    ext j
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self]
      omega
    · simp [Function.update_of_ne hji]
  have htail_vanish : ∀ i : Fin 8, 1 ≤ p i →
      altCoeff p (∑ q ∈ Finset.range (lowerBound p i),
        X i ^ (p i - q) * PPoly (Function.update p i q)) = 0 := by
    intro i _
    by_cases hlb : lowerBound p i = 0
    · simp [hlb, altCoeff, coeffInt]
    · have hi0 : 0 < i.1 := by
        by_contra h0
        simp [lowerBound, h0] at hlb
      let iprev : Fin 8 := ⟨i.1 - 1, by omega⟩
      have hlb_eq : lowerBound p i = p iprev := by
        simp [lowerBound, hi0, iprev]
      have hprev_pos : 1 ≤ p iprev := by omega
      have hprev_le : p iprev ≤ p i := hp (show iprev ≤ i by simp [iprev, Fin.le_def])
      have hne : i ≠ iprev := by
        intro heq
        have := congrArg Fin.val heq
        simp [iprev] at this
        omega
      have hsum_eq :
          (∑ q ∈ Finset.range (lowerBound p i), X i ^ (p i - q) * PPoly (Function.update p i q)) =
            X i ^ (p i - p iprev + 1) *
              (SPoly * (SPoly + X iprev) ^ (p iprev - 1) * (SPoly + X i) ^ (p iprev - 1) *
                ∏ j ∈ (Finset.univ.erase i).erase iprev, Phi (p j) (X j)) := by
        rw [hlb_eq]
        have hfac : ∀ q ∈ Finset.range (p iprev),
            X i ^ (p i - q) * PPoly (Function.update p i q) =
              X i ^ (p i - p iprev) *
                (∏ j ∈ Finset.univ.erase i, Phi (p j) (X j)) *
                (Phi q (X i) * X i ^ (p iprev - q)) := by
          intro q hq
          have hqlt : q < p iprev := Finset.mem_range.mp hq
          unfold PPoly
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
          have her : ∏ j ∈ Finset.univ.erase i, Phi (Function.update p i q j) (X j) =
              ∏ j ∈ Finset.univ.erase i, Phi (p j) (X j) := by
            apply Finset.prod_congr rfl
            intro j hj
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [her]
          have hexp : p i - q = (p i - p iprev) + (p iprev - q) := by omega
          rw [hexp, pow_add]
          ring
        rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, phi_geom_sum (p iprev) hprev_pos (X i)]
        have hmem_prev : iprev ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hmem_prev]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p iprev ≠ 0)
        rw [hm, Phi]
        simp only [Nat.succ_sub_one]
        rw [pow_succ]
        ring
      rw [hsum_eq]
      apply altCoeff_swap_vanish p i iprev hne (p i - p iprev + 1)
      · let τ := Equiv.swap i iprev
        change MvPolynomial.rename τ _ = _
        rw [map_mul, map_mul, map_mul, SPoly_rename τ, map_pow, map_pow, map_add, map_add,
          SPoly_rename τ, MvPolynomial.rename_X, MvPolynomial.rename_X]
        have hτ1 : τ iprev = i := Equiv.swap_apply_right i iprev
        have hτ2 : τ i = iprev := Equiv.swap_apply_left i iprev
        rw [hτ1, hτ2]
        have hprod_sym :
            MvPolynomial.rename τ (∏ j ∈ (Finset.univ.erase i).erase iprev, Phi (p j) (X j)) =
              ∏ j ∈ (Finset.univ.erase i).erase iprev, Phi (p j) (X j) := by
          rw [map_prod]
          apply Finset.prod_congr rfl
          intro j hj
          have hj_ne_prev : j ≠ iprev := Finset.ne_of_mem_erase hj
          have hj_ne_i : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          have hτj : τ j = j := Equiv.swap_apply_of_ne_of_ne hj_ne_i hj_ne_prev
          cases hpj : p j with
          | zero => simp [Phi]
          | succ m =>
            simp only [Phi, map_mul, SPoly_rename τ, map_pow, map_add, MvPolynomial.rename_X, hτj]
        rw [hprod_sym]
        ring
      · have hval : (iprev : ℕ) = i.1 - 1 := rfl
        rw [hval]
        omega
  -- Combine filtered sum with full Fin 8 sum (for p i = 0, Ico is empty)
  have hmain_eq :
      (∑ i ∈ Finset.univ.filter (fun i : Fin 8 => 1 ≤ p i),
        altCoeff p (∑ q ∈ Finset.range (p i), X i ^ (p i - q) * PPoly (Function.update p i q))) =
      ∑ i : Fin 8, ∑ q ∈ Finset.Ico (lowerBound p i) (p i),
        altCoeff (Function.update p i q) (PPoly (Function.update p i q)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 8 => 1 ≤ p i)]
    have hzero_rhs :
        (∑ i ∈ Finset.univ.filter (fun i : Fin 8 => ¬ 1 ≤ p i),
          ∑ q ∈ Finset.Ico (lowerBound p i) (p i),
            altCoeff (Function.update p i q) (PPoly (Function.update p i q))) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hpi0 : p i = 0 := by
        have := (Finset.mem_filter.mp hi).2
        omega
      simp [hpi0]
    rw [hzero_rhs, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hpi : 1 ≤ p i := (Finset.mem_filter.mp hi).2
    have hlb_le : lowerBound p i ≤ p i := by
      unfold lowerBound
      split_ifs with h0
      · exact hp (show (⟨i.1 - 1, by omega⟩ : Fin 8) ≤ i by simp [Fin.le_def])
      · omega
    have hrange_split :
        (∑ q ∈ Finset.range (p i), X i ^ (p i - q) * PPoly (Function.update p i q)) =
          (∑ q ∈ Finset.range (lowerBound p i), X i ^ (p i - q) * PPoly (Function.update p i q)) +
          ∑ q ∈ Finset.Ico (lowerBound p i) (p i), X i ^ (p i - q) * PPoly (Function.update p i q) := by
      rw [← Finset.sum_union]
      · congr 1
        ext q
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      · rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [Finset.mem_range, Finset.mem_Ico] at hq1 hq2
        omega
    rw [hrange_split, altCoeff_add, htail_vanish i hpi, zero_add, altCoeff_sum]
    apply Finset.sum_congr rfl
    intro q hq
    exact hshift_term i q (Finset.mem_Ico.mp hq).2
  exact hmain_eq

/-! ### Part 4: Path Counting Recurrence and Equality with `altCoeff` -/

private def IsPathFrom (p : Fin 8 → ℕ) (L : List (Fin 8 → ℕ)) : Prop :=
  L.head? = some p ∧ L.getLast? = some (fun _ => 0) ∧
    L.IsChain OMA.S_oeis_a227599.Step ∧ ∀ x ∈ L, Monotone x

private def PathsFrom (p : Fin 8 → ℕ) : Set (List (Fin 8 → ℕ)) :=
  {L | IsPathFrom p L}

private lemma monotone_update_of_mem_Ico {p : Fin 8 → ℕ} (hp : Monotone p)
    {i : Fin 8} {q : ℕ} (hq : q ∈ Finset.Ico (lowerBound p i) (p i)) :
    Monotone (Function.update p i q) := by
  have hlo : lowerBound p i ≤ q := (Finset.mem_Ico.mp hq).1
  have hhi : q < p i := (Finset.mem_Ico.mp hq).2
  intro a b hab
  by_cases ha : a = i
  · subst ha
    by_cases hb : b = a
    · subst hb; simp
    · rw [Function.update_self, Function.update_of_ne hb]
      exact le_trans hhi.le (hp hab)
  · rw [Function.update_of_ne ha]
    by_cases hb : b = i
    · subst hb
      rw [Function.update_self]
      have hai : a.1 < b.1 := lt_of_le_of_ne hab (fun h => ha (Fin.ext h))
      have hb0 : 0 < b.1 := by omega
      have hlo' : p ⟨b.1 - 1, by omega⟩ ≤ q := by simpa [lowerBound, hb0] using hlo
      have hale : a ≤ ⟨b.1 - 1, by omega⟩ := by simp [Fin.le_def]; omega
      exact le_trans (hp hale) hlo'
    · rw [Function.update_of_ne hb]
      exact hp hab

private lemma pathsFrom_zero :
    PathsFrom (fun _ => 0) = {[(fun _ => 0)]} := by
  ext L
  simp only [PathsFrom, Set.mem_ofPred_eq, IsPathFrom, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hhead, _, hchain, _⟩
    cases L with
    | nil => simp at hhead
    | cons x t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst x
      cases t with
      | nil => rfl
      | cons y t' =>
        simp only [List.isChain_cons_cons] at hchain
        rcases hchain.1 with ⟨i, hi, _⟩
        simp only at hi
        omega
  · rintro rfl
    refine ⟨rfl, rfl, List.IsChain.singleton _, ?_⟩
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact monotone_const

private lemma pathsFrom_eq_biUnion (p : Fin 8 → ℕ) (hp : Monotone p) (hpnz : p ≠ fun _ => 0) :
    PathsFrom p =
      ⋃ i : Fin 8, ⋃ q ∈ Finset.Ico (lowerBound p i) (p i),
        (List.cons p) '' PathsFrom (Function.update p i q) := by
  ext L
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · intro hL
    rcases hL with ⟨hhead, hlast, hchain, hmono⟩
    cases L with
    | nil => simp at hhead
    | cons x t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst x
      cases t with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        exact (hpnz hlast).elim
      | cons r t' =>
        simp only [List.isChain_cons_cons] at hchain
        rcases hchain.1 with ⟨i, hri, hreq⟩
        have hr_eq : r = Function.update p i (r i) := by
          ext j
          by_cases hj : j = i
          · subst hj; simp
          · rw [Function.update_of_ne hj]; exact hreq j hj
        have hrmono : Monotone r := hmono r (by simp)
        have hlo : lowerBound p i ≤ r i := by
          unfold lowerBound
          split_ifs with hi0
          · let iprev : Fin 8 := ⟨i.1 - 1, by omega⟩
            have hne : iprev ≠ i := by intro h; have := congrArg Fin.val h; simp [iprev] at this; omega
            have h1 := hrmono (show iprev ≤ i by simp [iprev, Fin.le_def])
            rwa [hreq iprev hne] at h1
          · exact Nat.zero_le _
        refine ⟨i, r i, Finset.mem_Ico.mpr ⟨hlo, hri⟩, r :: t', ?_, rfl⟩
        refine ⟨congrArg Option.some hr_eq, ?_, hchain.2, ?_⟩
        · simpa [List.getLast?_cons_cons] using hlast
        · intro y hy
          exact hmono y (List.mem_cons_of_mem p hy)
  · rintro ⟨i, q, hq, t, ht, rfl⟩
    rcases ht with ⟨hthead, htlast, htchain, htmono⟩
    cases t with
    | nil => simp at hthead
    | cons r t' =>
      simp only [List.head?_cons, Option.some.injEq] at hthead
      subst hthead
      refine ⟨rfl, ?_, ?_, ?_⟩
      · simpa [List.getLast?_cons_cons] using htlast
      · simp only [List.isChain_cons_cons]
        refine ⟨⟨i, ?_, ?_⟩, htchain⟩
        · simp only [Function.update_self]
          exact (Finset.mem_Ico.mp hq).2
        · intro j hj
          exact Function.update_of_ne hj _ _
      · intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hp
        · exact htmono y (by simp [hy])

private lemma pathsFrom_finite_and_eq_altCoeff :
    ∀ s : ℕ, ∀ p : Fin 8 → ℕ, (∑ i : Fin 8, p i) = s → Monotone p →
      (PathsFrom p).Finite ∧ ((PathsFrom p).ncard : ℤ) = altCoeff p (PPoly p) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro p hs hp
    by_cases hpnz : p = fun _ => 0
    · subst hpnz
      rw [pathsFrom_zero, altCoeff_PPoly_zero]
      exact ⟨Set.finite_singleton _, by simp⟩
    · let S_idx : Finset (Σ i : Fin 8, ℕ) :=
        Finset.univ.sigma (fun i => Finset.Ico (lowerBound p i) (p i))
      have hsub : ∀ u ∈ S_idx,
          (PathsFrom (Function.update p u.1 u.2)).Finite ∧
          ((PathsFrom (Function.update p u.1 u.2)).ncard : ℤ) =
            altCoeff (Function.update p u.1 u.2) (PPoly (Function.update p u.1 u.2)) := by
        intro u hu
        have hu_mem : u.2 ∈ Finset.Ico (lowerBound p u.1) (p u.1) := (Finset.mem_sigma.mp hu).2
        have hu_lt : u.2 < p u.1 := (Finset.mem_Ico.mp hu_mem).2
        have hsum_lt : (∑ j : Fin 8, Function.update p u.1 u.2 j) < s := by
          rw [← hs]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u.1),
              ← Finset.add_sum_erase Finset.univ p (Finset.mem_univ u.1)]
          rw [Function.update_self]
          have her : ∑ j ∈ Finset.univ.erase u.1, Function.update p u.1 u.2 j =
              ∑ j ∈ Finset.univ.erase u.1, p j := by
            apply Finset.sum_congr rfl
            intro j hj
            exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
          rw [her]
          omega
        exact ih _ hsum_lt (Function.update p u.1 u.2) rfl (monotone_update_of_mem_Ico hp hu_mem)
      have hunion : PathsFrom p =
          ⋃ u ∈ S_idx, (List.cons p) '' PathsFrom (Function.update p u.1 u.2) := by
        rw [pathsFrom_eq_biUnion p hp hpnz]
        ext L
        simp [S_idx]
      have hfin_each : ∀ u ∈ S_idx,
          ((List.cons p) '' PathsFrom (Function.update p u.1 u.2)).Finite := fun u hu =>
        (hsub u hu).1.image _
      have hfin : (PathsFrom p).Finite := by
        rw [hunion]
        exact S_idx.finite_toSet.biUnion hfin_each
      have hdisj : Set.PairwiseDisjoint (↑S_idx : Set (Σ i : Fin 8, ℕ))
          (fun u => (List.cons p) '' PathsFrom (Function.update p u.1 u.2)) := by
        intro u hu v hv huv
        rw [Function.onFun, Set.disjoint_left]
        rintro L ⟨t1, ht1, rfl⟩ ⟨t2, ht2, heq⟩
        have ht12 : t1 = t2 := ((List.cons.inj heq).2).symm
        subst ht12
        have hhead1 : t1.head? = some (Function.update p u.1 u.2) := ht1.1
        have hhead2 : t1.head? = some (Function.update p v.1 v.2) := ht2.1
        rw [hhead1] at hhead2
        have hupd : Function.update p u.1 u.2 = Function.update p v.1 v.2 :=
          Option.some.inj hhead2
        have hu_lt : u.2 < p u.1 := (Finset.mem_Ico.mp (Finset.mem_sigma.mp hu).2).2
        by_cases h1 : u.1 = v.1
        · cases u with | mk ui uq =>
          cases v with | mk vi vq =>
          simp only at h1
          subst h1
          have h2 := congrFun hupd ui
          simp only [Function.update_self] at h2
          subst h2
          exact huv rfl
        · have h2 := congrFun hupd u.1
          simp only [Function.update_self, Function.update_of_ne h1] at h2
          omega
      have hncard : (PathsFrom p).ncard =
          ∑ u ∈ S_idx, (PathsFrom (Function.update p u.1 u.2)).ncard := by
        rw [hunion]
        have hbi_gen : ∀ (T : Finset (Σ i : Fin 8, ℕ)),
            (∀ u ∈ T, ((List.cons p) '' PathsFrom (Function.update p u.1 u.2)).Finite) →
            Set.PairwiseDisjoint (↑T : Set (Σ i : Fin 8, ℕ))
              (fun u => (List.cons p) '' PathsFrom (Function.update p u.1 u.2)) →
            (⋃ u ∈ T, (List.cons p) '' PathsFrom (Function.update p u.1 u.2)).ncard =
              ∑ u ∈ T, ((List.cons p) '' PathsFrom (Function.update p u.1 u.2)).ncard := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _ _; simp
          | insert u s hu ih_s =>
            intro hfin_ins hdisj_ins
            have hdisj_s : Set.PairwiseDisjoint (↑s : Set (Σ i : Fin 8, ℕ))
                (fun v => (List.cons p) '' PathsFrom (Function.update p v.1 v.2)) :=
              hdisj_ins.subset (fun x hx => Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
            have hfin_s : ∀ v ∈ s,
                ((List.cons p) '' PathsFrom (Function.update p v.1 v.2)).Finite :=
              fun v hv => hfin_ins v (Finset.mem_insert_of_mem hv)
            have hdisj_u : Disjoint
                ((List.cons p) '' PathsFrom (Function.update p u.1 u.2))
                (⋃ v ∈ s, (List.cons p) '' PathsFrom (Function.update p v.1 v.2)) := by
              rw [Set.disjoint_iUnion_right]
              intro v
              rw [Set.disjoint_iUnion_right]
              intro hv
              exact hdisj_ins (Finset.mem_coe.mpr (Finset.mem_insert_self u s))
                (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hv)) (fun h => hu (h ▸ hv))
            have hsplit : (⋃ v ∈ insert u s, (List.cons p) '' PathsFrom (Function.update p v.1 v.2)) =
                ((List.cons p) '' PathsFrom (Function.update p u.1 u.2)) ∪
                  ⋃ v ∈ s, (List.cons p) '' PathsFrom (Function.update p v.1 v.2) := by
              ext L
              simp
            rw [hsplit, Set.ncard_union_eq hdisj_u (hfin_ins u (Finset.mem_insert_self u s))
              (s.finite_toSet.biUnion hfin_s), Finset.sum_insert hu]
            congr 1
            exact ih_s hfin_s hdisj_s
        rw [hbi_gen S_idx hfin_each hdisj]
        apply Finset.sum_congr rfl
        intro u _
        exact Set.ncard_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
      refine ⟨hfin, ?_⟩
      rw [hncard, Nat.cast_sum, altCoeff_PPoly_recurrence p hp hpnz]
      dsimp only [S_idx]
      rw [Finset.sum_sigma']
      apply Finset.sum_congr rfl
      intro u hu
      exact (hsub u hu).2

/-! ### Part 5: Multinomial Coefficient and Rectangular Hook-Length Formula -/

private lemma descPochhammer_monic_and_deg (k : ℕ) :
    (descPochhammer ℝ k).Monic ∧ (descPochhammer ℝ k).natDegree = k := by
  induction k with
  | zero => simp [descPochhammer]
  | succ k ih =>
    rw [descPochhammer_succ_right, show (k : Polynomial ℝ) = Polynomial.C (k : ℝ) by simp]
    have hlin_mon : (Polynomial.X - Polynomial.C (k : ℝ)).Monic := Polynomial.monic_X_sub_C _
    have hlin_deg : (Polynomial.X - Polynomial.C (k : ℝ)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C _
    refine ⟨ih.1.mul hlin_mon, ?_⟩
    rw [Polynomial.natDegree_mul ih.1.ne_zero hlin_mon.ne_zero, ih.2, hlin_deg]

private lemma coeff_SPoly_pow (m : ℕ) (d : Fin 8 →₀ ℕ) :
    (SPoly ^ m).coeff d = if (∑ i : Fin 8, d i) = m then (Nat.multinomial Finset.univ d : ℤ) else 0 := by
  unfold SPoly
  rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun i : Fin 8 => (X i : MvPolynomial (Fin 8) ℤ)) m]
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ k ∈ Finset.univ.piAntidiag m,
      MvPolynomial.coeff d ((Nat.multinomial Finset.univ k : MvPolynomial (Fin 8) ℤ) *
        ∏ i : Fin 8, (X i : MvPolynomial (Fin 8) ℤ) ^ k i) =
      if k = (d : Fin 8 → ℕ) then (Nat.multinomial Finset.univ k : ℤ) else 0 := by
    intro k _
    have hmono : (∏ i : Fin 8, (X i : MvPolynomial (Fin 8) ℤ) ^ k i) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k) (1 : ℤ) := by
      have hprod_gen : ∀ (s : Finset (Fin 8)),
          (∏ i ∈ s, (X i : MvPolynomial (Fin 8) ℤ) ^ k i) =
            MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i (k i)) (1 : ℤ) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul, one_mul]
      rw [hprod_gen Finset.univ]
      apply congrArg (fun m => MvPolynomial.monomial m (1 : ℤ))
      ext j
      simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [hmono, show (Nat.multinomial Finset.univ k : MvPolynomial (Fin 8) ℤ) =
          MvPolynomial.C (Nat.multinomial Finset.univ k : ℤ) by simp,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    have hiff : Finsupp.equivFunOnFinite.symm k = d ↔ k = (d : Fin 8 → ℕ) := by
      constructor
      · intro h; ext j; simpa using congrArg (fun f => f j) h
      · intro h; ext j; simpa using congrFun h j
    rw [if_congr hiff rfl rfl]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_ite_eq']
  by_cases hsum : (∑ i : Fin 8, d i) = m
  · rw [if_pos hsum, if_pos]
    rw [Finset.mem_piAntidiag]
    exact ⟨hsum, fun _ _ => Finset.mem_univ _⟩
  · rw [if_neg hsum, if_neg]
    intro hmem
    rw [Finset.mem_piAntidiag] at hmem
    exact hsum hmem.1

private lemma hook_formula_altCoeff (n : ℕ) :
    (((8 * n).factorial : ℝ) * (∏ j ∈ Finset.range 8, (j.factorial : ℝ))) /
      (∏ j ∈ Finset.range 8, ((n + j).factorial : ℝ)) =
      (altCoeff (fun _ => n) (SPoly ^ (8 * n)) : ℝ) := by
  have hden_ne : (∏ j ∈ Finset.range 8, ((n + j).factorial : ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_iff hden_ne]
  have hprod_fin : (∏ j ∈ Finset.range 8, ((n + j).factorial : ℝ)) =
      ∏ i : Fin 8, ((n + i.1).factorial : ℝ) := by
    rw [Fin.prod_univ_eq_prod_range (fun j => ((n + j).factorial : ℝ)) 8]
  rw [hprod_fin]
  have hterm : ∀ π : Equiv.Perm (Fin 8),
      (coeffInt (SPoly ^ (8 * n)) (fun i => (n : ℤ) + (i : ℤ) - (π i : ℤ)) : ℝ) *
        (∏ i : Fin 8, ((n + i.1).factorial : ℝ)) =
      ((8 * n).factorial : ℝ) *
        ∏ i : Fin 8, (((n + i.1).descFactorial (π i).1 : ℕ) : ℝ) := by
    intro π
    unfold coeffInt
    by_cases hnn : ∀ i : Fin 8, 0 ≤ (n : ℤ) + (i : ℤ) - (π i : ℤ)
    · rw [if_pos hnn]
      let d : Fin 8 →₀ ℕ := Finsupp.equivFunOnFinite.symm
        (fun i => ((n : ℤ) + (i : ℤ) - (π i : ℤ)).toNat)
      have hdi : ∀ i : Fin 8, d i = n + i.1 - (π i).1 := by
        intro i
        have hi := hnn i
        change ((n : ℤ) + (i : ℤ) - (π i : ℤ)).toNat = n + i.1 - (π i).1
        omega
      have hle : ∀ i : Fin 8, (π i).1 ≤ n + i.1 := by
        intro i
        have hi := hnn i
        omega
      have hsum : ∑ i : Fin 8, d i = 8 * n := by
        have hsum_z : ∑ i : Fin 8, (d i : ℤ) = 8 * (n : ℤ) := by
          have h1 : ∀ i : Fin 8, (d i : ℤ) = (n : ℤ) + (i : ℤ) - (π i : ℤ) := by
            intro i; rw [hdi i]; have := hle i; omega
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hπ := Equiv.sum_comp π (fun i : Fin 8 => (i : ℤ))
          omega
        exact_mod_cast hsum_z
      rw [coeff_SPoly_pow (8 * n) d, if_pos hsum]
      have hmult : (∏ i : Fin 8, (d i).factorial) * Nat.multinomial Finset.univ d =
          (8 * n).factorial := by
        rw [← hsum]
        exact Nat.multinomial_spec Finset.univ d
      have hdesc : ∀ i : Fin 8,
          (d i).factorial * (n + i.1).descFactorial (π i).1 = (n + i.1).factorial := by
        intro i
        rw [hdi i]
        have := Nat.factorial_mul_descFactorial (hle i)
        simpa [Nat.mul_comm] using this
      have hprod_desc : (∏ i : Fin 8, (d i).factorial) *
          (∏ i : Fin 8, (n + i.1).descFactorial (π i).1) =
          ∏ i : Fin 8, (n + i.1).factorial := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun i _ => hdesc i)
      have hnat : Nat.multinomial Finset.univ d * (∏ i : Fin 8, (n + i.1).factorial) =
          (8 * n).factorial * (∏ i : Fin 8, (n + i.1).descFactorial (π i).1) := by
        have hpos : 0 < ∏ i : Fin 8, (d i).factorial :=
          Finset.prod_pos (fun i _ => Nat.factorial_pos _)
        apply Nat.eq_of_mul_eq_mul_left hpos
        calc
          (∏ i : Fin 8, (d i).factorial) *
              (Nat.multinomial Finset.univ d * ∏ i : Fin 8, (n + i.1).factorial)
            = ((∏ i : Fin 8, (d i).factorial) * Nat.multinomial Finset.univ d) *
                ∏ i : Fin 8, (n + i.1).factorial := by ring
          _ = (8 * n).factorial * ((∏ i : Fin 8, (d i).factorial) *
                ∏ i : Fin 8, (n + i.1).descFactorial (π i).1) := by rw [hmult, hprod_desc]
          _ = (∏ i : Fin 8, (d i).factorial) *
                ((8 * n).factorial * ∏ i : Fin 8, (n + i.1).descFactorial (π i).1) := by ring
      have hcast := congrArg (fun k : ℕ => (k : ℝ)) hnat
      simpa [Nat.cast_mul, Nat.cast_prod] using hcast
    · rw [if_neg hnn]
      simp only [Int.cast_zero, zero_mul]
      push Not at hnn
      obtain ⟨i0, hi0⟩ := hnn
      have hlt : n + i0.1 < (π i0).1 := by omega
      have hzero : (n + i0.1).descFactorial (π i0).1 = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      symm
      apply mul_eq_zero_of_right
      exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hzero])
  have halt_mul : (altCoeff (fun _ => n) (SPoly ^ (8 * n)) : ℝ) *
      (∏ i : Fin 8, ((n + i.1).factorial : ℝ)) =
      ((8 * n).factorial : ℝ) *
        (Matrix.of (fun (i j : Fin 8) => (((n + i.1).descFactorial j.1 : ℕ) : ℝ))).det := by
    unfold altCoeff
    rw [Int.cast_sum, Finset.sum_mul, ← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    simp only [Int.cast_mul, Matrix.transpose_apply, Matrix.of_apply]
    rw [mul_assoc, hterm π]
    ring
  rw [halt_mul]
  congr 1
  have hdet_eq :
      (Matrix.of (fun (i j : Fin 8) => (((n + i.1).descFactorial j.1 : ℕ) : ℝ))).det =
        (Matrix.vandermonde (fun i : Fin 8 => ((n + i.1 : ℕ) : ℝ))).det := by
    symm
    have hv := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
      (fun i : Fin 8 => ((n + i.1 : ℕ) : ℝ))
      (fun j : Fin 8 => descPochhammer ℝ j.1)
      (fun j => (descPochhammer_monic_and_deg j.1).2)
      (fun j => (descPochhammer_monic_and_deg j.1).1)
    rw [hv]
    congr 1
    ext i j
    exact descPochhammer_eval_eq_descFactorial ℝ (n + i.1) j.1
  rw [hdet_eq, Matrix.det_vandermonde]
  have hsub : ∀ i : Fin 8,
      (∏ j ∈ Finset.Ioi i, (((n + j.1 : ℕ) : ℝ) - ((n + i.1 : ℕ) : ℝ))) =
        (((∏ j ∈ Finset.Ioi i, (j.1 - i.1) : ℕ)) : ℝ) := by
    intro i
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro j hj
    have hlt : i < j := Finset.mem_Ioi.mp hj
    rw [Nat.cast_sub (Fin.le_def.mp hlt.le)]
    push_cast
    ring
  simp_rw [hsub]
  rw [← Nat.cast_prod, ← Nat.cast_prod]
  exact_mod_cast (by decide :
    (∏ j ∈ Finset.range 8, j.factorial) = ∏ i : Fin 8, ∏ j ∈ Finset.Ioi i, (j.1 - i.1))

/-! ### Part 7: Assembly of `OMA.solution` -/

private lemma F_true_hom (n : ℕ) (hn : 0 < n) :
    ∀ α ∈ (SPoly ^ 8 * ∏ i : Fin 8, (SPoly + X i) ^ (n - 1)).support,
      ∑ i : Fin 8, α i = 8 * n := by
  have hS : SPoly.IsHomogeneous 1 := by
    unfold SPoly
    exact MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 (fun i _ => MvPolynomial.isHomogeneous_X ℤ i)
  have hSX : ∀ i : Fin 8, (SPoly + X i).IsHomogeneous 1 := fun i =>
    hS.add (MvPolynomial.isHomogeneous_X ℤ i)
  have hprod : (∏ i : Fin 8, (SPoly + X i) ^ (n - 1)).IsHomogeneous (∑ _i : Fin 8, (n - 1)) :=
    MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ => n - 1) (fun i _ => by
      simpa using (hSX i).pow (n - 1))
  have htot : (SPoly ^ 8 * ∏ i : Fin 8, (SPoly + X i) ^ (n - 1)).IsHomogeneous (8 * n) := by
    have h1 := (hS.pow 8).mul hprod
    have hdeg : 1 * 8 + ∑ _i : Fin 8, (n - 1) = 8 * n := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    rwa [hdeg] at h1
  intro α hα
  have := htot (MvPolynomial.mem_support_iff.mp hα)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this

private lemma F_true_sym (n : ℕ) (τ : Equiv.Perm (Fin 8)) :
    MvPolynomial.rename τ (SPoly ^ 8 * ∏ i : Fin 8, (SPoly + X i) ^ (n - 1)) =
      SPoly ^ 8 * ∏ i : Fin 8, (SPoly + X i) ^ (n - 1) := by
  rw [map_mul, map_pow, SPoly_rename τ, map_prod]
  congr 1
  simp_rw [map_pow, map_add, SPoly_rename τ, MvPolynomial.rename_X]
  exact Equiv.prod_comp τ (fun i : Fin 8 => (SPoly + X i) ^ (n - 1))

private lemma F_false_hom (n : ℕ) :
    ∀ α ∈ (SPoly ^ (8 * n)).support, ∑ i : Fin 8, α i = 8 * n := by
  have hS : SPoly.IsHomogeneous 1 := by
    unfold SPoly
    exact MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 (fun i _ => MvPolynomial.isHomogeneous_X ℤ i)
  have htot : (SPoly ^ (8 * n)).IsHomogeneous (8 * n) := by
    simpa using hS.pow (8 * n)
  intro α hα
  have := htot (MvPolynomial.mem_support_iff.mp hα)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this

private lemma F_false_sym (n : ℕ) (τ : Equiv.Perm (Fin 8)) :
    MvPolynomial.rename τ (SPoly ^ (8 * n)) = SPoly ^ (8 * n) := by
  rw [map_pow, SPoly_rename τ]

private lemma PPoly_const (n : ℕ) (hn : 0 < n) :
    PPoly (fun _ => n) = SPoly ^ 8 * ∏ i : Fin 8, (SPoly + X i) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold PPoly
  simp only [Phi, Nat.succ_sub_one, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private lemma eval_SPoly (x : Fin 7 → ℝ) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (z7 x) SPoly = ∑ i : Fin 8, z7 x i := by
  simp [SPoly]

end OMA_A227599_H1

theorem OMA.solution : OMA.R_oeis_a227599_R1.H1 := by
  intro n hn
  dsimp only
  have hZ_ne : ∀ x : Fin 7 → ℝ, OMA_A227599_H1.Z7 x ≠ 0 := fun x =>
    Finset.prod_ne_zero_iff.mpr (fun i _ => OMA_A227599_H1.z7_ne_zero x i)
  constructor
  · -- Part 1: (a n : ℝ) = 8^8 * 9^(8*(n-1)) * I n true
    have ha_eq : (OMA.S_oeis_a227599.a n : ℝ) =
        (OMA_A227599_H1.altCoeff (fun _ => n)
          (OMA_A227599_H1.SPoly ^ 8 * ∏ i : Fin 8, (OMA_A227599_H1.SPoly + X i) ^ (n - 1)) : ℝ) := by
      have hpath := (OMA_A227599_H1.pathsFrom_finite_and_eq_altCoeff
        (∑ _i : Fin 8, n) (fun _ => n) rfl monotone_const).2
      rw [OMA_A227599_H1.PPoly_const n hn] at hpath
      have hcast := congrArg (fun k : ℤ => (k : ℝ)) hpath
      have hset : OMA_A227599_H1.PathsFrom (fun _ => n) =
          {L : List (Fin 8 → ℕ) | OMA.S_oeis_a227599.IsPath n L} := rfl
      rw [hset] at hcast
      simpa [OMA.S_oeis_a227599.a] using hcast
    rw [ha_eq]
    rw [← OMA_A227599_H1.weyl_integral_bridge n _ (OMA_A227599_H1.F_true_hom n hn)
        (OMA_A227599_H1.F_true_sym n)]
    have hscale : ∀ x : Fin 7 → ℝ,
        OMA_A227599_H1.W7 x *
          (MvPolynomial.eval₂ (Int.castRingHom ℂ) (OMA_A227599_H1.z7 x)
            (OMA_A227599_H1.SPoly ^ 8 * ∏ i : Fin 8, (OMA_A227599_H1.SPoly + X i) ^ (n - 1)) /
            (OMA_A227599_H1.Z7 x) ^ n).re =
        (8 : ℝ) ^ 8 * (9 : ℝ) ^ (8 * (n - 1)) *
          (OMA_A227599_H1.W7 x *
            (((∑ i : Fin 8, OMA_A227599_H1.z7 x i) / 8) ^ 8 / OMA_A227599_H1.Z7 x *
              ((∏ i : Fin 8, ((∑ j : Fin 8, OMA_A227599_H1.z7 x j) + OMA_A227599_H1.z7 x i) / 9) /
                OMA_A227599_H1.Z7 x) ^ (n - 1)).re) := by
      intro x
      have heval :
          MvPolynomial.eval₂ (Int.castRingHom ℂ) (OMA_A227599_H1.z7 x)
            (OMA_A227599_H1.SPoly ^ 8 * ∏ i : Fin 8, (OMA_A227599_H1.SPoly + X i) ^ (n - 1)) /
            (OMA_A227599_H1.Z7 x) ^ n =
          (((8 : ℝ) ^ 8 * (9 : ℝ) ^ (8 * (n - 1)) : ℝ) : ℂ) *
            (((∑ i : Fin 8, OMA_A227599_H1.z7 x i) / 8) ^ 8 / OMA_A227599_H1.Z7 x *
              ((∏ i : Fin 8, ((∑ j : Fin 8, OMA_A227599_H1.z7 x j) + OMA_A227599_H1.z7 x i) / 9) /
                OMA_A227599_H1.Z7 x) ^ (n - 1)) := by
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, OMA_A227599_H1.eval_SPoly,
          MvPolynomial.eval₂_prod]
        simp_rw [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_add, OMA_A227599_H1.eval_SPoly,
          MvPolynomial.eval₂_X]
        rw [div_pow, div_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, div_pow, ← pow_mul, Finset.prod_pow]
        have hn1 : 1 + (n - 1) = n := by omega
        have hZp : OMA_A227599_H1.Z7 x * (OMA_A227599_H1.Z7 x) ^ (n - 1) =
            (OMA_A227599_H1.Z7 x) ^ n := by
          rw [← pow_succ', show n - 1 + 1 = n by omega]
        push_cast
        have h7 : (8 : ℂ) ≠ 0 := by norm_num
        have h8 : (9 : ℂ) ≠ 0 := by norm_num
        have hZx : OMA_A227599_H1.Z7 x ≠ 0 := hZ_ne x
        field_simp [h7, h8, hZx]
        rw [mul_assoc, hZp]
      rw [heval, Complex.re_ofReal_mul]
      ring
    simp_rw [hscale, MeasureTheory.integral_const_mul]
    rw [mul_div_assoc]
    rfl
  · -- Part 2: hook formula = 8^(8*n) * I n false
    rw [OMA_A227599_H1.hook_formula_altCoeff n]
    rw [← OMA_A227599_H1.weyl_integral_bridge n _ (OMA_A227599_H1.F_false_hom n)
        (OMA_A227599_H1.F_false_sym n)]
    have hscale : ∀ x : Fin 7 → ℝ,
        OMA_A227599_H1.W7 x *
          (MvPolynomial.eval₂ (Int.castRingHom ℂ) (OMA_A227599_H1.z7 x)
            (OMA_A227599_H1.SPoly ^ (8 * n)) / (OMA_A227599_H1.Z7 x) ^ n).re =
        (8 : ℝ) ^ (8 * n) *
          (OMA_A227599_H1.W7 x *
            (((∑ i : Fin 8, OMA_A227599_H1.z7 x i) / 8) ^ 8 / OMA_A227599_H1.Z7 x *
              (((∑ i : Fin 8, OMA_A227599_H1.z7 x i) / 8) ^ 8 / OMA_A227599_H1.Z7 x) ^ (n - 1)).re) := by
      intro x
      have heval :
          MvPolynomial.eval₂ (Int.castRingHom ℂ) (OMA_A227599_H1.z7 x)
            (OMA_A227599_H1.SPoly ^ (8 * n)) / (OMA_A227599_H1.Z7 x) ^ n =
          (((8 : ℝ) ^ (8 * n) : ℝ) : ℂ) *
            (((∑ i : Fin 8, OMA_A227599_H1.z7 x i) / 8) ^ 8 / OMA_A227599_H1.Z7 x *
              (((∑ i : Fin 8, OMA_A227599_H1.z7 x i) / 8) ^ 8 / OMA_A227599_H1.Z7 x) ^ (n - 1)) := by
        rw [MvPolynomial.eval₂_pow, OMA_A227599_H1.eval_SPoly]
        have hpow_comb :
            (((∑ i : Fin 8, OMA_A227599_H1.z7 x i) / 8) ^ 8 / OMA_A227599_H1.Z7 x) *
            (((∑ i : Fin 8, OMA_A227599_H1.z7 x i) / 8) ^ 8 / OMA_A227599_H1.Z7 x) ^ (n - 1) =
            (((∑ i : Fin 8, OMA_A227599_H1.z7 x i) / 8) ^ 8 / OMA_A227599_H1.Z7 x) ^ n := by
          rw [← pow_succ', show n - 1 + 1 = n by omega]
        rw [hpow_comb, div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul]
        push_cast
        have h7 : (8 : ℂ) ≠ 0 := by norm_num
        have hZx : OMA_A227599_H1.Z7 x ≠ 0 := hZ_ne x
        field_simp [h7, hZx]
      rw [heval, Complex.re_ofReal_mul]
      ring
    simp_rw [hscale, MeasureTheory.integral_const_mul]
    rw [mul_div_assoc]
    rfl
