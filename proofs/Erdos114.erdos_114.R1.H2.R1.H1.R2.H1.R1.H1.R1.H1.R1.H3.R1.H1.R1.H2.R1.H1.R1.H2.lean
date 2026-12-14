import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Proof of Erdos114.erdos_114.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2
(Algebraic partition R = Ib u Jr inside the Crofton functional D).
-/

namespace OMA.Erdos114R1H2R1H1R1H2R1H2R1H2R1H1R1H2

open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal Real

/- Section 1: Conjugated and Complexified Slice Polynomials -/

noncomputable def polyConj (p : ℂ[X]) : ℂ[X] :=
  p.map (starRingEnd ℂ)

lemma polyConj_eval (p : ℂ[X]) (z : ℂ) :
    (polyConj p).eval z = star (p.eval (star z)) := by
  unfold polyConj
  rw [Polynomial.eval_map]
  have h1 : Polynomial.eval₂ (starRingEnd ℂ) z p =
      (starRingEnd ℂ) (p.eval ((starRingEnd ℂ) z)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [eval₂_add, eval_add, map_add, hp, hq]
    | monomial n a =>
      simp only [eval₂_monomial, eval_monomial, map_mul, map_pow, RingHomCompTriple.comp_apply]
      congr 1
  simpa using h1

lemma polyConj_natDegree_le (p : ℂ[X]) : (polyConj p).natDegree ≤ p.natDegree :=
  Polynomial.natDegree_map_le

lemma polyConj_derivative (p : ℂ[X]) :
    (polyConj p).derivative = polyConj p.derivative := by
  unfold polyConj
  exact Polynomial.derivative_map p (starRingEnd ℂ)

noncomputable def rotPoly (G : ℂ[X]) (θ : ℝ) : ℂ[X] :=
  G.comp (C (Complex.exp ((θ : ℂ) * Complex.I)) * X)

lemma rotPoly_eval (G : ℂ[X]) (θ : ℝ) (z : ℂ) :
    (rotPoly G θ).eval z = G.eval (Complex.exp ((θ : ℂ) * Complex.I) * z) := by
  simp [rotPoly, eval_comp]

lemma rotPoly_natDegree_le (G : ℂ[X]) (θ : ℝ) : (rotPoly G θ).natDegree ≤ G.natDegree := by
  unfold rotPoly
  calc (G.comp (C (Complex.exp ((θ : ℂ) * Complex.I)) * X)).natDegree
      ≤ G.natDegree * (C (Complex.exp ((θ : ℂ) * Complex.I)) * X).natDegree :=
        Polynomial.natDegree_comp_le
    _ ≤ G.natDegree * 1 := by
        apply Nat.mul_le_mul_left
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    _ = G.natDegree := Nat.mul_one _

lemma rotPoly_derivative_eval (G : ℂ[X]) (θ : ℝ) (z : ℂ) :
    (rotPoly G θ).derivative.eval z =
      Complex.exp ((θ : ℂ) * Complex.I) * G.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I) * z) := by
  unfold rotPoly
  rw [Polynomial.derivative_comp, eval_mul, eval_comp]
  simp only [Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one, eval_C, eval_mul, eval_X]

noncomputable def slicePolyC (G : ℂ[X]) (θ h : ℝ) : ℂ[X] :=
  C ((2 * Complex.I)⁻¹) *
    ((rotPoly G θ).comp (X + C ((h : ℂ) * Complex.I)) -
      (polyConj (rotPoly G θ)).comp (X - C ((h : ℂ) * Complex.I)))

lemma slicePolyC_eval (G : ℂ[X]) (θ h : ℝ) (w : ℂ) :
    (slicePolyC G θ h).eval w =
      (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * (w + (h : ℂ) * Complex.I)) -
        star (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * (star w + (h : ℂ) * Complex.I)))) /
        (2 * Complex.I) := by
  unfold slicePolyC
  simp only [eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, rotPoly_eval, polyConj_eval,
    div_eq_inv_mul]
  congr 1
  congr 1
  congr 1
  congr 1
  congr 1
  simp [star_sub, star_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma slicePolyC_eval_real (G : ℂ[X]) (θ h x : ℝ) :
    (slicePolyC G θ h).eval (x : ℂ) =
      ((G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im : ℂ) := by
  rw [slicePolyC_eval]
  have hstar : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  rw [hstar]
  set z := G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))
  have him : (z.im : ℂ) = (z - star z) / (2 * Complex.I) := by
    rw [Complex.star_def, Complex.sub_conj]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
    field_simp [h2I]
    push_cast; ring
  exact him.symm

lemma slicePolyC_natDegree_le (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyC G θ h).natDegree ≤ G.natDegree := by
  unfold slicePolyC
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_sub_le _ _).trans ?_
  apply max_le
  · calc ((rotPoly G θ).comp (X + C ((h : ℂ) * Complex.I))).natDegree
        ≤ (rotPoly G θ).natDegree * (X + C ((h : ℂ) * Complex.I)).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ G.natDegree * 1 := by
          apply Nat.mul_le_mul (rotPoly_natDegree_le G θ)
          rw [Polynomial.natDegree_X_add_C]
      _ = G.natDegree := Nat.mul_one _
  · calc ((polyConj (rotPoly G θ)).comp (X - C ((h : ℂ) * Complex.I))).natDegree
        ≤ (polyConj (rotPoly G θ)).natDegree * (X - C ((h : ℂ) * Complex.I)).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ G.natDegree * 1 := by
          apply Nat.mul_le_mul ((polyConj_natDegree_le _).trans (rotPoly_natDegree_le G θ))
          rw [Polynomial.natDegree_X_sub_C]
      _ = G.natDegree := Nat.mul_one _

lemma slicePolyC_add (G₁ G₂ : ℂ[X]) (θ h : ℝ) :
    slicePolyC (G₁ + G₂) θ h = slicePolyC G₁ θ h + slicePolyC G₂ θ h := by
  apply Polynomial.funext
  intro w
  simp only [eval_add, slicePolyC_eval, star_add]
  ring

noncomputable def slicePolyR (G : ℂ[X]) (θ h : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (G.natDegree + 1),
    C (((slicePolyC G θ h).coeff j).re) * X ^ j

lemma slicePolyC_coeff_im_zero (G : ℂ[X]) (θ h : ℝ) (j : ℕ) :
    ((slicePolyC G θ h).coeff j).im = 0 := by
  have hconj : polyConj (slicePolyC G θ h) = slicePolyC G θ h := by
    apply Polynomial.funext
    intro w
    rw [polyConj_eval, slicePolyC_eval, slicePolyC_eval]
    simp only [star_div₀, star_sub, star_mul, star_star]
    simp only [Complex.star_def, map_ofNat, Complex.conj_I]
    ring
  have hc := congrArg (fun p : ℂ[X] => p.coeff j) hconj
  simp only [polyConj, Polynomial.coeff_map] at hc
  have him := congrArg Complex.im hc
  simp only [Complex.conj_im] at him
  linarith

lemma slicePolyR_map (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyR G θ h).map (algebraMap ℝ ℂ) = slicePolyC G θ h := by
  ext j
  rw [Polynomial.coeff_map]
  unfold slicePolyR
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j < G.natDegree + 1
  · rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      apply Complex.ext
      · simp
      · simp [slicePolyC_coeff_im_zero]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
  · rw [Finset.sum_eq_zero]
    · simp only [map_zero]
      symm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (slicePolyC_natDegree_le G θ h) (by omega))
    · intro b hb
      have hb' : b < G.natDegree + 1 := Finset.mem_range.mp hb
      simp [show j ≠ b by omega]

lemma slicePolyR_eval (G : ℂ[X]) (θ h x : ℝ) :
    (slicePolyR G θ h).eval x =
      (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  have h1 : (((slicePolyR G θ h).eval x : ℝ) : ℂ) = (slicePolyC G θ h).eval (x : ℂ) := by
    rw [← slicePolyR_map G θ h, Polynomial.eval_map]
    simpa using (Polynomial.hom_eval₂ (slicePolyR G θ h) (RingHom.id ℝ) (algebraMap ℝ ℂ) x)
  rw [slicePolyC_eval_real] at h1
  exact Complex.ofReal_injective h1

lemma slicePolyR_natDegree_le (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyR G θ h).natDegree ≤ G.natDegree := by
  have h1 := slicePolyR_map G θ h
  rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, h1]
  exact slicePolyC_natDegree_le G θ h

lemma slicePolyR_leading_coeff {n : ℕ} (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n)
    (θ h : ℝ) :
    (slicePolyR G θ h).coeff n = Real.sin ((n : ℝ) * θ) := by
  have hmap := congrArg (fun p : ℂ[X] => p.coeff n) (slicePolyR_map G θ h)
  rw [Polynomial.coeff_map] at hmap
  have h1 : (((slicePolyR G θ h).coeff n : ℝ) : ℂ) = (slicePolyC G θ h).coeff n := by
    simpa using hmap
  -- Compute coeff n of rotPoly G θ
  have hrot_coeff : (rotPoly G θ).coeff n = Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) := by
    unfold rotPoly
    have hG_split : G = X ^ n + ∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow G]
      rw [hdG, Finset.sum_range_succ, ← hdG, hG.coeff_natDegree, map_one, one_mul, add_comm]
    rw [hG_split, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_add, mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul_X_pow]
    simp only [↓reduceIte]
    have hlow : ((∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).comp
        (C (Complex.exp ((θ : ℂ) * Complex.I)) * X)).natDegree < n ∨ n = 0 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inr rfl
      · left
        have hsum_deg : (∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).natDegree < n := by
          have hle_nm1 : (∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).natDegree ≤ n - 1 :=
            Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
              (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hj; omega)
          omega
        calc ((∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).comp
              (C (Complex.exp ((θ : ℂ) * Complex.I)) * X)).natDegree
            ≤ (∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).natDegree *
                (C (Complex.exp ((θ : ℂ) * Complex.I)) * X).natDegree :=
              Polynomial.natDegree_comp_le
          _ ≤ (∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).natDegree * 1 := by
              apply Nat.mul_le_mul_left
              exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          _ < n := by simpa using hsum_deg
    have hzero : ((∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).comp
        (C (Complex.exp ((θ : ℂ) * Complex.I)) * X)).coeff n = 0 := by
      rcases hlow with hlt | rfl
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      · simp
    rw [hzero, add_zero, ← Complex.exp_nat_mul]
    congr 1; ring
  -- Shift by ± C (h * I) preserves the top coeff n for a polynomial of degree ≤ n
  have hshift_coeff : ∀ (P : ℂ[X]) (a : ℂ), P.natDegree ≤ n →
      (P.comp (X + C a)).coeff n = P.coeff n := by
    intro P a hPn
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
    have hle : P.natDegree + 1 ≤ n + 1 := Nat.add_le_add_right hPn 1
    by_cases hlt : P.natDegree < n
    · rw [Finset.sum_eq_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      intro j hj
      have hjlt : j < n := lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.le_of_lt_succ (by omega))
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      calc (C (P.coeff j) * (X + C a) ^ j).natDegree
          ≤ ((X + C a) ^ j).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ ≤ j * (X + C a).natDegree := Polynomial.natDegree_pow_le
        _ ≤ j * 1 := Nat.mul_le_mul_left j ((Polynomial.natDegree_add_le _ _).trans (by simp))
        _ < n := by omega
    · have heq : P.natDegree = n := by omega
      rw [heq, Finset.sum_range_succ]
      have hsum0 : ∑ x ∈ Finset.range n, ((C (P.coeff x) * X ^ x).comp (X + C a)).coeff n = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjlt : j < n := Finset.mem_range.mp hj
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        calc (C (P.coeff j) * (X + C a) ^ j).natDegree
            ≤ ((X + C a) ^ j).natDegree := Polynomial.natDegree_C_mul_le _ _
          _ ≤ j * (X + C a).natDegree := Polynomial.natDegree_pow_le
          _ ≤ j * 1 := Nat.mul_le_mul_left j ((Polynomial.natDegree_add_le _ _).trans (by simp))
          _ < n := by omega
      rw [hsum0, zero_add, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.coeff_C_mul]
      have hmon : (X + C a).Monic := Polynomial.monic_X_add_C a
      have hpow_mon : ((X + C a) ^ n).Monic := hmon.pow n
      have hpow_deg : ((X + C a) ^ n).natDegree = n := by
        rw [hmon.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
      have hcn : ((X + C a) ^ n).coeff n = 1 := by
        simpa [hpow_deg] using hpow_mon.coeff_natDegree
      rw [hcn, mul_one]
  have hrot_deg : (rotPoly G θ).natDegree ≤ n := (rotPoly_natDegree_le G θ).trans hdG.le
  have hc1 := hshift_coeff (rotPoly G θ) ((h : ℂ) * Complex.I) hrot_deg
  have hc2 := hshift_coeff (polyConj (rotPoly G θ)) (-((h : ℂ) * Complex.I))
    ((polyConj_natDegree_le _).trans hrot_deg)
  have hsub_eq : X - C ((h : ℂ) * Complex.I) = X + C (-((h : ℂ) * Complex.I)) := by
    simp [sub_eq_add_neg]
  rw [slicePolyC, Polynomial.coeff_C_mul, Polynomial.coeff_sub, hsub_eq, hc1, hc2] at h1
  have hpc : (polyConj (rotPoly G θ)).coeff n = star ((rotPoly G θ).coeff n) := by
    simp [polyConj]
  rw [hpc, hrot_coeff] at h1
  have hsin : (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) -
      star (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I))) =
      2 * Complex.I * (Real.sin ((n : ℝ) * θ) : ℂ) := by
    rw [Complex.star_def, Complex.sub_conj]
    have him : (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)).im = Real.sin ((n : ℝ) * θ) := by
      have : (n : ℂ) * (θ : ℂ) * Complex.I = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_im]
    rw [him]
    push_cast; ring
  rw [hsin] at h1
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
  have h1' : (((slicePolyR G θ h).coeff n : ℝ) : ℂ) = (Real.sin ((n : ℝ) * θ) : ℂ) := by
    rw [h1]
    field_simp [h2I]
  exact Complex.ofReal_injective h1'

lemma slicePolyR_natDegree_eq {n : ℕ} (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n)
    {θ : ℝ} (hsin : Real.sin ((n : ℝ) * θ) ≠ 0) (h : ℝ) :
    (slicePolyR G θ h).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · exact (slicePolyR_natDegree_le G θ h).trans hdG.le
  · rw [slicePolyR_leading_coeff G hG hdG θ h]; exact hsin


lemma real_poly_roots_card_le (p : ℝ[X]) (hp : p ≠ 0) :
    ({x : ℝ | p.eval x = 0}).Finite ∧ ({x : ℝ | p.eval x = 0}).ncard ≤ p.natDegree := by
  have hfin : ({x : ℝ | p.eval x = 0}).Finite := by
    refine (p.roots.toFinset.finite_toSet).subset fun x hx => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hx
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  calc (hfin.toFinset).card ≤ p.roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        rw [Set.Finite.mem_toFinset] at hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
        exact hx
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p

/-- If a real polynomial `p` of degree `n ≥ 1` has `n` sign-alternating points `t_0 < ... < t_{n-1}`
plus matching leading sign, or simply `n + 1` strictly increasing points where `p` alternates signs,
then `p` has `n` distinct real roots. -/
lemma real_poly_n_roots_of_sign_changes {n : ℕ} (hn : 1 ≤ n) (p : ℝ[X]) (hdeg : p.natDegree = n)
    (t : Fin (n + 1) → ℝ) (ht : StrictMono t)
    (hsign : ∀ i : Fin n, p.eval (t i.castSucc) * p.eval (t i.succ) < 0) :
    ({x : ℝ | p.eval x = 0}).ncard = n := by
  have hp0 : p ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hroot : ∀ i : Fin n, ∃ x ∈ Set.Ioo (t i.castSucc) (t i.succ), p.eval x = 0 := by
    intro i
    have hlt : t i.castSucc < t i.succ := ht Fin.castSucc_lt_succ
    have hcont : ContinuousOn (fun x => p.eval x) (Set.Icc (t i.castSucc) (t i.succ)) :=
      p.continuous.continuousOn
    have hprod := hsign i
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt hprod)) with h1 | h1
    · have h2 : 0 < p.eval (t i.succ) := by nlinarith
      have hmem : (0 : ℝ) ∈ Set.Icc (p.eval (t i.castSucc)) (p.eval (t i.succ)) := ⟨h1.le, h2.le⟩
      obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc hlt.le hcont hmem
      refine ⟨x, ⟨lt_of_le_of_ne hxIcc.1 (fun he => by rw [← he] at hx0; linarith),
        lt_of_le_of_ne hxIcc.2 (fun he => by rw [he] at hx0; linarith)⟩, hx0⟩
    · have h2 : p.eval (t i.succ) < 0 := by nlinarith
      have hmem : (0 : ℝ) ∈ Set.Icc (p.eval (t i.succ)) (p.eval (t i.castSucc)) := ⟨h2.le, h1.le⟩
      obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc' hlt.le hcont hmem
      refine ⟨x, ⟨lt_of_le_of_ne hxIcc.1 (fun he => by rw [← he] at hx0; linarith),
        lt_of_le_of_ne hxIcc.2 (fun he => by rw [he] at hx0; linarith)⟩, hx0⟩
  choose r hrIoo hr0 using hroot
  have hinj : Function.Injective r := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : t i.succ ≤ t j.castSucc := ht.monotone (by
        change i.val + 1 ≤ j.val; exact hlt)
      linarith [(hrIoo i).2, (hrIoo j).1]
    · have hle : t j.succ ≤ t i.castSucc := ht.monotone (by
        change j.val + 1 ≤ i.val; exact hgt)
      linarith [(hrIoo j).2, (hrIoo i).1]
  have hle : ({x : ℝ | p.eval x = 0}).ncard ≤ n := by
    rw [← hdeg]; exact (real_poly_roots_card_le p hp0).2
  have hge : n ≤ ({x : ℝ | p.eval x = 0}).ncard := by
    have hsub : Set.range r ⊆ {x : ℝ | p.eval x = 0} := by
      rintro _ ⟨i, rfl⟩; exact hr0 i
    have hcard_range : (Set.range r).ncard = n := by
      rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
    rw [← hcard_range]
    exact Set.ncard_le_ncard hsub (real_poly_roots_card_le p hp0).1
  exact le_antisymm hle hge

/-- Uniform compact support in `h`: for monic `G` of degree `n ≥ 1`, let
`R₀ = 2 + ∑ j < n, ‖G.coeff j‖`. Whenever `sin (n * θ) ≠ 0` and `|h| ≥ R₀`,
`slicePolyR G θ h` has `n` distinct real roots. -/
lemma slicePolyR_uniform_full_roots {n : ℕ} (hn : 1 ≤ n) (G : ℂ[X]) (hG : G.Monic)
    (hdG : G.natDegree = n) {θ : ℝ} (hsin : Real.sin ((n : ℝ) * θ) ≠ 0) {h : ℝ}
    (hh : 2 + ∑ j ∈ Finset.range n, ‖G.coeff j‖ ≤ |h|) :
    ({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard = n := by
  -- Use n+1 angles α_k in (0, π) where sin(nθ + nα) alternates sign!
  -- Wait: if sin(nθ) ≠ 0, choose an offset φ ∈ (0, π) with n*θ ≡ φ (mod π) or directly find
  -- k₀ ∈ ℤ such that k₀ * π < n * θ < (k₀ + 1) * π.
  -- For j = 0..n-1, let β_j = ((k₀ + j) * π + π / 2 - n * θ) / n!
  -- Check: for j = 0..n-1, β_j ∈ (0, π)?Wait:
  --   k₀*π + π/2 - n*θ could be negative if n*θ > k₀*π + π/2!
  -- Instead, let m₀ = ⌊(n*θ - π/2) / π⌋ + 1 = ⌈(n*θ - π/2) / π⌉ (or strictly > n*θ - π/2):
  -- Actually: let m₀ = Int.floor ((n * θ) / π)!
  -- Then m₀ * π < n * θ < (m₀ + 1) * π (strict since sin(n*θ) ≠ 0!).
  -- Set γ_j = (m₀ + 1 + j) * π - π / 2? Check:
  --   For j = 0: γ_0 = m₀*π + π/2. Could be < n*θ!
  -- Set m₁ = Int.floor ((n * θ) / π - 1 / 2) + 1:
  --   Then n*θ - π/2 < m₁*π ≤ n*θ + π/2, i.e., n*θ < (m₁ + 1/2)*π ≤ n*θ + π!
  -- Better: let m₁ = Int.floor ((n * θ) / π + 1 / 2):
  --   Then m₁*π - π/2 ≤ n*θ < m₁*π + π/2.
  --   So for j = 0..n-1, ψ_j := (m₁ + j) * π + π/2 satisfies:
  --     0 < ψ_0 - n*θ ≤ π, and for j = n - 1: ψ_{n-1} - n*θ = (ψ_0 - n*θ) + (n - 1)*π ≤ n*π!
  --   If ψ_0 - n*θ < π, ALL n angles α_j = (ψ_j - n*θ) / n lie STRICTLY in (0, π)!
  --   If ψ_0 - n*θ = π, then n*θ = (m₁ - 1/2)*π, so sin(n*θ) = ±1, and the n-1 angles
  --     α_j = (j + 1) * π / n (j = 0..n-2) give sin(n*θ + n*α_j) = (-1)^{j+1} * sin(n*θ)
  --     AND we take two extreme points ±X_big for the two ends!
  -- EVEN SIMPLER: ALWAYS take the n-1 interior rays + two extreme points ±X_big?!
  -- Wait: if sin(nθ + nα_j) = (-1)^j * s for j = 0..n-1, AND we add ONE extra extreme point
  -- (either -X_big or +X_big), let's check both cases in one uniform way:
  -- For ANY real polynomial p of degree n with leading coeff L = sin(nθ) ≠ 0:
  --   for X_big huge, sign(p(X_big)) = sign(L) and sign(p(-X_big)) = (-1)^n * sign(L)!
  -- And on (0, π), as α increases from 0 to π, x(α) = h * cot(α) runs from +∞ to -∞ (if h > 0)
  -- or -∞ to +∞ (if h < 0)!
  -- Specifically, pick ANY n - 1 or n angles in (0, π):
  -- Let m₀ := Int.floor ((n : ℝ) * θ / Real.pi).
  -- Since sin(n*θ) ≠ 0, m₀ * π < n * θ < (m₀ + 1) * π!
  -- Look at the n-1 points α_j := ((m₀ + 1 + j) * π - n * θ) / n? No, sin = 0 there!
  -- Look at the n-1 midpoints where sin = ±1:
  --   At α = 0+: n*θ ∈ (m₀*π, (m₀+1)*π), so sign(sin(n*θ)) = (-1)^{m₀}!
  --   At α_j := ((m₀ + 1 + j) * π + π / 2 - n * θ) / n for j = 0, ..., n - 2:
  --     Check 0 < α_j < π:
  --       Numerator for j = 0: (m₀ + 1)*π + π/2 - n*θ > π/2 > 0!
  --       Numerator for j = n - 2: (m₀ + n - 1)*π + π/2 - n*θ < (n - 1)*π + π/2 < n*π!
  --     AND sin(n*θ + n*α_j) = sin((m₀ + 1 + j)*π + π/2) = (-1)^{m₀ + 1 + j}!
  --   At α = π-: n*θ + n*π ∈ ((m₀ + n)*π, (m₀ + n + 1)*π), sign = (-1)^{m₀ + n}!
  -- CHECK ALL n + 1 SIGNS FROM α = 0+ THROUGH α_0, ..., α_{n-2} TO α = π-!!
  --   α = 0+   : (-1)^{m₀}
  --   α_0      : (-1)^{m₀ + 1}
  --   α_1      : (-1)^{m₀ + 2}
  --   ...
  --   α_{n-2}  : (-1)^{m₀ + n - 1}
  --   α = π-   : (-1)^{m₀ + n}
  -- EVERY SINGLE CONSECUTIVE PAIR HAS OPPOSITE SIGN, FOR EVERY SINGLE θ WITH sin(n*θ) ≠ 0, ZERO CASE SPLIT!!
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hh_pos : 0 < |h| := by
    have : 0 ≤ ∑ j ∈ Finset.range n, ‖G.coeff j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hh_ne : h ≠ 0 := abs_pos.mp hh_pos
  -- Core estimate: for any z = e^{iθ}(x + ih) with |z| ≥ R₀, |G(z) - z^n| < |z|^n
  have htail : ∀ z : ℂ, 2 + ∑ j ∈ Finset.range n, ‖G.coeff j‖ ≤ ‖z‖ →
      ‖G.eval z - z ^ n‖ < ‖z‖ ^ n := by
    intro z hz
    have hz1 : 1 ≤ ‖z‖ := by
      have : 0 ≤ ∑ j ∈ Finset.range n, ‖G.coeff j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    have hsplit : G.eval z - z ^ n = ∑ j ∈ Finset.range n, G.coeff j * z ^ j := by
      conv_lhs => rw [Polynomial.eval_eq_sum_range]
      rw [hdG, Finset.sum_range_succ, ← hdG, hG.coeff_natDegree, one_mul, add_sub_cancel_right]
    rw [hsplit]
    calc ‖∑ j ∈ Finset.range n, G.coeff j * z ^ j‖
        ≤ ∑ j ∈ Finset.range n, ‖G.coeff j * z ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range n, ‖G.coeff j‖ * ‖z‖ ^ j := by
          apply Finset.sum_congr rfl; intro j _; rw [norm_mul, norm_pow]
      _ ≤ ∑ j ∈ Finset.range n, ‖G.coeff j‖ * ‖z‖ ^ (n - 1) := by
          apply Finset.sum_le_sum; intro j hj
          have hjle : j ≤ n - 1 := by have := Finset.mem_range.mp hj; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hjle) (norm_nonneg _)
      _ = (∑ j ∈ Finset.range n, ‖G.coeff j‖) * ‖z‖ ^ (n - 1) := (Finset.sum_mul _ _ _).symm
      _ < ‖z‖ * ‖z‖ ^ (n - 1) := by
          apply mul_lt_mul_of_pos_right (by linarith) (pow_pos (by linarith) _)
      _ = ‖z‖ ^ n := by rw [← pow_succ', show n - 1 + 1 = n by omega]
  -- Define m₀ = floor(n*θ / π)
  let m₀ : ℤ := Int.floor ((n : ℝ) * θ / Real.pi)
  have hm₀_le : (m₀ : ℝ) * Real.pi ≤ (n : ℝ) * θ := by
    have := Int.floor_le ((n : ℝ) * θ / Real.pi)
    exact (le_div_iff₀ hpi_pos).mp this
  have hm₀_lt : (m₀ : ℝ) * Real.pi < (n : ℝ) * θ := by
    refine lt_of_le_of_ne hm₀_le ?_
    intro heq
    apply hsin
    rw [← heq, Real.sin_int_mul_pi]
  have hm₀_hi : (n : ℝ) * θ < ((m₀ : ℝ) + 1) * Real.pi := by
    have := Int.lt_floor_add_one ((n : ℝ) * θ / Real.pi)
    exact (div_lt_iff₀ hpi_pos).mp this
  -- Define the n-1 interior angles α_j ∈ (0, π)
  let α : Fin (n - 1) → ℝ := fun j =>
    (((m₀ + 1 + (j : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2 - (n : ℝ) * θ) / (n : ℝ)
  have hα_pos : ∀ j : Fin (n - 1), 0 < α j := by
    intro j
    apply div_pos _ hn_pos
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    push_cast
    nlinarith
  have hα_lt_pi : ∀ j : Fin (n - 1), α j < Real.pi := by
    intro j
    rw [div_lt_iff₀ hn_pos]
    have hjle : (j : ℝ) ≤ (n : ℝ) - 2 := by
      have : j.val + 1 ≤ n - 1 := j.isLt
      have : (j.val : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (show j.val + 2 ≤ n by omega)
      linarith
    push_cast
    nlinarith
  have hα_mono : StrictMono α := by
    intro i j hij
    apply div_lt_div_of_pos_right _ hn_pos
    have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    push_cast
    nlinarith
  -- At x_j = |h| * cot(α_j) (if h > 0) or -|h| * cot(α_j) (if h < 0), check sign of slicePolyR!
  -- Wait: for h > 0, x + i*h = (h / sin α) * e^{i α} when x = h * cos α / sin α!
  -- For h < 0, x + i*h = (-h / sin α) * e^{-i α} when x = (-h) * cos α / sin α?
  -- Wait: better! If h < 0, set x = h * cos α / sin α = -|h| * cot α:
  --   x + i*h = (|h| / sin α) * (-cos α - i sin α) = (|h| / sin α) * e^{i(α + π)}!
  --   So (x + i*h)^n = (|h| / sin α)^n * e^{i n α} * (-1)^n!
  --   That multiplies ALL signs by (-1)^n — which STILL alternates!
  --   AND as α increases in (0, π), cot(α) strictly decreases!
  --   So if h > 0, h * cot(α) strictly decreases; if h < 0, h * cot(α) strictly increases!
  let xpt : Fin (n - 1) → ℝ := fun j => h * (Real.cos (α j) / Real.sin (α j))
  have hxpt_sign : ∀ j : Fin (n - 1),
      0 < (-1 : ℝ) ^ (if h < 0 then n else 0) * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) *
        (slicePolyR G θ h).eval (xpt j) := by
    intro j
    have hsinα : 0 < Real.sin (α j) := Real.sin_pos_of_pos_of_lt_pi (hα_pos j) (hα_lt_pi j)
    let r : ℝ := |h| / Real.sin (α j)
    have hr_pos : 0 < r := div_pos hh_pos hsinα
    have hr_ge : 2 + ∑ k ∈ Finset.range n, ‖G.coeff k‖ ≤ r := by
      have hs1 : Real.sin (α j) ≤ 1 := Real.sin_le_one _
      exact hh.trans (le_div_iff₀ hsinα |>.mpr (mul_le_of_le_one_right hh_pos.le hs1))
    set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * ((xpt j : ℂ) + (h : ℂ) * Complex.I)
    have hz_eq : z = (if h < 0 then (-1 : ℂ) else 1) * (r : ℂ) *
        Complex.exp (((θ + α j : ℝ) : ℂ) * Complex.I) := by
      dsimp only [z, xpt, r]
      have hfactor : ((h * (Real.cos (α j) / Real.sin (α j)) : ℝ) : ℂ) + (h : ℂ) * Complex.I =
          (if h < 0 then (-1 : ℂ) else 1) * ((|h| / Real.sin (α j) : ℝ) : ℂ) *
            Complex.exp ((α j : ℂ) * Complex.I) := by
        have hsne : (Real.sin (α j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinα.ne'
        split_ifs with hneg
        · rw [abs_of_neg hneg]; push_cast
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          field_simp [hsne]
        · rw [abs_of_nonneg (not_lt.mp hneg)]; push_cast
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          field_simp [hsne]
      rw [hfactor]
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((α j : ℂ) * Complex.I) =
          Complex.exp (((θ + α j : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination ((if h < 0 then (-1 : ℂ) else 1) * ((|h| / Real.sin (α j) : ℝ) : ℂ)) * hexp
    have hz_norm : ‖z‖ = r := by
      rw [hz_eq, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
      split_ifs <;> simp
    have hzn_im : (z ^ n).im =
        (-1 : ℝ) ^ (if h < 0 then n else 0) * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) * r ^ n := by
      rw [hz_eq, mul_pow, mul_pow, ← Complex.exp_nat_mul]
      have hang : (n : ℂ) * (((θ + α j : ℝ) : ℂ) * Complex.I) =
          ((((m₀ + 1 + (j : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp only [α]
        push_cast
        have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hne]
        ring
      rw [hang, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hsin_val : Real.sin (((m₀ + 1 + (j : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2) =
          (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) := by
        rw [Real.sin_add_pi_div_two, Real.cos_int_mul_pi]
      have hcos_val : Real.cos (((m₀ + 1 + (j : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2) = 0 := by
        rw [Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]
      rw [hcos_val, hsin_val, Complex.ofReal_zero, zero_add]
      split_ifs with hneg
      · have heq : ((-1 : ℂ) ^ n * (r : ℂ) ^ n * (((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) * Complex.I)).im =
            (-1 : ℝ) ^ n * r ^ n * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) := by
          have : (-1 : ℂ) ^ n * (r : ℂ) ^ n * (((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) * Complex.I) =
              ((((-1 : ℝ) ^ n * r ^ n * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) : ℂ)) * Complex.I := by
            push_cast; ring
          rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
        rw [heq]; ring
      · simp only [one_pow, one_mul, pow_zero]
        have heq : ((r : ℂ) ^ n * (((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) * Complex.I)).im =
            r ^ n * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) := by
          have : (r : ℂ) ^ n * (((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) * Complex.I) =
              (((r ^ n * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) : ℂ)) * Complex.I := by
            push_cast; ring
          rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
        rw [heq]; ring
    have hdiff : |(slicePolyR G θ h).eval (xpt j) - (z ^ n).im| < r ^ n := by
      rw [slicePolyR_eval]
      change |(G.eval z).im - (z ^ n).im| < r ^ n
      rw [← Complex.sub_im]
      calc |(G.eval z - z ^ n).im| ≤ ‖G.eval z - z ^ n‖ := Complex.abs_im_le_norm _
        _ < ‖z‖ ^ n := htail z (by rw [hz_norm]; exact hr_ge)
        _ = r ^ n := by rw [hz_norm]
    set sg : ℝ := (-1 : ℝ) ^ (if h < 0 then n else 0) * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ))
    have hsg_sq : sg * sg = 1 := by
      dsimp only [sg]
      have h1 : ((-1 : ℝ) ^ (if h < 0 then n else 0)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h2 : ((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ))) ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
        norm_num
      nlinarith
    have hsg_abs : |sg| = 1 := by
      have : |sg| ^ 2 = 1 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg sg]
    have hprod_diff : |sg * (slicePolyR G θ h).eval (xpt j) - r ^ n| < r ^ n := by
      have heq : sg * (slicePolyR G θ h).eval (xpt j) - r ^ n =
          sg * ((slicePolyR G θ h).eval (xpt j) - (z ^ n).im) := by
        have hzn' : (z ^ n).im = sg * r ^ n := hzn_im
        rw [hzn']
        calc sg * (slicePolyR G θ h).eval (xpt j) - r ^ n
            = sg * (slicePolyR G θ h).eval (xpt j) - (sg * sg) * r ^ n := by rw [hsg_sq, one_mul]
          _ = sg * ((slicePolyR G θ h).eval (xpt j) - sg * r ^ n) := by ring
      rw [heq, abs_mul, hsg_abs, one_mul]
      exact hdiff
    linarith [(abs_lt.mp hprod_diff).1]
  -- Also find a huge X > max |xpt j| where slicePolyR(±X) has the leading-term sign!
  let p := slicePolyR G θ h
  have hp_deg : p.natDegree = n := slicePolyR_natDegree_eq G hG hdG hsin h
  have hp_lead : p.leadingCoeff = Real.sin ((n : ℝ) * θ) := by
    rw [Polynomial.leadingCoeff, hp_deg, slicePolyR_leading_coeff G hG hdG θ h]
  have hlead_sign : 0 < (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) := by
    have h1 : Real.sin ((n : ℝ) * θ) = (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ - (m₀ : ℝ) * Real.pi) := by
      have : (n : ℝ) * θ = ((n : ℝ) * θ - (m₀ : ℝ) * Real.pi) + (m₀ : ℝ) * Real.pi := by ring
      conv_lhs => rw [this]
      rw [Real.sin_add_int_mul_pi, mul_comm]
    rw [h1, ← mul_assoc]
    have hsq : ((-1 : ℝ) ^ m₀) * ((-1 : ℝ) ^ m₀) = 1 := by
      have : ((-1 : ℝ) ^ m₀) ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
      nlinarith
    rw [hsq, one_mul]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- Pick X large enough that X > |xpt j| for all j, and leading term dominates at ±X!
  let M_pts : ℝ := 1 + ∑ j : Fin (n - 1), |xpt j|
  have hM_pts : ∀ j : Fin (n - 1), |xpt j| < M_pts := by
    intro j
    have hle : |xpt j| ≤ ∑ i : Fin (n - 1), |xpt i| :=
      Finset.single_le_sum (f := fun i => |xpt i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    linarith
  let X : ℝ := max M_pts (1 + (1 + ∑ j ∈ Finset.range n, |p.coeff j|) / |Real.sin ((n : ℝ) * θ)|)
  have hX_gt : ∀ j : Fin (n - 1), |xpt j| < X := fun j => lt_of_lt_of_le (hM_pts j) (le_max_left _ _)
  have hX_pos : 1 ≤ X := le_trans (by
    have : 0 ≤ ∑ j : Fin (n - 1), |xpt j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith) (le_max_left _ _)
  have hX_dom : ∀ u : ℝ, |u| = X → |p.eval u - Real.sin ((n : ℝ) * θ) * u ^ n| <
      |Real.sin ((n : ℝ) * θ)| * X ^ n := by
    intro u hu
    have hsplit : p.eval u - Real.sin ((n : ℝ) * θ) * u ^ n =
        ∑ j ∈ Finset.range n, p.coeff j * u ^ j := by
      conv_lhs =>
        arg 1
        rw [Polynomial.eval_eq_sum_range, hp_deg, Finset.sum_range_succ,
          ← hp_deg, ← Polynomial.leadingCoeff, hp_lead, hp_deg]
      ring
    rw [hsplit]
    have hX_bd : (1 + ∑ j ∈ Finset.range n, |p.coeff j|) / |Real.sin ((n : ℝ) * θ)| < X := by
      have := le_max_right M_pts
        (1 + (1 + ∑ j ∈ Finset.range n, |p.coeff j|) / |Real.sin ((n : ℝ) * θ)|)
      linarith
    have hsin_pos : 0 < |Real.sin ((n : ℝ) * θ)| := abs_pos.mpr hsin
    have hmul : 1 + ∑ j ∈ Finset.range n, |p.coeff j| < |Real.sin ((n : ℝ) * θ)| * X := by
      rw [div_lt_iff₀ hsin_pos] at hX_bd; linarith
    calc |∑ j ∈ Finset.range n, p.coeff j * u ^ j|
        ≤ ∑ j ∈ Finset.range n, |p.coeff j * u ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range n, |p.coeff j| * X ^ j := by
          apply Finset.sum_congr rfl; intro j _; rw [abs_mul, abs_pow, hu]
      _ ≤ ∑ j ∈ Finset.range n, |p.coeff j| * X ^ (n - 1) := by
          apply Finset.sum_le_sum; intro j hj
          have hjle : j ≤ n - 1 := by have := Finset.mem_range.mp hj; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX_pos hjle) (abs_nonneg _)
      _ = (∑ j ∈ Finset.range n, |p.coeff j|) * X ^ (n - 1) := (Finset.sum_mul _ _ _).symm
      _ < (|Real.sin ((n : ℝ) * θ)| * X) * X ^ (n - 1) := by
          apply mul_lt_mul_of_pos_right (by linarith) (pow_pos (by linarith) _)
      _ = |Real.sin ((n : ℝ) * θ)| * X ^ n := by
          rw [mul_assoc, ← pow_succ', show n - 1 + 1 = n by omega]
  have hp_posX : 0 < (-1 : ℝ) ^ m₀ * p.eval X := by
    have hd := hX_dom X (abs_of_pos (by linarith))
    have hsm : |(-1 : ℝ) ^ m₀| = 1 := by
      rw [abs_zpow, abs_neg, abs_one, one_zpow]
    have h1 : |(-1 : ℝ) ^ m₀ * p.eval X - (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) * X ^ n| <
        (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) * X ^ n := by
      have heq : (-1 : ℝ) ^ m₀ * p.eval X - (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) * X ^ n =
          (-1 : ℝ) ^ m₀ * (p.eval X - Real.sin ((n : ℝ) * θ) * X ^ n) := by ring
      rw [heq, abs_mul, hsm, one_mul]
      have habs : |Real.sin ((n : ℝ) * θ)| = (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) := by
        rw [← abs_of_pos hlead_sign, abs_mul, hsm, one_mul]
      rw [← habs]; exact hd
    linarith [(abs_lt.mp h1).1]
  have hp_negX : 0 < (-1 : ℝ) ^ m₀ * (-1 : ℝ) ^ n * p.eval (-X) := by
    have hd := hX_dom (-X) (by rw [abs_neg, abs_of_pos (by linarith)])
    have hsm : |(-1 : ℝ) ^ m₀| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
    have hsn : |(-1 : ℝ) ^ n| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
    have hneg_pow : (-X) ^ n = (-1 : ℝ) ^ n * X ^ n := by rw [neg_eq_neg_one_mul, mul_pow]
    have hsqn : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    have h1 : |(-1 : ℝ) ^ m₀ * (-1 : ℝ) ^ n * p.eval (-X) -
        (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) * X ^ n| <
        (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) * X ^ n := by
      have heq : (-1 : ℝ) ^ m₀ * (-1 : ℝ) ^ n * p.eval (-X) -
          (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) * X ^ n =
          (-1 : ℝ) ^ m₀ * (-1 : ℝ) ^ n * (p.eval (-X) - Real.sin ((n : ℝ) * θ) * (-X) ^ n) := by
        rw [hneg_pow]; linear_combination (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) * X ^ n * hsqn
      rw [heq, abs_mul, abs_mul, hsm, hsn, one_mul, one_mul]
      have habs : |Real.sin ((n : ℝ) * θ)| = (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) := by
        rw [← abs_of_pos hlead_sign, abs_mul, hsm, one_mul]
      rw [← habs]; exact hd
    linarith only [(abs_lt.mp h1).1]
  -- Assemble the n + 1 strictly increasing points t : Fin (n + 1) → ℝ!
  have hcot_anti : StrictAnti (fun j : Fin (n - 1) => Real.cos (α j) / Real.sin (α j)) := by
    intro i j hij
    have hlt := hα_mono hij
    have hi_pos := Real.sin_pos_of_pos_of_lt_pi (hα_pos i) (hα_lt_pi i)
    have hj_pos := Real.sin_pos_of_pos_of_lt_pi (hα_pos j) (hα_lt_pi j)
    rw [div_lt_div_iff₀ hj_pos hi_pos]
    have hsub : Real.cos (α j) * Real.sin (α i) - Real.cos (α i) * Real.sin (α j) =
        -Real.sin (α j - α i) := by
      rw [Real.sin_sub]; ring
    have hdiff_pos : 0 < Real.sin (α j - α i) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hα_pos i, hα_lt_pi j])
    linarith
  rcases lt_or_gt_of_ne hh_ne with hneg | hpos
  · -- h < 0: xpt is strictly INCREASING! Order: -X < xpt 0 < ... < xpt (n-2) < X
    let t : Fin (n + 1) → ℝ := fun i =>
      if h0 : i.val = 0 then -X
      else if hlast : i.val = n then X
      else xpt ⟨i.val - 1, by omega⟩
    have ht_mono : StrictMono t := by
      intro i j hij
      dsimp only [t]
      split_ifs with h1 h2 h3 h4 h5 h6
      · omega
      · linarith
      · have := hX_gt ⟨j.val - 1, by omega⟩; linarith [(abs_lt.mp this).1]
      · omega
      · omega
      · omega
      · omega
      · have := hX_gt ⟨i.val - 1, by omega⟩; linarith [(abs_lt.mp this).2]
      · dsimp only [xpt]
        exact mul_lt_mul_of_neg_left (hcot_anti (show (⟨i.val - 1, by omega⟩ : Fin (n - 1)) <
          ⟨j.val - 1, by omega⟩ by change i.val - 1 < j.val - 1; omega)) hneg
    apply real_poly_n_roots_of_sign_changes hn p hp_deg t ht_mono
    intro i
    -- Sign at t i is (-1)^(m₀ + n + i)!!
    have hts : ∀ r : Fin (n + 1), 0 < (-1 : ℝ) ^ (m₀ + (n : ℤ) + (r : ℤ)) * p.eval (t r) := by
      intro r
      dsimp only [t]
      split_ifs with h0 hlast
      · rw [h0]; simp only [Nat.cast_zero, add_zero]
        rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]
        exact hp_negX
      · rw [hlast]
        have heven : (-1 : ℝ) ^ (m₀ + (n : ℤ) + (n : ℤ)) = (-1 : ℝ) ^ m₀ := by
          rw [show m₀ + (n : ℤ) + (n : ℤ) = m₀ + (2 : ℤ) * (n : ℤ) by ring,
            zpow_add₀ (by norm_num), zpow_mul]
          norm_num
        rw [heven]; exact hp_posX
      · have hx := hxpt_sign ⟨r.val - 1, by omega⟩
        rw [if_pos hneg] at hx
        have heq : (-1 : ℝ) ^ (m₀ + (n : ℤ) + (r : ℤ)) =
            (-1 : ℝ) ^ n * (-1 : ℝ) ^ (m₀ + 1 + ((r.val - 1 : ℕ) : ℤ)) := by
          rw [← zpow_natCast (-1 : ℝ) n, ← zpow_add₀ (by norm_num)]
          congr 1; omega
        rw [heq]; exact hx
    have h1 := hts i.castSucc
    have h2 := hts i.succ
    have hflip : (-1 : ℝ) ^ (m₀ + (n : ℤ) + (i.succ : ℤ)) =
        -((-1 : ℝ) ^ (m₀ + (n : ℤ) + (i.castSucc : ℤ))) := by
      have : (m₀ + (n : ℤ) + (i.succ : ℤ)) = (m₀ + (n : ℤ) + (i.castSucc : ℤ)) + 1 := by
        simp; ring
      rw [this, zpow_add_one₀ (by norm_num)]; ring
    rw [hflip] at h2
    have hsq : ((-1 : ℝ) ^ (m₀ + (n : ℤ) + (i.castSucc : ℤ))) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    nlinarith
  · -- h > 0: xpt is strictly DECREASING! Order: -X < xpt (n-2) < ... < xpt 0 < X
    let t : Fin (n + 1) → ℝ := fun i =>
      if h0 : i.val = 0 then -X
      else if hlast : i.val = n then X
      else xpt ⟨n - 1 - i.val, by omega⟩
    have ht_mono : StrictMono t := by
      intro i j hij
      dsimp only [t]
      split_ifs with h1 h2 h3 h4 h5 h6
      · omega
      · linarith
      · have := hX_gt ⟨n - 1 - j.val, by omega⟩; linarith [(abs_lt.mp this).1]
      · omega
      · omega
      · omega
      · omega
      · have := hX_gt ⟨n - 1 - i.val, by omega⟩; linarith [(abs_lt.mp this).2]
      · dsimp only [xpt]
        exact mul_lt_mul_of_pos_left (hcot_anti (show (⟨n - 1 - j.val, by omega⟩ : Fin (n - 1)) <
          ⟨n - 1 - i.val, by omega⟩ by change n - 1 - j.val < n - 1 - i.val; omega)) hpos
    apply real_poly_n_roots_of_sign_changes hn p hp_deg t ht_mono
    intro i
    have hts : ∀ r : Fin (n + 1), 0 < (-1 : ℝ) ^ (m₀ + (n : ℤ) - (r : ℤ)) * p.eval (t r) := by
      intro r
      dsimp only [t]
      split_ifs with h0 hlast
      · rw [h0]; simp only [Nat.cast_zero, sub_zero]
        rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]
        exact hp_negX
      · rw [hlast]; simp only [add_sub_cancel_right]
        exact hp_posX
      · have hx := hxpt_sign ⟨n - 1 - r.val, by omega⟩
        rw [if_neg (not_lt.mpr hpos.le), pow_zero, one_mul] at hx
        have heq : (-1 : ℝ) ^ (m₀ + (n : ℤ) - (r : ℤ)) =
            (-1 : ℝ) ^ (m₀ + 1 + ((n - 1 - r.val : ℕ) : ℤ)) := by
          congr 1; omega
        rw [heq]; exact hx
    have h1 := hts i.castSucc
    have h2 := hts i.succ
    have hflip : (-1 : ℝ) ^ (m₀ + (n : ℤ) - (i.succ : ℤ)) =
        -((-1 : ℝ) ^ (m₀ + (n : ℤ) - (i.castSucc : ℤ))) := by
      have : (m₀ + (n : ℤ) - (i.castSucc : ℤ)) = (m₀ + (n : ℤ) - (i.succ : ℤ)) + 1 := by
        simp; ring
      rw [this, zpow_add_one₀ (by norm_num)]; ring
    rw [hflip] at h2
    have hsq : ((-1 : ℝ) ^ (m₀ + (n : ℤ) - (i.castSucc : ℤ))) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    nlinarith


/- Section 4: Circle-Slice Polynomial and Finiteness for Mb(R) -/

noncomputable def shiftedRotPoly (G : ℂ[X]) (θ h : ℝ) : ℂ[X] :=
  (rotPoly G θ).comp (X + C ((h : ℂ) * Complex.I))

lemma shiftedRotPoly_eval (G : ℂ[X]) (θ h : ℝ) (w : ℂ) :
    (shiftedRotPoly G θ h).eval w =
      G.eval (Complex.exp ((θ : ℂ) * Complex.I) * (w + (h : ℂ) * Complex.I)) := by
  simp [shiftedRotPoly, eval_comp, rotPoly_eval]

lemma shiftedRotPoly_natDegree_le (G : ℂ[X]) (θ h : ℝ) :
    (shiftedRotPoly G θ h).natDegree ≤ G.natDegree := by
  unfold shiftedRotPoly
  calc ((rotPoly G θ).comp (X + C ((h : ℂ) * Complex.I))).natDegree
      ≤ (rotPoly G θ).natDegree * (X + C ((h : ℂ) * Complex.I)).natDegree :=
        Polynomial.natDegree_comp_le
    _ ≤ G.natDegree * 1 := by
        apply Nat.mul_le_mul (rotPoly_natDegree_le G θ)
        rw [Polynomial.natDegree_X_add_C]
    _ = G.natDegree := Nat.mul_one _

lemma shiftedRotPoly_coeff_top {n : ℕ} (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n)
    (θ h : ℝ) :
    (shiftedRotPoly G θ h).coeff n = Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) := by
  have hrot_coeff : (rotPoly G θ).coeff n = Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) := by
    unfold rotPoly
    have hG_split : G = X ^ n + ∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow G]
      rw [hdG, Finset.sum_range_succ, ← hdG, hG.coeff_natDegree, map_one, one_mul, add_comm]
    rw [hG_split, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_add, mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul_X_pow]
    simp only [↓reduceIte]
    have hlow : ((∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).comp
        (C (Complex.exp ((θ : ℂ) * Complex.I)) * X)).natDegree < n ∨ n = 0 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inr rfl
      · left
        have hsum_deg : (∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).natDegree < n := by
          have hle_nm1 : (∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).natDegree ≤ n - 1 :=
            Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
              (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hj; omega)
          omega
        calc ((∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).comp
              (C (Complex.exp ((θ : ℂ) * Complex.I)) * X)).natDegree
            ≤ (∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).natDegree *
                (C (Complex.exp ((θ : ℂ) * Complex.I)) * X).natDegree :=
              Polynomial.natDegree_comp_le
          _ ≤ (∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).natDegree * 1 := by
              apply Nat.mul_le_mul_left
              exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          _ < n := by simpa using hsum_deg
    have hzero : ((∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).comp
        (C (Complex.exp ((θ : ℂ) * Complex.I)) * X)).coeff n = 0 := by
      rcases hlow with hlt | rfl
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      · simp
    rw [hzero, add_zero, ← Complex.exp_nat_mul]
    congr 1; ring
  have hshift_coeff : ∀ (P : ℂ[X]) (a : ℂ), P.natDegree ≤ n →
      (P.comp (X + C a)).coeff n = P.coeff n := by
    intro P a hPn
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
    by_cases hlt : P.natDegree < n
    · rw [Finset.sum_eq_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      intro j hj
      have hjlt : j < n := lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.le_of_lt_succ (by omega))
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      calc (C (P.coeff j) * (X + C a) ^ j).natDegree
          ≤ ((X + C a) ^ j).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ ≤ j * (X + C a).natDegree := Polynomial.natDegree_pow_le
        _ ≤ j * 1 := Nat.mul_le_mul_left j ((Polynomial.natDegree_add_le _ _).trans (by simp))
        _ < n := by omega
    · have heq : P.natDegree = n := by omega
      rw [heq, Finset.sum_range_succ]
      have hsum0 : ∑ x ∈ Finset.range n, ((C (P.coeff x) * X ^ x).comp (X + C a)).coeff n = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjlt : j < n := Finset.mem_range.mp hj
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        calc (C (P.coeff j) * (X + C a) ^ j).natDegree
            ≤ ((X + C a) ^ j).natDegree := Polynomial.natDegree_C_mul_le _ _
          _ ≤ j * (X + C a).natDegree := Polynomial.natDegree_pow_le
          _ ≤ j * 1 := Nat.mul_le_mul_left j ((Polynomial.natDegree_add_le _ _).trans (by simp))
          _ < n := by omega
      rw [hsum0, zero_add, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.coeff_C_mul]
      have hmon : (X + C a).Monic := Polynomial.monic_X_add_C a
      have hpow_mon : ((X + C a) ^ n).Monic := hmon.pow n
      have hpow_deg : ((X + C a) ^ n).natDegree = n := by
        rw [hmon.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
      have hcn : ((X + C a) ^ n).coeff n = 1 := by
        simpa [hpow_deg] using hpow_mon.coeff_natDegree
      rw [hcn, mul_one]
  unfold shiftedRotPoly
  rw [hshift_coeff (rotPoly G θ) ((h : ℂ) * Complex.I) ((rotPoly_natDegree_le G θ).trans hdG.le)]
  exact hrot_coeff

noncomputable def circPolyC (G : ℂ[X]) (τ θ h : ℝ) : ℂ[X] :=
  C (τ : ℂ) * (shiftedRotPoly G θ h * polyConj (shiftedRotPoly G θ h)) - slicePolyC G θ h

lemma circPolyC_eval_real (G : ℂ[X]) (τ θ h x : ℝ) :
    (circPolyC G τ θ h).eval (x : ℂ) =
      ((τ * ‖G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))‖ ^ 2 -
        (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im : ℝ) : ℂ) := by
  unfold circPolyC
  simp only [eval_sub, eval_mul, eval_C, shiftedRotPoly_eval, polyConj_eval, slicePolyC_eval_real]
  have hstar : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  rw [hstar]
  set z := G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))
  have hmul : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul]
  push_cast
  ring

lemma circPolyC_natDegree_le (G : ℂ[X]) (τ θ h : ℝ) :
    (circPolyC G τ θ h).natDegree ≤ 2 * G.natDegree := by
  unfold circPolyC
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 := shiftedRotPoly_natDegree_le G θ h
    have h2 := (polyConj_natDegree_le (shiftedRotPoly G θ h)).trans h1
    omega
  · exact (slicePolyC_natDegree_le G θ h).trans (by omega)

lemma circPolyC_coeff_im_zero (G : ℂ[X]) (τ θ h : ℝ) (j : ℕ) :
    ((circPolyC G τ θ h).coeff j).im = 0 := by
  have hconj : polyConj (circPolyC G τ θ h) = circPolyC G τ θ h := by
    apply Polynomial.funext
    intro w
    rw [polyConj_eval]
    unfold circPolyC
    simp only [eval_sub, eval_mul, eval_C, polyConj_eval, star_sub, star_mul, star_star]
    have htau : star (τ : ℂ) = (τ : ℂ) := Complex.conj_ofReal τ
    have hslice : star ((slicePolyC G θ h).eval (star w)) = (slicePolyC G θ h).eval w := by
      rw [slicePolyC_eval, slicePolyC_eval]
      simp only [star_div₀, star_sub, star_mul, star_star]
      simp only [Complex.star_def, map_ofNat, Complex.conj_I]
      ring
    rw [htau, hslice]
    ring
  have hc := congrArg (fun p : ℂ[X] => p.coeff j) hconj
  simp only [polyConj, Polynomial.coeff_map] at hc
  have him := congrArg Complex.im hc
  simp only [Complex.conj_im] at him
  linarith

noncomputable def circPolyR (G : ℂ[X]) (τ θ h : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (2 * G.natDegree + 1),
    C (((circPolyC G τ θ h).coeff j).re) * X ^ j

lemma circPolyR_map (G : ℂ[X]) (τ θ h : ℝ) :
    (circPolyR G τ θ h).map (algebraMap ℝ ℂ) = circPolyC G τ θ h := by
  ext j
  rw [Polynomial.coeff_map]
  unfold circPolyR
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j < 2 * G.natDegree + 1
  · rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      apply Complex.ext
      · simp
      · simp [circPolyC_coeff_im_zero]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
  · rw [Finset.sum_eq_zero]
    · simp only [map_zero]
      symm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (circPolyC_natDegree_le G τ θ h) (by omega))
    · intro b hb
      have hb' : b < 2 * G.natDegree + 1 := Finset.mem_range.mp hb
      simp [show j ≠ b by omega]

lemma circPolyR_eval (G : ℂ[X]) (τ θ h x : ℝ) :
    (circPolyR G τ θ h).eval x =
      τ * ‖G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))‖ ^ 2 -
        (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  have h1 : (((circPolyR G τ θ h).eval x : ℝ) : ℂ) = (circPolyC G τ θ h).eval (x : ℂ) := by
    rw [← circPolyR_map G τ θ h, Polynomial.eval_map]
    simpa using (Polynomial.hom_eval₂ (circPolyR G τ θ h) (RingHom.id ℝ) (algebraMap ℝ ℂ) x)
  rw [circPolyC_eval_real] at h1
  exact Complex.ofReal_injective h1

lemma circPolyR_natDegree_le (G : ℂ[X]) (τ θ h : ℝ) :
    (circPolyR G τ θ h).natDegree ≤ 2 * G.natDegree := by
  have h1 := circPolyR_map G τ θ h
  rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, h1]
  exact circPolyC_natDegree_le G τ θ h

lemma circPolyR_leading_coeff {n : ℕ} (hn : 1 ≤ n) (G : ℂ[X]) (hG : G.Monic)
    (hdG : G.natDegree = n) (τ θ h : ℝ) :
    (circPolyR G τ θ h).coeff (2 * n) = τ := by
  have hmap := congrArg (fun p : ℂ[X] => p.coeff (2 * n)) (circPolyR_map G τ θ h)
  rw [Polynomial.coeff_map] at hmap
  have h1 : (((circPolyR G τ θ h).coeff (2 * n) : ℝ) : ℂ) = (circPolyC G τ θ h).coeff (2 * n) := by
    simpa using hmap
  apply Complex.ofReal_injective
  rw [h1]
  unfold circPolyC
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  have hslice0 : (slicePolyC G θ h).coeff (2 * n) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (slicePolyC_natDegree_le G θ h) (by omega))
  rw [hslice0, sub_zero]
  set q := shiftedRotPoly G θ h
  have hqd : q.natDegree ≤ n := (shiftedRotPoly_natDegree_le G θ h).trans hdG.le
  have hqcd : (polyConj q).natDegree ≤ n := (polyConj_natDegree_le q).trans hqd
  have hmul_coeff : (q * polyConj q).coeff (2 * n) = q.coeff n * (polyConj q).coeff n := by
    have hsplit : ∀ (p : ℂ[X]), p.natDegree ≤ n →
        p = C (p.coeff n) * X ^ n + ∑ j ∈ Finset.range n, C (p.coeff j) * X ^ j := by
      intro p hp
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
      have hsub : ∑ j ∈ Finset.range (p.natDegree + 1), C (p.coeff j) * X ^ j =
          ∑ j ∈ Finset.range (n + 1), C (p.coeff j) * X ^ j := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
        intro j _ hj
        have hgt : p.natDegree < j := by
          simp only [Finset.mem_range, not_lt] at hj; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul]
      rw [hsub, Finset.sum_range_succ, add_comm]
    set qL := ∑ j ∈ Finset.range n, C (q.coeff j) * X ^ j
    set qcL := ∑ j ∈ Finset.range n, C ((polyConj q).coeff j) * X ^ j
    have hqL_deg : qL.natDegree ≤ n - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hj; omega)
    have hqcL_deg : qcL.natDegree ≤ n - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hj; omega)
    have hq_eq := hsplit q hqd
    have hqc_eq := hsplit (polyConj q) hqcd
    have hexpand : q * polyConj q =
        C (q.coeff n * (polyConj q).coeff n) * X ^ (2 * n) +
        (C (q.coeff n) * X ^ n * qcL + qL * (C ((polyConj q).coeff n) * X ^ n) + qL * qcL) := by
      calc q * polyConj q
          = (C (q.coeff n) * X ^ n + qL) * (C ((polyConj q).coeff n) * X ^ n + qcL) :=
            congrArg₂ (· * ·) hq_eq hqc_eq
        _ = C (q.coeff n * (polyConj q).coeff n) * X ^ (2 * n) +
            (C (q.coeff n) * X ^ n * qcL + qL * (C ((polyConj q).coeff n) * X ^ n) + qL * qcL) := by
            rw [map_mul, show (2 * n) = n + n by omega, pow_add]; ring
    rw [hexpand, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    have hrem_deg : (C (q.coeff n) * X ^ n * qcL + qL * (C ((polyConj q).coeff n) * X ^ n) +
        qL * qcL).natDegree < 2 * n := by
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
        · calc (C (q.coeff n) * X ^ n * qcL).natDegree
              ≤ (C (q.coeff n) * X ^ n).natDegree + qcL.natDegree := Polynomial.natDegree_mul_le
            _ ≤ n + (n - 1) := Nat.add_le_add (Polynomial.natDegree_C_mul_X_pow_le _ _) hqcL_deg
            _ < 2 * n := by omega
        · calc (qL * (C ((polyConj q).coeff n) * X ^ n)).natDegree
              ≤ qL.natDegree + (C ((polyConj q).coeff n) * X ^ n).natDegree := Polynomial.natDegree_mul_le
            _ ≤ (n - 1) + n := Nat.add_le_add hqL_deg (Polynomial.natDegree_C_mul_X_pow_le _ _)
            _ < 2 * n := by omega
      · calc (qL * qcL).natDegree
            ≤ qL.natDegree + qcL.natDegree := Polynomial.natDegree_mul_le
          _ ≤ (n - 1) + (n - 1) := Nat.add_le_add hqL_deg hqcL_deg
          _ < 2 * n := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hrem_deg, add_zero]
  rw [hmul_coeff]
  have hqn : q.coeff n = Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) :=
    shiftedRotPoly_coeff_top G hG hdG θ h
  have hqcn : (polyConj q).coeff n = star (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) := by
    simp [polyConj, Polynomial.coeff_map, hqn]
  rw [hqn, hqcn]
  have hnorm1 : ‖Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
    have : (n : ℂ) * (θ : ℂ) * Complex.I = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hprod : Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
      star (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]
    norm_num
  rw [hprod, mul_one]

lemma circ_roots_finite_and_card_le {n : ℕ} (hn : 1 ≤ n) (G : ℂ[X]) (hG : G.Monic)
    (hdG : G.natDegree = n) {τ : ℝ} (hτ : 0 < τ) (θ h : ℝ) :
    let S := {x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im =
      τ * ‖G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))‖ ^ 2}
    S.Finite ∧ S.ncard ≤ 2 * n := by
  have hp_ne : circPolyR G τ θ h ≠ 0 := by
    intro h0
    have hc := circPolyR_leading_coeff hn G hG hdG τ θ h
    rw [h0, Polynomial.coeff_zero] at hc
    linarith
  have hset : {x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im =
      τ * ‖G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))‖ ^ 2} =
      {x : ℝ | (circPolyR G τ θ h).eval x = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, circPolyR_eval, sub_eq_zero]
    exact eq_comm
  rw [hset]
  have hrc := real_poly_roots_card_le (circPolyR G τ θ h) hp_ne
  exact ⟨hrc.1, hrc.2.trans ((circPolyR_natDegree_le G τ θ h).trans (by omega))⟩

/- Section 5: Mobius Map Geometry, Polynomial Growth, and X^n Rescaling -/

lemma Mb_denom_ne_zero {τ : ℝ} {w : ℂ} (hw : w.im = 0) :
    1 - Complex.I * (τ : ℂ) * w ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp [hw] at hre

lemma Mb_injOn_Rset {τ : ℝ} :
    Set.InjOn (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) {w : ℂ | w.im = 0} := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hd1 : 1 - Complex.I * (τ : ℂ) * w₁ ≠ 0 := Mb_denom_ne_zero hw₁
  have hd2 : 1 - Complex.I * (τ : ℂ) * w₂ ≠ 0 := Mb_denom_ne_zero hw₂
  have hcross : w₁ * (1 - Complex.I * (τ : ℂ) * w₂) = w₂ * (1 - Complex.I * (τ : ℂ) * w₁) := by
    rwa [div_eq_div_iff hd1 hd2] at heq
  linear_combination hcross

lemma Mb_real_parts {τ : ℝ} {r : ℝ} :
    let w : ℂ := (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ))
    w.im = τ * ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 = r ^ 2 / (1 + τ ^ 2 * r ^ 2) ∧
    1 + Complex.I * (τ : ℂ) * w ≠ 0 := by
  set d : ℂ := 1 - Complex.I * (τ : ℂ) * (r : ℂ)
  have hd_ne : d ≠ 0 := Mb_denom_ne_zero (by simp : ((r : ℂ)).im = 0)
  have hnd : ‖d‖ ^ 2 = 1 + τ ^ 2 * r ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [d]; ring
  have hw_norm : ‖(r : ℂ) / d‖ ^ 2 = r ^ 2 / (1 + τ ^ 2 * r ^ 2) := by
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hnd]
  have hw_im : ((r : ℂ) / d).im = τ * (r ^ 2 / (1 + τ ^ 2 * r ^ 2)) := by
    rw [Complex.div_im, Complex.normSq_eq_norm_sq, hnd]
    simp [d]
    ring
  have h1_ne : 1 + Complex.I * (τ : ℂ) * ((r : ℂ) / d) ≠ 0 := by
    have heq : 1 + Complex.I * (τ : ℂ) * ((r : ℂ) / d) = 1 / d := by
      field_simp [hd_ne]
      dsimp only [d]; ring
    rw [heq]
    exact one_div_ne_zero hd_ne
  exact ⟨by rw [hw_norm]; exact hw_im, hw_norm, h1_ne⟩

lemma Mb_image_Rset {τ : ℝ} :
    (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0} =
      {w : ℂ | w.im = τ * ‖w‖ ^ 2 ∧ 1 + Complex.I * (τ : ℂ) * w ≠ 0} := by
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hrim, rfl⟩
    have hr : r = (r.re : ℂ) := Complex.ext rfl (by simp [hrim])
    rw [hr]
    have hm := Mb_real_parts (τ := τ) (r := r.re)
    exact ⟨hm.1, hm.2.2⟩
  · rintro ⟨hwim, hd_ne⟩
    set r : ℂ := w / (1 + Complex.I * (τ : ℂ) * w)
    have hrim : r.im = 0 := by
      dsimp only [r]
      rw [Complex.div_im]
      have hns : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (1 + Complex.I * (τ : ℂ) * w).re = 1 - τ * w.im := by simp; ring
      have him : (1 + Complex.I * (τ : ℂ) * w).im = τ * w.re := by simp
      rw [hre, him]
      have hnum : w.im * (1 - τ * w.im) - w.re * (τ * w.re) = 0 := by
        linear_combination hwim - τ * hns
      rw [← sub_div, hnum, zero_div]
    refine ⟨r, hrim, ?_⟩
    have hrd : 1 - Complex.I * (τ : ℂ) * r ≠ 0 := Mb_denom_ne_zero hrim
    rw [div_eq_iff hrd]
    have hwr : r * (1 + Complex.I * (τ : ℂ) * w) = w := div_mul_cancel₀ w hd_ne
    linear_combination hwr

lemma Mb_image_Ib {τ : ℝ} (hτ : 0 < τ) :
    (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0 ∧ |w.re| ≤ 3} =
      {w : ℂ | w.im = τ * ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ 9 / (1 + 9 * τ ^ 2)} := by
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  have hden_pos : 0 < 1 + 9 * τ ^ 2 := by positivity
  constructor
  · rintro ⟨r, ⟨hrim, hrle⟩, rfl⟩
    have hr : r = (r.re : ℂ) := Complex.ext rfl (by simp [hrim])
    rw [hr]
    have hm := Mb_real_parts (τ := τ) (r := r.re)
    refine ⟨hm.1, ?_⟩
    rw [hm.2.1, div_le_div_iff₀ (by positivity) hden_pos]
    have hr2 : r.re ^ 2 ≤ 9 := by nlinarith [sq_abs r.re, abs_nonneg r.re]
    nlinarith
  · rintro ⟨hwim, hnormle⟩
    have hd_ne : 1 + Complex.I * (τ : ℂ) * w ≠ 0 := by
      intro h0
      have hw_eq : w = Complex.I / (τ : ℂ) := by
        have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
        have h1 : Complex.I * (τ : ℂ) * w = -1 := by linear_combination h0
        have h2 : (τ : ℂ) * w = Complex.I := by
          have := congrArg (fun z : ℂ => -Complex.I * z) h1
          simp only [← mul_assoc] at this
          have hI : -Complex.I * Complex.I = 1 := by
            rw [neg_mul, Complex.I_mul_I, neg_neg]
          rw [hI, one_mul] at this
          simpa using this
        rw [eq_div_iff hτc, mul_comm]; exact h2
      rw [hw_eq, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hτ.le,
        one_div, inv_pow] at hnormle
      have hτ2_pos : 0 < τ ^ 2 := by positivity
      rw [le_div_iff₀ hden_pos] at hnormle
      have : (τ ^ 2)⁻¹ * (1 + 9 * τ ^ 2) = (τ ^ 2)⁻¹ + 9 := by field_simp [hτ2_pos.ne']
      rw [this] at hnormle
      have : 0 < (τ ^ 2)⁻¹ := inv_pos.mpr hτ2_pos
      linarith
    have hmem : w ∈ (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0} := by
      rw [Mb_image_Rset]; exact ⟨hwim, hd_ne⟩
    rcases hmem with ⟨r, hrim, rfl⟩
    dsimp only at hnormle ⊢
    have hr : r = (r.re : ℂ) := Complex.ext rfl (by simpa using hrim)
    rw [hr] at hnormle ⊢
    have hm := Mb_real_parts (τ := τ) (r := r.re)
    rw [hm.2.1, div_le_div_iff₀ (by positivity) hden_pos] at hnormle
    have hr2 : r.re ^ 2 ≤ 9 := by nlinarith
    have hrle : |r.re| ≤ 3 := by
      have hsq : |r.re| ^ 2 ≤ 3 ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg r.re]
    exact ⟨(r.re : ℂ), ⟨by simp, by simpa using hrle⟩, rfl⟩

lemma norm_le_inv_of_im_eq_mul_norm_sq {τ : ℝ} (hτ : 0 < τ) {w : ℂ}
    (hw : w.im = τ * ‖w‖ ^ 2) : ‖w‖ ≤ 1 / τ := by
  have h1 : τ * ‖w‖ ^ 2 ≤ ‖w‖ := by
    rw [← hw]
    exact (le_abs_self w.im).trans (Complex.abs_im_le_norm w)
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0]; positivity
  · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    rw [le_div_iff₀ hτ]
    nlinarith

lemma poly_norm_gt_of_norm_ge {n : ℕ} (hn : 1 ≤ n) (Q : ℂ[X]) (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {M : ℝ} (hM : 0 ≤ M) {z : ℂ}
    (hz : max 1 (1 + M + ∑ j ∈ Finset.range n, ‖Q.coeff j‖) ≤ ‖z‖) :
    M < ‖Q.eval z‖ := by
  have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
  have hzM : 1 + M + ∑ j ∈ Finset.range n, ‖Q.coeff j‖ ≤ ‖z‖ := (le_max_right _ _).trans hz
  have hQ_eval : Q.eval z = z ^ n + ∑ j ∈ Finset.range n, Q.coeff j * z ^ j := by
    rw [Polynomial.eval_eq_sum_range, hdQ, Finset.sum_range_succ, add_comm]
    congr 1
    rw [← hdQ, hQ.coeff_natDegree, one_mul]
  rw [hQ_eval]
  have hsum_le : ‖∑ j ∈ Finset.range n, Q.coeff j * z ^ j‖ ≤
      (∑ j ∈ Finset.range n, ‖Q.coeff j‖) * ‖z‖ ^ (n - 1) := by
    calc ‖∑ j ∈ Finset.range n, Q.coeff j * z ^ j‖
        ≤ ∑ j ∈ Finset.range n, ‖Q.coeff j * z ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range n, ‖Q.coeff j‖ * ‖z‖ ^ j := by
          congr 1; ext j; rw [norm_mul, norm_pow]
      _ ≤ ∑ j ∈ Finset.range n, ‖Q.coeff j‖ * ‖z‖ ^ (n - 1) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjle : j ≤ n - 1 := by
            have := Finset.mem_range.mp hj; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hjle) (norm_nonneg _)
      _ = (∑ j ∈ Finset.range n, ‖Q.coeff j‖) * ‖z‖ ^ (n - 1) := (Finset.sum_mul _ _ _).symm
  have htri : ‖z ^ n‖ - ‖∑ j ∈ Finset.range n, Q.coeff j * z ^ j‖ ≤
      ‖z ^ n + ∑ j ∈ Finset.range n, Q.coeff j * z ^ j‖ := by
    have h1 := norm_sub_le (z ^ n + ∑ j ∈ Finset.range n, Q.coeff j * z ^ j)
      (∑ j ∈ Finset.range n, Q.coeff j * z ^ j)
    rw [add_sub_cancel_right] at h1
    linarith
  have hzn : ‖z ^ n‖ = ‖z‖ ^ (n - 1) * ‖z‖ := by
    rw [norm_pow, ← pow_succ, Nat.sub_add_cancel hn]
  have hpow1 : 1 ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1
  nlinarith

lemma N_X_pow_Rset_eq_n {n : ℕ} (hn : 1 ≤ n) {θ h : ℝ}
    (hsin : Real.sin ((n : ℝ) * θ) ≠ 0) (hh : h ≠ 0) :
    ({x : ℝ | ((X ^ n : ℂ[X]).eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard = n := by
  let c : ℝ := 2 / |h|
  have hc_pos : 0 < c := by positivity
  have hch_abs : |c * h| = 2 := by
    rw [abs_mul, abs_of_pos hc_pos]
    dsimp only [c]
    exact div_mul_cancel₀ 2 (abs_ne_zero.mpr hh)
  have hR0 : 2 + ∑ j ∈ Finset.range n, ‖(X ^ n : ℂ[X]).coeff j‖ ≤ |c * h| := by
    rw [hch_abs]
    have hsum : ∑ j ∈ Finset.range n, ‖(X ^ n : ℂ[X]).coeff j‖ = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hjne : j ≠ n := (Finset.mem_range.mp hj).ne
      simp [Polynomial.coeff_X_pow, hjne]
    linarith
  have hfull := slicePolyR_uniform_full_roots hn (X ^ n : ℂ[X]) (Polynomial.monic_X_pow n)
    (Polynomial.natDegree_X_pow n) hsin hR0
  have himg : (fun x : ℝ => c * x) ''
      {x : ℝ | ((X ^ n : ℂ[X]).eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0} =
      {y : ℝ | (slicePolyR (X ^ n : ℂ[X]) θ (c * h)).eval y = 0} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, slicePolyR_eval, Polynomial.eval_pow,
      Polynomial.eval_X]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hscale : Complex.exp ((θ : ℂ) * Complex.I) * (((c * x : ℝ) : ℂ) + ((c * h : ℝ) : ℂ) * Complex.I) =
          (c : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) := by
        push_cast; ring
      rw [hscale, mul_pow, ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, hx]
      ring
    · intro hy
      refine ⟨y / c, ?_, mul_div_cancel₀ y hc_pos.ne'⟩
      have hscale : Complex.exp ((θ : ℂ) * Complex.I) * (((y : ℝ) : ℂ) + ((c * h : ℝ) : ℂ) * Complex.I) =
          (c : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * (((y / c : ℝ) : ℂ) + (h : ℂ) * Complex.I)) := by
        have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
        push_cast; field_simp [hc_ne]
      rw [hscale, mul_pow, ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero] at hy
      exact (mul_eq_zero.mp hy).resolve_left (pow_pos hc_pos n).ne'
  have hinj : Function.Injective (fun x : ℝ => c * x) :=
    mul_right_injective₀ hc_pos.ne'
  rw [← Set.ncard_image_of_injective _ hinj, himg]
  exact hfull

/- Section 6: Unified Borel Measurability and Integrability -/

lemma measurableSet_ncard_ge_closed_ne {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {C : Y → ℝ → Prop} (hC : IsClosed {p : Y × ℝ | C p.1 p.2})
    {G : Y → ℝ → ℂ} (hG : Continuous (Function.uncurry G)) (m : ℕ) :
    MeasurableSet {y : Y | ∃ x : Fin m → ℝ, Function.Injective x ∧ ∀ i, C y (x i) ∧ G y (x i) ≠ 0} := by
  have heq : {y : Y | ∃ x : Fin m → ℝ, Function.Injective x ∧ ∀ i, C y (x i) ∧ G y (x i) ≠ 0} =
      ⋃ (M : ℕ) (q : ℕ) (k : ℕ), {y : Y | ∃ x : Fin m → ℝ,
        (∀ i, x i ∈ Set.Icc (-(M : ℝ)) (M : ℝ)) ∧
        (∀ i j : Fin m, i ≠ j → (1 : ℝ) / ((q : ℝ) + 1) ≤ |x i - x j|) ∧
        (∀ i, C y (x i)) ∧
        (∀ i, (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖G y (x i)‖)} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨x, hinj, hx⟩
      obtain ⟨M, hM⟩ := exists_nat_gt (∑ i : Fin m, |x i|)
      have hmin_sep : ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin m, i ≠ j → δ ≤ |x i - x j| := by
        by_cases hemp : (Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2)).Nonempty
        · obtain ⟨p₀, hp₀, hminp⟩ := Finset.exists_min_image _
            (fun p : Fin m × Fin m => |x p.1 - x p.2|) hemp
          have hpne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀).2
          refine ⟨|x p₀.1 - x p₀.2|, abs_pos.mpr (sub_ne_zero.mpr fun h => hpne (hinj h)), ?_⟩
          intro i j hij
          exact hminp (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
        · refine ⟨1, zero_lt_one, fun i j hij =>
            absurd ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩ hemp⟩
      obtain ⟨δ, hδpos, hδ⟩ := hmin_sep
      obtain ⟨q, hq⟩ := exists_nat_gt (1 / δ)
      have hmin_G : ∃ ε : ℝ, 0 < ε ∧ ∀ i : Fin m, ε ≤ ‖G y (x i)‖ := by
        by_cases hemp : (Finset.univ : Finset (Fin m)).Nonempty
        · obtain ⟨i₀, _, hmini⟩ := Finset.exists_min_image Finset.univ
            (fun i : Fin m => ‖G y (x i)‖) hemp
          exact ⟨‖G y (x i₀)‖, norm_pos_iff.mpr (hx i₀).2, fun i => hmini i (Finset.mem_univ i)⟩
        · exact ⟨1, zero_lt_one, fun i => absurd ⟨i, Finset.mem_univ i⟩ hemp⟩
      obtain ⟨ε, hεpos, hε⟩ := hmin_G
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      refine ⟨M, q, k, x, fun i => ?_, fun i j hij => ?_, fun i => (hx i).1, fun i => ?_⟩
      · have hle : |x i| ≤ ∑ r : Fin m, |x r| :=
          Finset.single_le_sum (f := fun r => |x r|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        exact abs_le.mp (le_trans hle hM.le)
      · have h1 : 1 / ((q : ℝ) + 1) ≤ δ := by
          rw [div_le_iff₀ (by positivity)]
          have h2 : 1 < (q : ℝ) * δ := (div_lt_iff₀ hδpos).mp hq
          nlinarith
        exact h1.trans (hδ i j hij)
      · have h1 : 1 / ((k : ℝ) + 1) ≤ ε := by
          rw [div_le_iff₀ (by positivity)]
          have h2 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hεpos).mp hk
          nlinarith
        exact h1.trans (hε i)
    · rintro ⟨M, q, k, x, _, hsep, hCx, hGx⟩
      refine ⟨x, fun i j hij => ?_, fun i => ⟨hCx i, ?_⟩⟩
      · by_contra hne
        have h1 := hsep i j hne
        rw [hij, sub_self, abs_zero] at h1
        have h2 : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
        linarith
      · intro h0
        have h1 := hGx i
        rw [h0, norm_zero] at h1
        have h2 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
  rw [heq]
  refine MeasurableSet.iUnion fun M => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun k => ?_
  apply IsClosed.measurableSet
  let K : Set (Fin m → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-(M : ℝ)) (M : ℝ)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  let Cset : Set (Y × (Fin m → ℝ)) :=
    {p | p.2 ∈ K ∧ (∀ i j : Fin m, i ≠ j → (1 : ℝ) / ((q : ℝ) + 1) ≤ |p.2 i - p.2 j|) ∧
      (∀ i : Fin m, C p.1 (p.2 i)) ∧ (∀ i : Fin m, (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖G p.1 (p.2 i)‖)}
  have hC_closed : IsClosed Cset := by
    have h1 : IsClosed {p : Y × (Fin m → ℝ) | p.2 ∈ K} :=
      hK.isClosed.preimage continuous_snd
    have h2 : IsClosed {p : Y × (Fin m → ℝ) | ∀ i j : Fin m, i ≠ j →
        (1 : ℝ) / ((q : ℝ) + 1) ≤ |p.2 i - p.2 j|} := by
      have : {p : Y × (Fin m → ℝ) | ∀ i j : Fin m, i ≠ j →
          (1 : ℝ) / ((q : ℝ) + 1) ≤ |p.2 i - p.2 j|} =
          ⋂ (i : Fin m) (j : Fin m) (_ : i ≠ j),
            {p : Y × (Fin m → ℝ) | (1 : ℝ) / ((q : ℝ) + 1) ≤ |p.2 i - p.2 j|} := by
        ext p; simp
      rw [this]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact isClosed_le continuous_const
        (continuous_abs.comp (((continuous_apply i).comp continuous_snd).sub
          ((continuous_apply j).comp continuous_snd)))
    have h3 : IsClosed {p : Y × (Fin m → ℝ) | ∀ i : Fin m, C p.1 (p.2 i)} := by
      have : {p : Y × (Fin m → ℝ) | ∀ i : Fin m, C p.1 (p.2 i)} =
          ⋂ i : Fin m, (fun p : Y × (Fin m → ℝ) => (p.1, p.2 i)) ⁻¹' {q : Y × ℝ | C q.1 q.2} := by
        ext p; simp
      rw [this]
      refine isClosed_iInter fun i => ?_
      exact hC.preimage (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
    have h4 : IsClosed {p : Y × (Fin m → ℝ) | ∀ i : Fin m, (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖G p.1 (p.2 i)‖} := by
      have : {p : Y × (Fin m → ℝ) | ∀ i : Fin m, (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖G p.1 (p.2 i)‖} =
          ⋂ i : Fin m, {p : Y × (Fin m → ℝ) | (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖G p.1 (p.2 i)‖} := by
        ext p; simp
      rw [this]
      refine isClosed_iInter fun i => ?_
      exact isClosed_le continuous_const
        (continuous_norm.comp (hG.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))))
    exact h1.inter (h2.inter (h3.inter h4))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let emb : Y × K → Y × (Fin m → ℝ) := fun p => (p.1, p.2.1)
  have hemb_cont : Continuous emb :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hS_closed : IsClosed (emb ⁻¹' Cset) := hC_closed.preimage hemb_cont
  have hproj : {y : Y | ∃ x : Fin m → ℝ,
      (∀ i, x i ∈ Set.Icc (-(M : ℝ)) (M : ℝ)) ∧
      (∀ i j : Fin m, i ≠ j → (1 : ℝ) / ((q : ℝ) + 1) ≤ |x i - x j|) ∧
      (∀ i, C y (x i)) ∧
      (∀ i, (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖G y (x i)‖)} = Prod.fst '' (emb ⁻¹' Cset) := by
    ext y
    constructor
    · rintro ⟨x, hx1, hx2, hx3, hx4⟩
      have hxK : x ∈ K := fun i _ => hx1 i
      exact ⟨(y, ⟨x, hxK⟩), ⟨hxK, hx2, hx3, hx4⟩, rfl⟩
    · rintro ⟨⟨y', ⟨x, hxK⟩⟩, ⟨_, hx2, hx3, hx4⟩, hfst⟩
      dsimp at hfst; subst hfst
      exact ⟨x, fun i => hxK i (Set.mem_univ i), hx2, hx3, hx4⟩
  rw [hproj]
  exact isClosedMap_fst_of_compactSpace _ hS_closed

lemma measurable_ncard_of_closed_ne {goodAng : Set ℝ} (hgood : MeasurableSet goodAng)
    (C : (ℝ × ℝ) → ℝ → Prop) (hC : IsClosed {p : (ℝ × ℝ) × ℝ | C p.1 p.2})
    (G : (ℝ × ℝ) → ℝ → ℂ) (hG : Continuous (Function.uncurry G))
    (K : ℕ) (hfin : ∀ p : ℝ × ℝ, p.1 ∈ goodAng →
      ({x : ℝ | C p x ∧ G p x ≠ 0}).Finite ∧ ({x : ℝ | C p x ∧ G p x ≠ 0}).ncard ≤ K) :
    Measurable ((goodAng ×ˢ Set.univ).indicator
      (fun p : ℝ × ℝ => (({x : ℝ | C p x ∧ G p x ≠ 0}).ncard : ℝ))) := by
  have hncard_meas : ∀ m : ℕ, MeasurableSet
      {p : ℝ × ℝ | p.1 ∈ goodAng ∧ m ≤ ({x : ℝ | C p x ∧ G p x ≠ 0}).ncard} := by
    intro m
    have heq : {p : ℝ × ℝ | p.1 ∈ goodAng ∧ m ≤ ({x : ℝ | C p x ∧ G p x ≠ 0}).ncard} =
        (goodAng ×ˢ Set.univ) ∩ {p : ℝ × ℝ | ∃ x : Fin m → ℝ, Function.Injective x ∧
          ∀ i, C p (x i) ∧ G p (x i) ≠ 0} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true]
      constructor
      · rintro ⟨hg, hge⟩
        refine ⟨hg, ?_⟩
        have hf := (hfin p hg).1
        rw [Set.ncard_eq_toFinset_card _ hf] at hge
        obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hge
        let e := t.equivFinOfCardEq ht_card
        refine ⟨fun i => (e.symm i).1, fun i j hij => e.symm.injective (Subtype.ext hij), fun i => ?_⟩
        exact (Set.Finite.mem_toFinset hf).mp (ht_sub (e.symm i).2)
      · rintro ⟨hg, x, hinj, hx⟩
        refine ⟨hg, ?_⟩
        have hf := (hfin p hg).1
        have hsub : Set.range x ⊆ {r : ℝ | C p r ∧ G p r ≠ 0} := by
          rintro _ ⟨i, rfl⟩; exact hx i
        calc m = Nat.card (Fin m) := (Nat.card_fin m).symm
          _ = (Set.range x).ncard := (Set.ncard_range_of_injective hinj).symm
          _ ≤ ({r : ℝ | C p r ∧ G p r ≠ 0}).ncard := Set.ncard_le_ncard hsub hf
    rw [heq]
    exact (hgood.prod MeasurableSet.univ).inter (measurableSet_ncard_ge_closed_ne hC hG m)
  have hsum : (goodAng ×ˢ Set.univ).indicator
        (fun p : ℝ × ℝ => (({x : ℝ | C p x ∧ G p x ≠ 0}).ncard : ℝ)) =
      fun p => ∑ m ∈ Finset.Icc 1 K,
        {q : ℝ × ℝ | q.1 ∈ goodAng ∧ m ≤ ({x : ℝ | C q x ∧ G q x ≠ 0}).ncard}.indicator
          (fun _ => (1 : ℝ)) p := by
    ext p
    by_cases hg : p.1 ∈ goodAng
    · rw [Set.indicator_of_mem (show p ∈ goodAng ×ˢ Set.univ from ⟨hg, trivial⟩)]
      have hle := (hfin p hg).2
      set c := ({x : ℝ | C p x ∧ G p x ≠ 0}).ncard
      have h1 : ∀ m ∈ Finset.Icc 1 K,
          {q : ℝ × ℝ | q.1 ∈ goodAng ∧ m ≤ ({x : ℝ | C q x ∧ G q x ≠ 0}).ncard}.indicator
            (fun _ => (1 : ℝ)) p = if m ≤ c then (1 : ℝ) else 0 := by
        intro m _
        by_cases hm : m ≤ c
        · rw [if_pos hm]
          exact Set.indicator_of_mem
            (show p ∈ {q : ℝ × ℝ | q.1 ∈ goodAng ∧ m ≤ ({x : ℝ | C q x ∧ G q x ≠ 0}).ncard}
              from ⟨hg, hm⟩) _
        · rw [if_neg hm]
          exact Set.indicator_of_notMem (fun h => hm h.2) _
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      have hfilt : (Finset.Icc 1 K).filter (fun m => m ≤ c) = Finset.Icc 1 c := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      norm_cast
    · rw [Set.indicator_of_notMem (show p ∉ goodAng ×ˢ Set.univ from fun h => hg h.1)]
      symm
      exact Finset.sum_eq_zero fun m _ => Set.indicator_of_notMem (fun h => hg h.1) _
  rw [hsum]
  exact Finset.measurable_sum _ fun m _ => measurable_const.indicator (hncard_meas m)

def GoodInt (goodAng : Set ℝ) (g : ℝ → ℝ → ℝ) : Prop :=
  (∀ θ ∈ goodAng, Integrable (fun h : ℝ => g θ h) volume) ∧
  Integrable (fun θ : ℝ => ∫ h : ℝ, g θ h) (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))

lemma goodInt_of_bounded_compact {goodAng : Set ℝ}
    (hae_good : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)), θ ∈ goodAng)
    {f : ℝ → ℝ → ℝ}
    (hmeas : Measurable ((goodAng ×ˢ Set.univ).indicator (Function.uncurry f)))
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hbd : ∀ θ ∈ goodAng, ∀ h : ℝ, |f θ h| ≤ C)
    (hsupp : ∀ θ ∈ goodAng, ∀ h : ℝ, R ≤ |h| → f θ h = 0) :
    GoodInt goodAng f := by
  let fg : ℝ × ℝ → ℝ := (goodAng ×ˢ Set.univ).indicator (Function.uncurry f)
  let dom : ℝ → ℝ := (Set.Icc (-R) R).indicator (fun _ => C)
  have hdom_int : Integrable dom volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hfg_le : ∀ θ h : ℝ, ‖fg (θ, h)‖ ≤ dom h := by
    intro θ h
    dsimp only [fg, dom]
    by_cases hg : θ ∈ goodAng
    · rw [Set.indicator_of_mem (show (θ, h) ∈ goodAng ×ˢ Set.univ from ⟨hg, trivial⟩),
        Function.uncurry, Real.norm_eq_abs]
      by_cases hh : h ∈ Set.Icc (-R) R
      · rw [Set.indicator_of_mem hh]; exact hbd θ hg h
      · rw [Set.indicator_of_notMem hh]
        have habs : R ≤ |h| := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hh
          rcases hh with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [hsupp θ hg h habs, abs_zero]
    · rw [Set.indicator_of_notMem (show (θ, h) ∉ goodAng ×ˢ Set.univ from fun h => hg h.1),
        norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hC) h
  have hfg_int_h : ∀ θ : ℝ, Integrable (fun h : ℝ => fg (θ, h)) volume := by
    intro θ
    have hm : Measurable (fun h : ℝ => fg (θ, h)) :=
      hmeas.comp (measurable_const.prodMk measurable_id)
    exact hdom_int.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun h => hfg_le θ h)
  have hf_int_h : ∀ θ ∈ goodAng, Integrable (fun h : ℝ => f θ h) volume := by
    intro θ hθ
    have heq : (fun h : ℝ => fg (θ, h)) = (fun h : ℝ => f θ h) := by
      ext h
      exact Set.indicator_of_mem (show (θ, h) ∈ goodAng ×ˢ Set.univ from ⟨hθ, trivial⟩) _
    rw [← heq]
    exact hfg_int_h θ
  let Fg : ℝ → ℝ := fun θ => ∫ h : ℝ, fg (θ, h)
  have hFg_sm : StronglyMeasurable Fg := hmeas.stronglyMeasurable.integral_prod_right'
  have hFg_le : ∀ θ : ℝ, ‖Fg θ‖ ≤ ∫ h : ℝ, dom h := by
    intro θ
    calc ‖∫ h : ℝ, fg (θ, h)‖
        ≤ ∫ h : ℝ, ‖fg (θ, h)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ h : ℝ, dom h := integral_mono (hfg_int_h θ).norm hdom_int (hfg_le θ)
  have hFg_int : Integrable Fg (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
    have hconst : Integrable (fun _ : ℝ => ∫ h : ℝ, dom h)
        (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    exact hconst.mono' hFg_sm.aestronglyMeasurable (Filter.Eventually.of_forall hFg_le)
  have hf_int_θ : Integrable (fun θ : ℝ => ∫ h : ℝ, f θ h)
      (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
    refine hFg_int.congr ?_
    filter_upwards [hae_good] with θ hθ
    have heq : (fun h : ℝ => fg (θ, h)) = (fun h : ℝ => f θ h) := by
      ext h
      exact Set.indicator_of_mem (show (θ, h) ∈ goodAng ×ˢ Set.univ from ⟨hθ, trivial⟩) _
    simp only [Fg, heq]
  exact ⟨hf_int_h, hf_int_θ⟩

lemma GoodInt.add {goodAng : Set ℝ}
    (hae_good : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)), θ ∈ goodAng)
    {f g : ℝ → ℝ → ℝ} (hf : GoodInt goodAng f) (hg : GoodInt goodAng g) :
    GoodInt goodAng (fun θ h => f θ h + g θ h) := by
  refine ⟨fun θ hθ => (hf.1 θ hθ).add (hg.1 θ hθ), ?_⟩
  refine (hf.2.add hg.2).congr ?_
  filter_upwards [hae_good] with θ hθ
  exact (integral_add (hf.1 θ hθ) (hg.1 θ hθ)).symm

lemma GoodInt.sub {goodAng : Set ℝ}
    (hae_good : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)), θ ∈ goodAng)
    {f g : ℝ → ℝ → ℝ} (hf : GoodInt goodAng f) (hg : GoodInt goodAng g) :
    GoodInt goodAng (fun θ h => f θ h - g θ h) := by
  refine ⟨fun θ hθ => (hf.1 θ hθ).sub (hg.1 θ hθ), ?_⟩
  refine (hf.2.sub hg.2).congr ?_
  filter_upwards [hae_good] with θ hθ
  exact (integral_sub (hf.1 θ hθ) (hg.1 θ hθ)).symm

lemma GoodInt.congr_good {goodAng : Set ℝ}
    (hae_good : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)), θ ∈ goodAng)
    {f g : ℝ → ℝ → ℝ} (hf : GoodInt goodAng f)
    (heq : ∀ θ ∈ goodAng, ∀ h : ℝ, f θ h = g θ h) :
    GoodInt goodAng g := by
  refine ⟨fun θ hθ => ?_, ?_⟩
  · have h1 : (fun h => f θ h) = (fun h => g θ h) := funext (heq θ hθ)
    rw [← h1]; exact hf.1 θ hθ
  · refine hf.2.congr ?_
    filter_upwards [hae_good] with θ hθ
    have h1 : (fun h => f θ h) = (fun h => g θ h) := funext (heq θ hθ)
    rw [h1]

lemma goodInt_Rset_deficit {n : ℕ} (hn : 1 ≤ n) (Q : ℂ[X]) (hQ : Q.Monic) (hdQ : Q.natDegree = n)
    (hgood : MeasurableSet {θ : ℝ | Real.sin ((n : ℝ) * θ) ≠ 0})
    (hae_good : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      θ ∈ {θ : ℝ | Real.sin ((n : ℝ) * θ) ≠ 0}) :
    GoodInt {θ : ℝ | Real.sin ((n : ℝ) * θ) ≠ 0} (fun θ h =>
      (n : ℝ) - (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ {w : ℂ | w.im = 0}}).ncard : ℝ)) := by
  set goodAng : Set ℝ := {θ : ℝ | Real.sin ((n : ℝ) * θ) ≠ 0}
  let Cpred : (ℝ × ℝ) → ℝ → Prop := fun p x =>
    (Q.eval (Complex.exp ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I))).im = 0
  let Gfun : (ℝ × ℝ) → ℝ → ℂ := fun _ _ => (1 : ℂ)
  have hC_closed : IsClosed {q : (ℝ × ℝ) × ℝ | Cpred q.1 q.2} := by
    have hc : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        (Q.eval (Complex.exp ((q.1.1 : ℂ) * Complex.I) * ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I))).im) := by
      have hc1 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
          Complex.exp ((q.1.1 : ℂ) * Complex.I) * ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I)) := by fun_prop
      exact Complex.continuous_im.comp (Q.continuous.comp hc1)
    exact isClosed_eq hc continuous_const
  have hfin : ∀ p : ℝ × ℝ, p.1 ∈ goodAng →
      ({x : ℝ | Cpred p x ∧ Gfun p x ≠ 0}).Finite ∧
      ({x : ℝ | Cpred p x ∧ Gfun p x ≠ 0}).ncard ≤ n := by
    intro p hp
    have hset : {x : ℝ | Cpred p x ∧ Gfun p x ≠ 0} = {x : ℝ | (slicePolyR Q p.1 p.2).eval x = 0} := by
      ext x; simp [Cpred, Gfun, slicePolyR_eval]
    rw [hset]
    have hp_ne : slicePolyR Q p.1 p.2 ≠ 0 := by
      intro h0; have := slicePolyR_leading_coeff Q hQ hdQ p.1 p.2
      rw [h0, Polynomial.coeff_zero] at this; exact hp this.symm
    have hrc := real_poly_roots_card_le _ hp_ne
    exact ⟨hrc.1, hrc.2.trans ((slicePolyR_natDegree_le Q p.1 p.2).trans hdQ.le)⟩
  have hmeas_N := measurable_ncard_of_closed_ne hgood Cpred hC_closed Gfun continuous_const n hfin
  have hmeas : Measurable ((goodAng ×ˢ Set.univ).indicator (Function.uncurry fun (θ h : ℝ) =>
      (n : ℝ) - (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ {w : ℂ | w.im = 0}}).ncard : ℝ))) := by
    have heq : (goodAng ×ˢ Set.univ).indicator (Function.uncurry fun (θ h : ℝ) =>
          (n : ℝ) - (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ {w : ℂ | w.im = 0}}).ncard : ℝ)) =
        fun p : ℝ × ℝ => (goodAng ×ˢ Set.univ).indicator (fun _ => (n : ℝ)) p -
          (goodAng ×ˢ Set.univ).indicator
            (fun q : ℝ × ℝ => (({x : ℝ | Cpred q x ∧ Gfun q x ≠ 0}).ncard : ℝ)) p := by
      ext p
      by_cases hg : p.1 ∈ goodAng
      · have hp : p ∈ goodAng ×ˢ Set.univ := ⟨hg, trivial⟩
        simp only [Set.indicator_of_mem hp, Function.uncurry, Cpred, Gfun]
        simp
      · have hp : p ∉ goodAng ×ˢ Set.univ := fun h => hg h.1
        simp only [Set.indicator_of_notMem hp, sub_self]
    rw [heq]
    exact (measurable_const.indicator (hgood.prod MeasurableSet.univ)).sub hmeas_N
  let R₀ : ℝ := 2 + ∑ j ∈ Finset.range n, ‖Q.coeff j‖
  have hR₀ : 0 ≤ R₀ := by
    have : 0 ≤ ∑ j ∈ Finset.range n, ‖Q.coeff j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  refine goodInt_of_bounded_compact hae_good hmeas (Nat.cast_nonneg n) hR₀ ?_ ?_
  · intro θ hθ h
    have hle : ({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ {w : ℂ | w.im = 0}}).ncard ≤ n := by
      simpa [Cpred, Gfun] using (hfin (θ, h) hθ).2
    have hle' : (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ {w : ℂ | w.im = 0}}).ncard : ℝ) ≤ n := by
      exact_mod_cast hle
    rw [abs_of_nonneg (by linarith)]
    linarith [Nat.cast_nonneg (α := ℝ) ({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ {w : ℂ | w.im = 0}}).ncard]
  · intro θ hθ h hh
    have hfull := slicePolyR_uniform_full_roots hn Q hQ hdQ hθ hh
    have hset : {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ {w : ℂ | w.im = 0}} =
        {x : ℝ | (slicePolyR Q θ h).eval x = 0} := by
      ext x; simp [slicePolyR_eval]
    rw [hset, hfull, sub_self]

lemma goodInt_Ib {n : ℕ} (hn : 1 ≤ n) (Q : ℂ[X]) (hQ : Q.Monic) (hdQ : Q.natDegree = n)
    (hgood : MeasurableSet {θ : ℝ | Real.sin ((n : ℝ) * θ) ≠ 0})
    (hae_good : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      θ ∈ {θ : ℝ | Real.sin ((n : ℝ) * θ) ≠ 0}) :
    GoodInt {θ : ℝ | Real.sin ((n : ℝ) * θ) ≠ 0} (fun θ h =>
      (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ {w : ℂ | w.im = 0 ∧ |w.re| ≤ 3}}).ncard : ℝ)) := by
  set goodAng : Set ℝ := {θ : ℝ | Real.sin ((n : ℝ) * θ) ≠ 0}
  let Cpred : (ℝ × ℝ) → ℝ → Prop := fun p x =>
    Q.eval (Complex.exp ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I)) ∈
      {w : ℂ | w.im = 0 ∧ |w.re| ≤ 3}
  let Gfun : (ℝ × ℝ) → ℝ → ℂ := fun _ _ => (1 : ℂ)
  have hC_closed : IsClosed {q : (ℝ × ℝ) × ℝ | Cpred q.1 q.2} := by
    have hc : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        Q.eval (Complex.exp ((q.1.1 : ℂ) * Complex.I) * ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I))) := by
      have hc1 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
          Complex.exp ((q.1.1 : ℂ) * Complex.I) * ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I)) := by fun_prop
      exact Q.continuous.comp hc1
    have hIb : IsClosed {w : ℂ | w.im = 0 ∧ |w.re| ≤ 3} :=
      (isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const)
    exact hIb.preimage hc
  have hfin : ∀ p : ℝ × ℝ, p.1 ∈ goodAng →
      ({x : ℝ | Cpred p x ∧ Gfun p x ≠ 0}).Finite ∧
      ({x : ℝ | Cpred p x ∧ Gfun p x ≠ 0}).ncard ≤ n := by
    intro p hp
    have hp_ne : slicePolyR Q p.1 p.2 ≠ 0 := by
      intro h0; have := slicePolyR_leading_coeff Q hQ hdQ p.1 p.2
      rw [h0, Polynomial.coeff_zero] at this; exact hp this.symm
    have hrc := real_poly_roots_card_le _ hp_ne
    have hsub : {x : ℝ | Cpred p x ∧ Gfun p x ≠ 0} ⊆
        {x : ℝ | (slicePolyR Q p.1 p.2).eval x = 0} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, slicePolyR_eval]
      exact hx.1.1
    exact ⟨hrc.1.subset hsub,
      (Set.ncard_le_ncard hsub hrc.1).trans (hrc.2.trans ((slicePolyR_natDegree_le Q p.1 p.2).trans hdQ.le))⟩
  have hmeas := measurable_ncard_of_closed_ne hgood Cpred hC_closed Gfun continuous_const n hfin
  have hmeas' : Measurable ((goodAng ×ˢ Set.univ).indicator (Function.uncurry fun (θ h : ℝ) =>
      (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ {w : ℂ | w.im = 0 ∧ |w.re| ≤ 3}}).ncard : ℝ))) := by
    convert hmeas using 1; congr 1; ext ⟨θ, h⟩; simp [Cpred, Gfun, Function.uncurry]
  let R₀ : ℝ := max 1 (1 + 3 + ∑ j ∈ Finset.range n, ‖Q.coeff j‖)
  have hR₀ : 0 ≤ R₀ := le_trans zero_le_one (le_max_left _ _)
  refine goodInt_of_bounded_compact hae_good hmeas' (Nat.cast_nonneg n) hR₀ ?_ ?_
  · intro θ hθ h
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (by simpa [Cpred, Gfun] using (hfin (θ, h) hθ).2)
  · intro θ _ h hh
    have hemp : {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ {w : ℂ | w.im = 0 ∧ |w.re| ≤ 3}} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro him
      have hzn : R₀ ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        have himz : ((x : ℂ) + (h : ℂ) * Complex.I).im = h := by simp
        calc R₀ ≤ |h| := hh
          _ = |((x : ℂ) + (h : ℂ) * Complex.I).im| := by rw [himz]
          _ ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
      have hgt := poly_norm_gt_of_norm_ge hn Q hQ hdQ (by norm_num : (0 : ℝ) ≤ 3) hzn
      set z := Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))
      have hzre : ‖z‖ = |z.re| := by
        have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
        conv_lhs => rw [hz]
        rw [Complex.norm_real, Real.norm_eq_abs]
      linarith
    rw [hemp, Set.ncard_empty, Nat.cast_zero]

lemma goodInt_Mb_Rset {n : ℕ} (hn : 1 ≤ n) (Q : ℂ[X]) (hQ : Q.Monic) (hdQ : Q.natDegree = n)
    {τ : ℝ} (hτ : 0 < τ)
    (hgood : MeasurableSet {θ : ℝ | Real.sin ((n : ℝ) * θ) ≠ 0})
    (hae_good : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      θ ∈ {θ : ℝ | Real.sin ((n : ℝ) * θ) ≠ 0}) :
    GoodInt {θ : ℝ | Real.sin ((n : ℝ) * θ) ≠ 0} (fun θ h =>
      (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0}}).ncard : ℝ)) := by
  set goodAng : Set ℝ := {θ : ℝ | Real.sin ((n : ℝ) * θ) ≠ 0}
  let Cpred : (ℝ × ℝ) → ℝ → Prop := fun p x =>
    (Q.eval (Complex.exp ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I))).im =
      τ * ‖Q.eval (Complex.exp ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I))‖ ^ 2
  let Gfun : (ℝ × ℝ) → ℝ → ℂ := fun p x =>
    1 + Complex.I * (τ : ℂ) * Q.eval (Complex.exp ((p.1 : ℂ) * Complex.I) *
      ((x : ℂ) + (p.2 : ℂ) * Complex.I))
  have hc_eval : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      Q.eval (Complex.exp ((q.1.1 : ℂ) * Complex.I) * ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I))) := by
    have hc1 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        Complex.exp ((q.1.1 : ℂ) * Complex.I) * ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I)) := by fun_prop
    exact Q.continuous.comp hc1
  have hC_closed : IsClosed {q : (ℝ × ℝ) × ℝ | Cpred q.1 q.2} :=
    isClosed_eq (Complex.continuous_im.comp hc_eval)
      (continuous_const.mul ((continuous_norm.comp hc_eval).pow 2))
  have hG_cont : Continuous (Function.uncurry Gfun) :=
    continuous_const.add (continuous_const.mul hc_eval)
  have hfin : ∀ p : ℝ × ℝ, p.1 ∈ goodAng →
      ({x : ℝ | Cpred p x ∧ Gfun p x ≠ 0}).Finite ∧
      ({x : ℝ | Cpred p x ∧ Gfun p x ≠ 0}).ncard ≤ 2 * n := by
    intro p _
    have hcr := circ_roots_finite_and_card_le hn Q hQ hdQ hτ p.1 p.2
    have hsub : {x : ℝ | Cpred p x ∧ Gfun p x ≠ 0} ⊆ {x : ℝ | Cpred p x} := fun _ hx => hx.1
    exact ⟨hcr.1.subset hsub, (Set.ncard_le_ncard hsub hcr.1).trans hcr.2⟩
  have hmeas := measurable_ncard_of_closed_ne hgood Cpred hC_closed Gfun hG_cont (2 * n) hfin
  have hmeas' : Measurable ((goodAng ×ˢ Set.univ).indicator (Function.uncurry fun (θ h : ℝ) =>
      (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0}}).ncard : ℝ))) := by
    convert hmeas using 1; congr 1; ext ⟨θ, h⟩; simp [Cpred, Gfun, Function.uncurry, Mb_image_Rset]
  let R₀ : ℝ := max 1 (1 + (1 / τ) + ∑ j ∈ Finset.range n, ‖Q.coeff j‖)
  have hR₀ : 0 ≤ R₀ := le_trans zero_le_one (le_max_left _ _)
  refine goodInt_of_bounded_compact hae_good hmeas' (Nat.cast_nonneg (2 * n)) hR₀ ?_ ?_
  · intro θ hθ h
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hle : ({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0}}).ncard ≤ 2 * n := by
      simpa [Cpred, Gfun, Mb_image_Rset] using (hfin (θ, h) hθ).2
    exact_mod_cast hle
  · intro θ _ h hh
    have hemp : {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0}} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Mb_image_Rset]
      rintro ⟨hwim, _⟩
      have hzn : R₀ ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        have himz : ((x : ℂ) + (h : ℂ) * Complex.I).im = h := by simp
        calc R₀ ≤ |h| := hh
          _ = |((x : ℂ) + (h : ℂ) * Complex.I).im| := by rw [himz]
          _ ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
      have hgt := poly_norm_gt_of_norm_ge hn Q hQ hdQ (by positivity : (0 : ℝ) ≤ 1 / τ) hzn
      have hle := norm_le_inv_of_im_eq_mul_norm_sq hτ hwim
      linarith
    rw [hemp, Set.ncard_empty, Nat.cast_zero]

lemma goodInt_Mb_Ib {n : ℕ} (hn : 1 ≤ n) (Q : ℂ[X]) (hQ : Q.Monic) (hdQ : Q.natDegree = n)
    {τ : ℝ} (hτ : 0 < τ)
    (hgood : MeasurableSet {θ : ℝ | Real.sin ((n : ℝ) * θ) ≠ 0})
    (hae_good : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      θ ∈ {θ : ℝ | Real.sin ((n : ℝ) * θ) ≠ 0}) :
    GoodInt {θ : ℝ | Real.sin ((n : ℝ) * θ) ≠ 0} (fun θ h =>
      (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0 ∧ |w.re| ≤ 3}}).ncard : ℝ)) := by
  set goodAng : Set ℝ := {θ : ℝ | Real.sin ((n : ℝ) * θ) ≠ 0}
  let Cpred : (ℝ × ℝ) → ℝ → Prop := fun p x =>
    (Q.eval (Complex.exp ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I))).im =
      τ * ‖Q.eval (Complex.exp ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I))‖ ^ 2 ∧
    ‖Q.eval (Complex.exp ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I))‖ ^ 2 ≤
      9 / (1 + 9 * τ ^ 2)
  let Gfun : (ℝ × ℝ) → ℝ → ℂ := fun _ _ => (1 : ℂ)
  have hc_eval : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      Q.eval (Complex.exp ((q.1.1 : ℂ) * Complex.I) * ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I))) := by
    have hc1 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        Complex.exp ((q.1.1 : ℂ) * Complex.I) * ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I)) := by fun_prop
    exact Q.continuous.comp hc1
  have hC_closed : IsClosed {q : (ℝ × ℝ) × ℝ | Cpred q.1 q.2} :=
    (isClosed_eq (Complex.continuous_im.comp hc_eval)
      (continuous_const.mul ((continuous_norm.comp hc_eval).pow 2))).inter
      (isClosed_le ((continuous_norm.comp hc_eval).pow 2) continuous_const)
  have hfin : ∀ p : ℝ × ℝ, p.1 ∈ goodAng →
      ({x : ℝ | Cpred p x ∧ Gfun p x ≠ 0}).Finite ∧
      ({x : ℝ | Cpred p x ∧ Gfun p x ≠ 0}).ncard ≤ 2 * n := by
    intro p _
    have hcr := circ_roots_finite_and_card_le hn Q hQ hdQ hτ p.1 p.2
    have hsub : {x : ℝ | Cpred p x ∧ Gfun p x ≠ 0} ⊆
        {x : ℝ | (Q.eval (Complex.exp ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I))).im =
          τ * ‖Q.eval (Complex.exp ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I))‖ ^ 2} :=
      fun _ hx => hx.1.1
    exact ⟨hcr.1.subset hsub, (Set.ncard_le_ncard hsub hcr.1).trans hcr.2⟩
  have hmeas := measurable_ncard_of_closed_ne hgood Cpred hC_closed Gfun continuous_const (2 * n) hfin
  have hmeas' : Measurable ((goodAng ×ˢ Set.univ).indicator (Function.uncurry fun (θ h : ℝ) =>
      (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) '' {w : ℂ | w.im = 0 ∧ |w.re| ≤ 3}}).ncard : ℝ))) := by
    convert hmeas using 1; congr 1; ext ⟨θ, h⟩; simp [Cpred, Gfun, Function.uncurry, Mb_image_Ib hτ]
  let R₀ : ℝ := max 1 (1 + (1 / τ) + ∑ j ∈ Finset.range n, ‖Q.coeff j‖)
  have hR₀ : 0 ≤ R₀ := le_trans zero_le_one (le_max_left _ _)
  refine goodInt_of_bounded_compact hae_good hmeas' (Nat.cast_nonneg (2 * n)) hR₀ ?_ ?_
  · intro θ hθ h
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hle : ({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) ''
          {w : ℂ | w.im = 0 ∧ |w.re| ≤ 3}}).ncard ≤ 2 * n := by
      simpa [Cpred, Gfun, Mb_image_Ib hτ] using (hfin (θ, h) hθ).2
    exact_mod_cast hle
  · intro θ _ h hh
    have hemp : {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        (fun w : ℂ => w / (1 - Complex.I * (τ : ℂ) * w)) ''
          {w : ℂ | w.im = 0 ∧ |w.re| ≤ 3}} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Mb_image_Ib hτ]
      rintro ⟨hwim, _⟩
      have hzn : R₀ ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        have himz : ((x : ℂ) + (h : ℂ) * Complex.I).im = h := by simp
        calc R₀ ≤ |h| := hh
          _ = |((x : ℂ) + (h : ℂ) * Complex.I).im| := by rw [himz]
          _ ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
      have hgt := poly_norm_gt_of_norm_ge hn Q hQ hdQ (by positivity : (0 : ℝ) ≤ 1 / τ) hzn
      have hle := norm_le_inv_of_im_eq_mul_norm_sq hτ hwim
      linarith
    rw [hemp, Set.ncard_empty, Nat.cast_zero]

end OMA.Erdos114R1H2R1H1R1H2R1H2R1H2R1H1R1H2

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  open Polynomial MeasureTheory Real OMA.Erdos114R1H2R1H1R1H2R1H2R1H2R1H1R1H2 in
  intro n hn τ F P hτ _ hFm hFd _ _ _ hflow
  have hn1 : 1 ≤ n := by omega
  have hP1 := hflow 1 ⟨zero_le_one, le_rfl⟩
  have hP1m : (P 1).Monic := hP1.1
  have hP1d : (P 1).natDegree = n := hP1.2.1
  have hXm : (X ^ n : ℂ[X]).Monic := Polynomial.monic_X_pow n
  have hXd : (X ^ n : ℂ[X]).natDegree = n := Polynomial.natDegree_X_pow n
  dsimp only
  set N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
    (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
  set D : (ℝ → ℝ → ℝ) → ℝ := fun g =>
    (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h
  set Rset : Set ℂ := {w | w.im = 0}
  set Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
  set Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
  set Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
  let goodAng : Set ℝ := {θ : ℝ | Real.sin ((n : ℝ) * θ) ≠ 0}
  have hgoodAng_meas : MeasurableSet goodAng := by
    have hcont : Continuous (fun θ : ℝ => Real.sin ((n : ℝ) * θ)) := by fun_prop
    exact (isClosed_eq hcont continuous_const).measurableSet.compl
  have hae_good : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)), θ ∈ goodAng := by
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
    have hset : {θ : ℝ | ¬(θ ∈ Set.Ioo (0 : ℝ) Real.pi → θ ∈ goodAng)} =
        goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi := by
      ext θ; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
    rw [hset]
    have hfin : (goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi).Finite := by
      have hsub : goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi ⊆
          (fun k : ℕ => (k : ℝ) * Real.pi / (n : ℝ)) '' (Finset.range n : Set ℕ) := by
        intro θ ⟨hsin0, h0, hpi⟩
        have hsin : Real.sin ((n : ℝ) * θ) = 0 := by simpa [goodAng] using hsin0
        obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hm_pos : 0 < m := by
          by_contra hle; push Not at hle
          have : (m : ℝ) * Real.pi ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hle) Real.pi_pos.le
          nlinarith only [hm, h0, this, hn_pos]
        have hm_lt : m < (n : ℤ) := by
          by_contra hge; push Not at hge
          have : (n : ℝ) * Real.pi ≤ (m : ℝ) * Real.pi :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hge) Real.pi_pos.le
          nlinarith only [hm, hpi, this, hn_pos]
        refine ⟨m.toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
        have hm_cast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        dsimp only
        rw [hm_cast, hm, mul_div_cancel_left₀ _ hn_pos.ne']
      exact ((Finset.finite_toSet _).image _).subset hsub
    exact hfin.measure_zero _
  have hRset_union : Rset = Ib ∪ Jr := by
    ext w; simp only [Rset, Ib, Jr, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hw; rcases le_or_gt |w.re| 3 with h | h; exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
  have hIb_Jr_disj : Disjoint Ib Jr := by
    rw [Set.disjoint_left]; intro w h1 h2; linarith [h1.2, h2.2]
  have hMb_union : Mb '' Rset = (Mb '' Ib) ∪ (Mb '' Jr) := by
    rw [hRset_union, Set.image_union]
  have hMb_disj : Disjoint (Mb '' Ib) (Mb '' Jr) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
    have h12 : w₁ = w₂ := Mb_injOn_Rset hw₁.1 hw₂.1 heq.symm
    subst h12; linarith [hw₁.2, hw₂.2]
  have hN_split_Rset : ∀ (Q : ℂ[X]), Q.Monic → Q.natDegree = n → ∀ θ ∈ goodAng, ∀ h : ℝ,
      N Q Rset θ h = N Q Ib θ h + N Q Jr θ h := by
    intro Q hQm hQd θ hθ h
    have hp_ne : slicePolyR Q θ h ≠ 0 := by
      intro h0; have := slicePolyR_leading_coeff Q hQm hQd θ h
      rw [h0, Polynomial.coeff_zero] at this; exact hθ this.symm
    have hfin_R : ({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Rset}).Finite := by
      have hset : {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Rset} = {x : ℝ | (slicePolyR Q θ h).eval x = 0} := by
        ext x; simp [Rset, slicePolyR_eval]
      rw [hset]; exact (real_poly_roots_card_le _ hp_ne).1
    have hunion : {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Rset} =
        {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Ib} ∪
        {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Jr} := by
      ext x; simp [hRset_union]
    have hdisj : Disjoint
        {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Ib}
        {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Jr} := by
      rw [Set.disjoint_left]; intro x hx1 hx2
      exact Set.disjoint_left.mp hIb_Jr_disj hx1 hx2
    have hfin1 : ({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Ib}).Finite := hfin_R.subset (by rw [hunion]; exact Set.subset_union_left)
    have hfin2 : ({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Jr}).Finite := hfin_R.subset (by rw [hunion]; exact Set.subset_union_right)
    dsimp only [N]
    rw [hunion, Set.ncard_union_eq hdisj hfin1 hfin2, Nat.cast_add]
  have hN_split_Mb : ∀ (Q : ℂ[X]), Q.Monic → Q.natDegree = n → ∀ θ h : ℝ,
      N Q (Mb '' Rset) θ h = N Q (Mb '' Ib) θ h + N Q (Mb '' Jr) θ h := by
    intro Q hQm hQd θ h
    have hcr := circ_roots_finite_and_card_le hn1 Q hQm hQd hτ θ h
    have hfin_R : ({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Mb '' Rset}).Finite := by
      refine hcr.1.subset fun x hx => ?_
      have hx' := hx
      rw [Mb_image_Rset] at hx'
      exact hx'.1
    have hunion : {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Mb '' Rset} =
        {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Mb '' Ib} ∪
        {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Mb '' Jr} := by
      ext x; simp [hMb_union]
    have hdisj : Disjoint
        {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Mb '' Ib}
        {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Mb '' Jr} := by
      rw [Set.disjoint_left]; intro x hx1 hx2
      exact Set.disjoint_left.mp hMb_disj hx1 hx2
    have hfin1 : ({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Mb '' Ib}).Finite :=
      hfin_R.subset (by rw [hunion]; exact Set.subset_union_left)
    have hfin2 : ({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Mb '' Jr}).Finite :=
      hfin_R.subset (by rw [hunion]; exact Set.subset_union_right)
    dsimp only [N]
    rw [hunion, Set.ncard_union_eq hdisj hfin1 hfin2, Nat.cast_add]
  have hI_R_X := goodInt_Rset_deficit hn1 (X ^ n : ℂ[X]) hXm hXd hgoodAng_meas hae_good
  have hI_R_F := goodInt_Rset_deficit hn1 F hFm hFd hgoodAng_meas hae_good
  have hI_R_P1 := goodInt_Rset_deficit hn1 (P 1) hP1m hP1d hgoodAng_meas hae_good
  have hI_Ib_X := goodInt_Ib hn1 (X ^ n : ℂ[X]) hXm hXd hgoodAng_meas hae_good
  have hI_Ib_F := goodInt_Ib hn1 F hFm hFd hgoodAng_meas hae_good
  have hI_Ib_P1 := goodInt_Ib hn1 (P 1) hP1m hP1d hgoodAng_meas hae_good
  have hI_MbR_X := goodInt_Mb_Rset hn1 (X ^ n : ℂ[X]) hXm hXd hτ hgoodAng_meas hae_good
  have hI_MbR_P1 := goodInt_Mb_Rset hn1 (P 1) hP1m hP1d hτ hgoodAng_meas hae_good
  have hI_MbIb_X := goodInt_Mb_Ib hn1 (X ^ n : ℂ[X]) hXm hXd hτ hgoodAng_meas hae_good
  have hI_MbIb_P1 := goodInt_Mb_Ib hn1 (P 1) hP1m hP1d hτ hgoodAng_meas hae_good
  have hI_L1 : GoodInt goodAng (fun θ h => (n : ℝ) - N F Rset θ h) := hI_R_F
  have hI_L2 : GoodInt goodAng (fun θ h => N (X ^ n) (Mb '' Rset) θ h - N (P 1) (Mb '' Rset) θ h) :=
    hI_MbR_X.sub hae_good hI_MbR_P1
  have hI_R1 : GoodInt goodAng (fun θ h =>
      N (X ^ n) Ib θ h - N F Ib θ h - N (X ^ n) (Mb '' Ib) θ h + N (P 1) (Mb '' Ib) θ h) :=
    ((hI_Ib_X.sub hae_good hI_Ib_F).sub hae_good hI_MbIb_X).add hae_good hI_MbIb_P1
  have hI_R2 : GoodInt goodAng (fun θ h => N (P 1) Jr θ h - N F Jr θ h) := by
    refine ((hI_R_F.sub hae_good hI_R_P1).add hae_good (hI_Ib_F.sub hae_good hI_Ib_P1)).congr_good hae_good ?_
    intro θ hθ h
    have h1 := hN_split_Rset F hFm hFd θ hθ h
    have h2 := hN_split_Rset (P 1) hP1m hP1d θ hθ h
    linarith
  have hI_R3 : GoodInt goodAng (fun θ h =>
      N (X ^ n) Jr θ h - N (P 1) Jr θ h - N (X ^ n) (Mb '' Jr) θ h + N (P 1) (Mb '' Jr) θ h) := by
    have hJrXP : GoodInt goodAng (fun θ h => N (X ^ n) Jr θ h - N (P 1) Jr θ h) := by
      refine ((hI_R_P1.sub hae_good hI_R_X).add hae_good (hI_Ib_P1.sub hae_good hI_Ib_X)).congr_good hae_good ?_
      intro θ hθ h
      have h1 := hN_split_Rset (X ^ n) hXm hXd θ hθ h
      have h2 := hN_split_Rset (P 1) hP1m hP1d θ hθ h
      linarith
    have hMbJrX : GoodInt goodAng (fun θ h => N (X ^ n) (Mb '' Jr) θ h) := by
      refine (hI_MbR_X.sub hae_good hI_MbIb_X).congr_good hae_good ?_
      intro θ _ h
      have h1 := hN_split_Mb (X ^ n) hXm hXd θ h
      linarith
    have hMbJrP1 : GoodInt goodAng (fun θ h => N (P 1) (Mb '' Jr) θ h) := by
      refine (hI_MbR_P1.sub hae_good hI_MbIb_P1).congr_good hae_good ?_
      intro θ _ h
      have h1 := hN_split_Mb (P 1) hP1m hP1d θ h
      linarith
    exact (hJrXP.sub hae_good hMbJrX).add hae_good hMbJrP1
  have hD_add : ∀ f g : ℝ → ℝ → ℝ, GoodInt goodAng f → GoodInt goodAng g →
      D (fun θ h => f θ h + g θ h) = D f + D g := by
    intro f g hf hg
    dsimp only [D]
    rw [← mul_add, ← integral_add hf.2 hg.2]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hae_good] with θ hθ
    exact integral_add (hf.1 θ hθ) (hg.1 θ hθ)
  have hD_sub : ∀ f g : ℝ → ℝ → ℝ, GoodInt goodAng f → GoodInt goodAng g →
      D (fun θ h => f θ h - g θ h) = D f - D g := by
    intro f g hf hg
    dsimp only [D]
    rw [← mul_sub, ← integral_sub hf.2 hg.2]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hae_good] with θ hθ
    exact integral_sub (hf.1 θ hθ) (hg.1 θ hθ)
  rw [← hD_sub _ _ hI_L1 hI_L2, ← hD_add _ _ hI_R1 hI_R2,
    ← hD_add _ _ (hI_R1.add hae_good hI_R2) hI_R3]
  dsimp only [D]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hae_good] with θ hθ
  refine integral_congr_ae ?_
  have hae_h : ∀ᵐ h : ℝ ∂volume, h ≠ 0 := by
    rw [ae_iff]
    have hset : {h : ℝ | ¬ h ≠ 0} = {0} := by ext h; simp
    rw [hset]
    exact measure_singleton 0
  filter_upwards [hae_h] with h hh
  have hXn : N (X ^ n) Rset θ h = (n : ℝ) := by
    dsimp only [N, Rset]
    exact_mod_cast N_X_pow_Rset_eq_n hn1 hθ hh
  have hSX := hN_split_Rset (X ^ n) hXm hXd θ hθ h
  have hSF := hN_split_Rset F hFm hFd θ hθ h
  have hMX := hN_split_Mb (X ^ n) hXm hXd θ h
  have hMP := hN_split_Mb (P 1) hP1m hP1d θ h
  linarith
