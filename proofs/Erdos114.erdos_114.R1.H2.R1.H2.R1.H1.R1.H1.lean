import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1
namespace OMA.Erdos114H4

open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal Real

/- ## Section 1: Conjugated and Complexified Slice Polynomials -/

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

lemma slicePolyC_derivative (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyC G θ h).derivative =
      slicePolyC (C (Complex.exp ((θ : ℂ) * Complex.I)) * G.derivative) θ h := by
  apply Polynomial.funext
  intro w
  unfold slicePolyC
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub,
    Polynomial.derivative_comp, Polynomial.derivative_comp]
  have hst : star (w - (h : ℂ) * Complex.I) = star w + (h : ℂ) * Complex.I := by
    simp [star_sub, star_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, add_zero, sub_zero, eval_mul, eval_C, eval_sub, eval_comp,
    eval_add, eval_X, one_mul, polyConj_derivative, rotPoly_derivative_eval,
    polyConj_eval, rotPoly_eval, hst]

lemma slicePolyR_derivative (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyR G θ h).derivative =
      slicePolyR (C (Complex.exp ((θ : ℂ) * Complex.I)) * G.derivative) θ h := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  rw [← Polynomial.derivative_map, slicePolyR_map, slicePolyC_derivative, ← slicePolyR_map]

lemma slicePolyR_iterate_derivative (G : ℂ[X]) (θ h : ℝ) :
    ∀ k : ℕ, (Polynomial.derivative^[k] (slicePolyR G θ h)) =
      slicePolyR (C (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) * (Polynomial.derivative^[k] G)) θ h := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, slicePolyR_derivative]
    congr 1
    rw [Polynomial.derivative_C_mul, ← mul_assoc, ← C_mul, ← Complex.exp_add,
      Function.iterate_succ_apply']
    congr 2
    push_cast; ring

lemma slicePolyR_iterate_derivative_eval (G : ℂ[X]) (θ h : ℝ) (k : ℕ) (x : ℝ) :
    ((Polynomial.derivative^[k] (slicePolyR G θ h))).eval x =
      (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
        (Polynomial.derivative^[k] G).eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  rw [slicePolyR_iterate_derivative, slicePolyR_eval]
  simp [eval_mul, eval_C]

/- ## Section 2: Uniform Compact Support, Measurability, Sylvester Finiteness, and Height Selection -/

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

lemma setIntegral_lt_of_ae_lt {s : Set ℝ} (hs_pos : 0 < volume s)
    {f g : ℝ → ℝ} (hf : IntegrableOn f s) (hg : IntegrableOn g s)
    (hlt : ∀ᵐ x ∂volume.restrict s, f x < g x) :
    (∫ x in s, f x) < ∫ x in s, g x := by
  have hsub : 0 < ∫ x in s, (g x - f x) := by
    have hnn : 0 ≤ᵐ[volume.restrict s] fun x => g x - f x := hlt.mono fun _ hx => sub_nonneg.mpr hx.le
    rw [integral_pos_iff_support_of_nonneg_ae hnn (hg.sub hf)]
    have hsupp : Function.support (fun x => g x - f x) =ᵐ[volume.restrict s] Set.univ := by
      filter_upwards [hlt] with x hx
      exact propext (iff_true_intro (sub_ne_zero.mpr hx.ne'))
    rw [measure_congr hsupp, Measure.restrict_apply_univ]
    exact hs_pos
  rw [integral_sub hg hf] at hsub
  linarith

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

/-- Borel measurability of root count `y ↦ ({x : ℝ | F y x = 0}).ncard` for continuous `F`
whose zero sets are finite of size `≤ n` (away from a null set, or everywhere on `U`). -/
lemma measurableSet_ncard_ge {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Y → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) (m : ℕ) :
    MeasurableSet {y : Y | ∃ x : Fin m → ℝ, Function.Injective x ∧ ∀ i, F y (x i) = 0} := by
  have heq : {y : Y | ∃ x : Fin m → ℝ, Function.Injective x ∧ ∀ i, F y (x i) = 0} =
      ⋃ (M : ℕ) (q : ℕ), {y : Y | ∃ x : Fin m → ℝ,
        (∀ i, x i ∈ Set.Icc (-(M : ℝ)) (M : ℝ)) ∧
        (∀ i j : Fin m, i ≠ j → (1 : ℝ) / ((q : ℝ) + 1) ≤ |x i - x j|) ∧
        ∀ i, F y (x i) = 0} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨x, hinj, hx0⟩
      -- Choose M ≥ max |x i| and q large enough that 1/(q+1) ≤ min_{i≠j} |x i - x j|
      obtain ⟨M, hM⟩ := exists_nat_gt (∑ i : Fin m, |x i|)
      have hmin : ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin m, i ≠ j → δ ≤ |x i - x j| := by
        by_cases hemp : (Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2)).Nonempty
        · obtain ⟨p₀, hp₀, hminp⟩ := Finset.exists_min_image _ (fun p : Fin m × Fin m => |x p.1 - x p.2|) hemp
          have hpne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀).2
          refine ⟨|x p₀.1 - x p₀.2|, abs_pos.mpr (sub_ne_zero.mpr fun h => hpne (hinj h)), ?_⟩
          intro i j hij
          exact hminp (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
        · refine ⟨1, zero_lt_one, fun i j hij => absurd ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩ hemp⟩
      obtain ⟨δ, hδpos, hδ⟩ := hmin
      obtain ⟨q, hq⟩ := exists_nat_gt (1 / δ)
      refine ⟨M, q, x, fun i => ?_, fun i j hij => ?_, hx0⟩
      · have hle : |x i| ≤ ∑ k : Fin m, |x k| :=
          Finset.single_le_sum (f := fun k => |x k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        have habs : |x i| ≤ (M : ℝ) := le_trans hle hM.le
        exact abs_le.mp habs
      · have h1 : 1 / ((q : ℝ) + 1) ≤ δ := by
          rw [div_le_iff₀ (by positivity)]
          have h2 : 1 < (q : ℝ) * δ := (div_lt_iff₀ hδpos).mp hq
          nlinarith
        exact h1.trans (hδ i j hij)
    · rintro ⟨M, q, x, _, hsep, hx0⟩
      refine ⟨x, fun i j hij => ?_, hx0⟩
      by_contra hne
      have h1 := hsep i j hne
      rw [hij, sub_self, abs_zero] at h1
      have h2 : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
      linarith
  rw [heq]
  refine MeasurableSet.iUnion fun M => MeasurableSet.iUnion fun q => ?_
  apply IsClosed.measurableSet
  -- Projection of a closed subset of Y × K onto Y where K = (Icc (-M) M)^m is compact!
  let K : Set (Fin m → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-(M : ℝ)) (M : ℝ)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  let Cset : Set (Y × (Fin m → ℝ)) :=
    {p | p.2 ∈ K ∧ (∀ i j : Fin m, i ≠ j → (1 : ℝ) / ((q : ℝ) + 1) ≤ |p.2 i - p.2 j|) ∧
      ∀ i : Fin m, F p.1 (p.2 i) = 0}
  have hC_closed : IsClosed Cset := by
    have h1 : IsClosed {p : Y × (Fin m → ℝ) | p.2 ∈ K} :=
      hK.isClosed.preimage continuous_snd
    have h2 : IsClosed {p : Y × (Fin m → ℝ) | ∀ i j : Fin m, i ≠ j →
        (1 : ℝ) / ((q : ℝ) + 1) ≤ |p.2 i - p.2 j|} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact isClosed_le continuous_const
        (((continuous_apply i).comp continuous_snd).sub ((continuous_apply j).comp continuous_snd)).abs
    have h3 : IsClosed {p : Y × (Fin m → ℝ) | ∀ i : Fin m, F p.1 (p.2 i) = 0} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => ?_
      exact isClosed_eq (hF.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))
        continuous_const
    exact h1.inter (h2.inter h3)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let emb : Y × K → Y × (Fin m → ℝ) := fun p => (p.1, p.2.1)
  have hemb_cont : Continuous emb :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hS_closed : IsClosed (emb ⁻¹' Cset) := hC_closed.preimage hemb_cont
  have hproj : {y : Y | ∃ x : Fin m → ℝ,
      (∀ i, x i ∈ Set.Icc (-(M : ℝ)) (M : ℝ)) ∧
      (∀ i j : Fin m, i ≠ j → (1 : ℝ) / ((q : ℝ) + 1) ≤ |x i - x j|) ∧
      ∀ i, F y (x i) = 0} = Prod.fst '' (emb ⁻¹' Cset) := by
    ext y
    constructor
    · rintro ⟨x, h1, h2, h3⟩
      have hxK : x ∈ K := fun i _ => h1 i
      exact ⟨(y, ⟨x, hxK⟩), ⟨hxK, h2, h3⟩, rfl⟩
    · rintro ⟨⟨y', ⟨x, hxK⟩⟩, ⟨_, h2, h3⟩, hfst⟩
      dsimp at hfst; subst hfst
      exact ⟨x, fun i => hxK i (Set.mem_univ i), h2, h3⟩
  rw [hproj]
  exact isClosedMap_fst_of_compactSpace _ hS_closed

/-- Sylvester-matrix finiteness: for fixed `θ` with `sin(n*θ) ≠ 0`, only finitely many `h ∈ ℝ`
have `slicePolyR G θ h` sharing a root with its derivative (in particular, `D(θ, h) = 1` holds for
only finitely many `h`). -/
lemma slicePolyR_repeated_root_finite {n : ℕ} (hn : 2 ≤ n) (G : ℂ[X]) (hG : G.Monic)
    (hdG : G.natDegree = n) {θ : ℝ} (hsin : Real.sin ((n : ℝ) * θ) ≠ 0) :
    ({h : ℝ | ∃ x : ℝ, (slicePolyR G θ h).eval x = 0 ∧
      (slicePolyR G θ h).derivative.eval x = 0}).Finite := by
  -- Express coeff j of slicePolyR G θ h as a polynomial c_j(h) ∈ ℝ[X]!
  -- Notice (rotPoly G θ).comp (X + C (h * I)) has coeff j equal to
  --   ∑ r ∈ range (n + 1), (rotPoly G θ).coeff r * (r.choose j) * (h * I)^(r - j).
  -- Its imaginary part is a polynomial in h ∈ ℝ[X]!
  let P : ℂ[X] := rotPoly G θ
  let a : ℕ → ℝ[X] := fun j =>
    ∑ r ∈ Finset.range (n + 1),
      if j ≤ r then
        C (((P.coeff r * (r.choose j : ℂ) * Complex.I ^ (r - j)).im)) * X ^ (r - j)
      else 0
  have hcoeff_eq : ∀ (h : ℝ) (j : ℕ), (slicePolyR G θ h).coeff j = (a j).eval h := by
    intro h j
    -- Compute both via complex evaluation of (P.comp (X + C (h * I))).coeff j
    have hcomp_coeff : ∀ (Q : ℂ[X]) (u : ℂ), Q.natDegree ≤ n →
        (Q.comp (X + C u)).coeff j =
          ∑ r ∈ Finset.range (n + 1),
            if j ≤ r then Q.coeff r * (r.choose j : ℂ) * u ^ (r - j) else 0 := by
      intro Q u hQn
      have hQ : Q = ∑ r ∈ Finset.range (n + 1), C (Q.coeff r) * X ^ r := by
        simpa [Polynomial.C_mul_X_pow_eq_monomial] using
          Polynomial.as_sum_range' Q (n + 1) (Nat.lt_succ_of_le hQn)
      conv_lhs => rw [hQ]
      rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
      apply Finset.sum_congr rfl
      intro r _
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.coeff_C_mul, add_pow, Polynomial.finsetSum_coeff]
      have hterm_coeff : ∀ b : ℕ,
          (X ^ b * C u ^ (r - b) * (r.choose b : ℂ[X])).coeff j =
            if j = b then (r.choose b : ℂ) * u ^ (r - b) else 0 := by
        intro b
        rw [← Polynomial.C_pow, show (r.choose b : ℂ[X]) = C (r.choose b : ℂ) by simp,
          mul_assoc, ← C_mul, mul_comm (X ^ b), Polynomial.coeff_C_mul_X_pow]
        split_ifs <;> ring
      simp_rw [hterm_coeff]
      by_cases hjr : j ≤ r
      · rw [if_pos hjr, Finset.sum_eq_single j]
        · rw [if_pos rfl]; ring
        · intro b _ hbj; rw [if_neg (Ne.symm hbj)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjr)) hnot
      · rw [if_neg hjr, Finset.sum_eq_zero, mul_zero]
        intro b hb
        have hbj : j ≠ b := by have := Finset.mem_range.mp hb; omega
        rw [if_neg hbj]
    have hP_deg : P.natDegree ≤ n := (rotPoly_natDegree_le G θ).trans hdG.le
    have hmap := congrArg (fun q : ℂ[X] => q.coeff j) (slicePolyR_map G θ h)
    rw [Polynomial.coeff_map] at hmap
    have hc_im : (slicePolyR G θ h).coeff j = ((P.comp (X + C ((h : ℂ) * Complex.I))).coeff j).im := by
      have hsc : (slicePolyC G θ h).coeff j =
          ((P.comp (X + C ((h : ℂ) * Complex.I))).coeff j -
            star ((P.comp (X + C ((h : ℂ) * Complex.I))).coeff j)) / (2 * Complex.I) := by
        unfold slicePolyC
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, div_eq_inv_mul]
        congr 1; congr 1
        -- polyConj P comp (X - C (h*I)) = polyConj (P comp (X + C (h*I)))
        have hcj : (polyConj P).comp (X - C ((h : ℂ) * Complex.I)) =
            polyConj (P.comp (X + C ((h : ℂ) * Complex.I))) := by
          apply Polynomial.funext; intro w
          simp only [eval_comp, eval_sub, eval_X, eval_C, polyConj_eval, eval_add,
            star_sub, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
          congr 1; ring
        rw [hcj]; simp [polyConj]
      have h2 : (((slicePolyR G θ h).coeff j : ℝ) : ℂ) =
          (((P.comp (X + C ((h : ℂ) * Complex.I))).coeff j).im : ℂ) := by
        rw [show (((slicePolyR G θ h).coeff j : ℝ) : ℂ) = (slicePolyC G θ h).coeff j by simpa using hmap,
          hsc]
        set z := (P.comp (X + C ((h : ℂ) * Complex.I))).coeff j
        rw [Complex.star_def, Complex.sub_conj]
        have h2I : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
        field_simp [h2I]; push_cast; ring
      exact Complex.ofReal_injective h2
    rw [hc_im, hcomp_coeff P ((h : ℂ) * Complex.I) hP_deg]
    dsimp only [a]
    rw [Polynomial.eval_finsetSum, Complex.im_sum]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs with hjr
    · rw [mul_pow, eval_mul, eval_C, eval_pow, eval_X]
      have : (P.coeff r * (r.choose j : ℂ) * ((h : ℂ) ^ (r - j) * Complex.I ^ (r - j))).im =
          (P.coeff r * (r.choose j : ℂ) * Complex.I ^ (r - j)).im * h ^ (r - j) := by
        have hre : ((h : ℂ) ^ (r - j)) = ((h ^ (r - j) : ℝ) : ℂ) := by push_cast; rfl
        rw [show P.coeff r * (r.choose j : ℂ) * ((h : ℂ) ^ (r - j) * Complex.I ^ (r - j)) =
            (P.coeff r * (r.choose j : ℂ) * Complex.I ^ (r - j)) * ((h ^ (r - j) : ℝ) : ℂ) by
          rw [← hre]; ring]
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      exact this
    · simp
  -- Build the (2n - 1) × (2n - 1) Sylvester matrix M over ℝ[X]
  let m := 2 * n - 1
  have hm_eq : m = 2 * n - 1 := rfl
  let M : Matrix (Fin m) (Fin m) ℝ[X] := fun i j =>
    if i.val < n - 1 then
      -- Row i represents x^{n - 2 - i} * p(x), coeff of x^{2n - 2 - j} is a(n + i - j)
      if j.val ≤ n + i.val ∧ i.val ≤ j.val then a (n + i.val - j.val) else 0
    else
      -- Row (n - 1 + r) represents x^{n - 1 - r} * p'(x), coeff of x^{2n - 2 - j} is (n + r - j) * a(n + r - j)
      let r := i.val - (n - 1)
      if j.val ≤ n - 1 + r ∧ r ≤ j.val then C ((n + r - j.val : ℕ) : ℝ) * a (n + r - j.val) else 0
  let R : ℝ[X] := M.det
  -- Step A: If slicePolyR G θ h and its derivative share a root x, then R.eval h = 0
  have hroot_det : ∀ h : ℝ, (∃ x : ℝ, (slicePolyR G θ h).eval x = 0 ∧
      (slicePolyR G θ h).derivative.eval x = 0) → R.eval h = 0 := by
    rintro h ⟨x, hx0, hxd0⟩
    have hdet_eq : R.eval h = (M.map (Polynomial.evalRingHom h)).det := by
      dsimp only [R]
      exact (RingHom.map_det (Polynomial.evalRingHom h) M)
    rw [hdet_eq]
    -- Right kernel vector v j = x ^ (2*n - 2 - j)
    let v : Fin m → ℝ := fun j => x ^ (2 * n - 2 - j.val)
    have hv_ne : v ≠ 0 := by
      intro hv0
      have := congrFun hv0 ⟨2 * n - 2, by omega⟩
      simp [v] at this
    have hMv : (M.map (Polynomial.evalRingHom h)).mulVec v = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Polynomial.coe_evalRingHom,
        Pi.zero_apply, v]
      by_cases hi : i.val < n - 1
      · have hrow : ∀ j : Fin m, M i j =
            if j.val ≤ n + i.val ∧ i.val ≤ j.val then a (n + i.val - j.val) else 0 := fun j => by
          dsimp only [M]; exact if_pos hi
        simp_rw [hrow]
        -- Row i < n - 1: sum over j ∈ [i, i + n] of a(n + i - j)(h) * x^(2n - 2 - j) = x^(n - 2 - i) * p(x)
        have hsum2 : ∑ j : Fin m, (if j.val ≤ n + i.val ∧ i.val ≤ j.val then a (n + i.val - j.val) else 0).eval h *
            x ^ (2 * n - 2 - j.val) = x ^ (n - 2 - i.val) * (slicePolyR G θ h).eval x := by
          rw [← Finset.sum_filter_of_ne (p := fun j : Fin m => j.val ≤ n + i.val ∧ i.val ≤ j.val)]
          · rw [Polynomial.eval_eq_sum_range, slicePolyR_natDegree_eq G hG hdG hsin h, Finset.mul_sum]
            symm
            refine Finset.sum_bij (fun k hk => ⟨n + i.val - k, by
              have := Finset.mem_range.mp hk; omega⟩) ?_ ?_ ?_ ?_
            · intro k hk
              have hk' := Finset.mem_range.mp hk
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
            · intro k₁ hk₁ k₂ hk₂ heq
              have h1 := Finset.mem_range.mp hk₁
              have h2 := Finset.mem_range.mp hk₂
              have hval := congrArg Fin.val heq; dsimp at hval; omega
            · intro j hj
              have hcond := (Finset.mem_filter.mp hj).2
              refine ⟨n + i.val - j.val, Finset.mem_range.mpr (by omega), ?_⟩
              ext; dsimp; omega
            · intro k hk
              have hk' := Finset.mem_range.mp hk
              dsimp only
              rw [if_pos ⟨by omega, by omega⟩, show n + i.val - (n + i.val - k) = k by omega,
                ← hcoeff_eq h k]
              have hexp : 2 * n - 2 - (n + i.val - k) = (n - 2 - i.val) + k := by omega
              rw [hexp, pow_add]; ring
          · intro j _ hne
            by_contra hnot; apply hne; rw [if_neg hnot, eval_zero, zero_mul]
        rw [hsum2, hx0, mul_zero]
      · set r := i.val - (n - 1)
        have hrow : ∀ j : Fin m, M i j =
            if j.val ≤ n - 1 + r ∧ r ≤ j.val then
              C ((n + r - j.val : ℕ) : ℝ) * a (n + r - j.val) else 0 := fun j => by
          dsimp only [M, r]; exact if_neg hi
        simp_rw [hrow]
        -- Row i ≥ n - 1: r = i - (n - 1), sum = x^(n - 1 - r) * p'(x)
        have hsum2 : ∑ j : Fin m, (if j.val ≤ n - 1 + r ∧ r ≤ j.val then
            C ((n + r - j.val : ℕ) : ℝ) * a (n + r - j.val) else 0).eval h *
            x ^ (2 * n - 2 - j.val) = x ^ (n - 1 - r) * (slicePolyR G θ h).derivative.eval x := by
          rw [← Finset.sum_filter_of_ne (p := fun j : Fin m => j.val ≤ n - 1 + r ∧ r ≤ j.val)]
          · have hdp_deg : (slicePolyR G θ h).derivative.natDegree ≤ n - 1 := by
              exact (Polynomial.natDegree_derivative_le _).trans
                (by rw [slicePolyR_natDegree_eq G hG hdG hsin h])
            rw [Polynomial.eval_eq_sum_range' (n := n) (Nat.lt_of_le_of_lt hdp_deg (by omega)),
              Finset.mul_sum]
            symm
            refine Finset.sum_bij (fun k hk => ⟨n - 1 + r - k, by
              have := Finset.mem_range.mp hk; omega⟩) ?_ ?_ ?_ ?_
            · intro k hk
              have hk' := Finset.mem_range.mp hk
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
            · intro k₁ hk₁ k₂ hk₂ heq
              have h1 := Finset.mem_range.mp hk₁
              have h2 := Finset.mem_range.mp hk₂
              have hval := congrArg Fin.val heq; dsimp at hval; omega
            · intro j hj
              have hcond := (Finset.mem_filter.mp hj).2
              refine ⟨n - 1 + r - j.val, Finset.mem_range.mpr (by omega), ?_⟩
              ext; dsimp; omega
            · intro k hk
              have hk' := Finset.mem_range.mp hk
              dsimp only
              rw [if_pos ⟨by omega, by omega⟩, show n + r - (n - 1 + r - k) = k + 1 by omega,
                eval_mul, eval_C, ← hcoeff_eq h (k + 1), Polynomial.coeff_derivative]
              have hexp : 2 * n - 2 - (n - 1 + r - k) = (n - 1 - r) + k := by omega
              rw [hexp, pow_add]; push_cast; ring
          · intro j _ hne
            by_contra hnot; apply hne; rw [if_neg hnot, eval_zero, zero_mul]
        rw [hsum2, hxd0, mul_zero]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hMv⟩
  -- Step B: R ≠ 0 because at h₀ = 2 + ∑ ‖G.coeff j‖, slicePolyR G θ h₀ has n distinct real roots!
  have hR_ne : R ≠ 0 := by
    let h₀ : ℝ := 2 + ∑ j ∈ Finset.range n, ‖G.coeff j‖
    intro hR0
    have hdet0 : (M.map (Polynomial.evalRingHom h₀)).det = 0 := by
      have := congrArg (Polynomial.eval h₀) hR0
      rw [eval_zero] at this
      rwa [show R.eval h₀ = (M.map (Polynomial.evalRingHom h₀)).det from
        RingHom.map_det (Polynomial.evalRingHom h₀) M] at this
    -- Transpose has a nonzero vector w in its kernel: wᵀ * M(h₀) = 0
    have hdetT : (Matrix.transpose (M.map (Polynomial.evalRingHom h₀))).det = 0 := by
      rw [Matrix.det_transpose, hdet0]
    obtain ⟨w, hw_ne, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    -- Build polynomials U (deg < n - 1) and V (deg < n) from w!
    let p₀ := slicePolyR G θ h₀
    let U : ℝ[X] := ∑ i : Fin (n - 1), C (w ⟨i.val, by omega⟩) * X ^ (n - 2 - i.val)
    let V : ℝ[X] := ∑ r : Fin n, C (w ⟨n - 1 + r.val, by omega⟩) * X ^ (n - 1 - r.val)
    have hUV_zero : U * p₀ + V * p₀.derivative = 0 := by
      ext d
      rw [Polynomial.coeff_zero]
      by_cases hd : d < m
      · -- Coefficient of X^d equals ((M(h₀))ᵀ *ᵥ w) ⟨2*n - 2 - d⟩ = 0!
        let j : Fin m := ⟨2 * n - 2 - d, by omega⟩
        have hj0 := congrFun hMw j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
          Polynomial.coe_evalRingHom, Pi.zero_apply] at hj0
        have hcoeff_UV : (U * p₀ + V * p₀.derivative).coeff d =
            ∑ i : Fin m, (M i j).eval h₀ * w i := by
          rw [Polynomial.coeff_add]
          -- Compute LHS explicitly by expanding U and V
          have hU_mul' : (U * p₀).coeff d = ∑ i : Fin (n - 1),
              (if j.val ≤ n + i.val ∧ i.val ≤ j.val then (a (n + i.val - j.val)).eval h₀ else 0) *
                w ⟨i.val, by omega⟩ := by
            dsimp only [U]
            rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
            apply Finset.sum_congr rfl
            intro i _
            have hi' := i.isLt
            rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
            have hdeg_p0 : p₀.natDegree = n := slicePolyR_natDegree_eq G hG hdG hsin h₀
            by_cases hcond : j.val ≤ n + i.val ∧ i.val ≤ j.val
            · rw [if_pos (by dsimp [j] at hcond; omega), if_pos hcond, ← hcoeff_eq h₀]
              have heq : d - (n - 2 - i.val) = n + i.val - j.val := by dsimp [j]; omega
              rw [heq, mul_comm]
            · rw [if_neg hcond, zero_mul]
              by_cases hle : n - 2 - i.val ≤ d
              · rw [if_pos hle]
                have hgt : n < d - (n - 2 - i.val) := by dsimp [j] at hcond; omega
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
              · rw [if_neg hle, mul_zero]
          have hV_mul' : (V * p₀.derivative).coeff d = ∑ r : Fin n,
              (if j.val ≤ n - 1 + r.val ∧ r.val ≤ j.val then
                (C ((n + r.val - j.val : ℕ) : ℝ) * a (n + r.val - j.val)).eval h₀ else 0) *
                w ⟨n - 1 + r.val, by omega⟩ := by
            dsimp only [V]
            rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
            apply Finset.sum_congr rfl
            intro r _
            have hr' := r.isLt
            rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
            have hdeg_dp0 : p₀.derivative.natDegree ≤ n - 1 :=
              (Polynomial.natDegree_derivative_le p₀).trans
                (Nat.sub_le_sub_right (slicePolyR_natDegree_eq G hG hdG hsin h₀).le 1)
            by_cases hcond : j.val ≤ n - 1 + r.val ∧ r.val ≤ j.val
            · rw [if_pos (by dsimp [j] at hcond; omega), if_pos hcond, eval_mul, eval_C, ← hcoeff_eq h₀]
              have heq : d - (n - 1 - r.val) + 1 = n + r.val - j.val := by dsimp [j] at hcond ⊢; omega
              have hcast : ((d - (n - 1 - r.val) : ℕ) : ℝ) + 1 = ((n + r.val - j.val : ℕ) : ℝ) := by
                rw [← heq]; push_cast; ring
              rw [Polynomial.coeff_derivative, heq, ← hcast]; dsimp only [p₀]; ring
            · rw [if_neg hcond, zero_mul]
              by_cases hle : n - 1 - r.val ≤ d
              · rw [if_pos hle]
                have hgt : n - 1 < d - (n - 1 - r.val) := by dsimp [j] at hcond; omega
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
              · rw [if_neg hle, mul_zero]
          rw [hU_mul', hV_mul']
          -- Split ∑ i : Fin m into i < n - 1 and i ≥ n - 1!
          have hsplit : ∑ i : Fin m, (M i j).eval h₀ * w i =
              (∑ i : Fin (n - 1), (M ⟨i.val, by omega⟩ j).eval h₀ * w ⟨i.val, by omega⟩) +
              (∑ r : Fin n, (M ⟨n - 1 + r.val, by omega⟩ j).eval h₀ * w ⟨n - 1 + r.val, by omega⟩) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.val < n - 1)]
            congr 1
            · symm
              refine Finset.sum_bij (fun i _ => (⟨i.val, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
              · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
              · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
              · intro i hi
                exact ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
              · intro _ _; rfl
            · symm
              refine Finset.sum_bij (fun r _ => (⟨n - 1 + r.val, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
              · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
              · intro r₁ _ r₂ _ heq
                have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
              · intro i hi
                have hge : ¬ i.val < n - 1 := (Finset.mem_filter.mp hi).2
                have hilt := i.isLt
                refine ⟨⟨i.val - (n - 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
              · intro _ _; rfl
          rw [hsplit]
          congr 1
          · apply Finset.sum_congr rfl; intro i _
            dsimp only [M]; rw [if_pos i.isLt]
            split_ifs <;> simp
          · apply Finset.sum_congr rfl; intro r _
            dsimp only [M]
            rw [if_neg (by omega : ¬ (n - 1 + r.val < n - 1)), show n - 1 + r.val - (n - 1) = r.val by omega]
            split_ifs <;> simp
        rw [hcoeff_UV, hj0]
      · -- d ≥ 2n - 1: degree of U*p₀ + V*p₀' is ≤ 2n - 2 < d
        have hdeg_p0 : p₀.natDegree = n := slicePolyR_natDegree_eq G hG hdG hsin h₀
        have hU_deg : U.natDegree ≤ n - 2 :=
          Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
            (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
        have hV_deg : V.natDegree ≤ n - 1 :=
          Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ =>
            (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
        apply max_lt
        · exact lt_of_le_of_lt (Polynomial.natDegree_mul_le) (by omega)
        · exact lt_of_le_of_lt (Polynomial.natDegree_mul_le)
            (lt_of_le_of_lt (Nat.add_le_add hV_deg (Polynomial.natDegree_derivative_le p₀)) (by omega))
    -- Now p₀ has n distinct real roots, so p₀ and p₀.derivative have NO common root,
    -- hence every root of p₀ is a root of V, which forces V = 0 (since deg V < n = deg p₀)!
    have hp₀_deg : p₀.natDegree = n := slicePolyR_natDegree_eq G hG hdG hsin h₀
    have hp₀_ne : p₀ ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hp₀_deg; omega
    have hp₀_roots : ({x : ℝ | p₀.eval x = 0}).ncard = n :=
      slicePolyR_uniform_full_roots (by omega) G hG hdG hsin
        (by dsimp only [h₀]; rw [abs_of_pos]; positivity)
    -- Every root x of p₀ has p₀.derivative.eval x ≠ 0 (since p₀ has n distinct roots = deg p₀!)
    have hV_root : ∀ x : ℝ, p₀.eval x = 0 → V.eval x = 0 := by
      intro x hx
      have hdx : p₀.derivative.eval x ≠ 0 := by
        -- If p₀'(x) = 0, then (X - C x)^2 ∣ p₀, so p₀.roots has multiplicity ≥ 2 at x,
        -- hence p₀.roots.toFinset.card < p₀.roots.card ≤ n, contradicting ncard = n!
        intro hdx0
        have hfin := (real_poly_roots_card_le p₀ hp₀_ne).1
        have hcard_to : p₀.roots.toFinset.card = n := by
          have heq : hfin.toFinset = p₀.roots.toFinset := by
            ext y; simp [Set.Finite.mem_toFinset, Polynomial.mem_roots hp₀_ne]
          rw [← heq, ← Set.ncard_eq_toFinset_card _ hfin, hp₀_roots]
        have hmult2 : 2 ≤ p₀.roots.count x := by
          rw [Polynomial.count_roots]
          obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hx
          have hq0 : q.eval x = 0 := by
            have hd := congrArg (Polynomial.eval x) (congrArg Polynomial.derivative hq)
            simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
              Polynomial.derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X,
              eval_C, sub_self, zero_mul, add_zero] at hd
            linarith
          obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
          have hdvd2 : (X - C x) ^ 2 ∣ p₀ := ⟨r, by rw [hq, hr]; ring⟩
          exact (Polynomial.le_rootMultiplicity_iff hp₀_ne).mpr hdvd2
        have hsum_le : p₀.roots.toFinset.card + 1 ≤ p₀.roots.card := by
          have hxmem : x ∈ p₀.roots.toFinset :=
            Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp₀_ne).mpr hx)
          have hcard_sum : p₀.roots.card = ∑ y ∈ p₀.roots.toFinset, p₀.roots.count y :=
            (Multiset.toFinset_sum_count_eq p₀.roots).symm
          rw [hcard_sum, ← Finset.add_sum_erase _ _ hxmem]
          have hrest : (p₀.roots.toFinset.erase x).card ≤
              ∑ y ∈ p₀.roots.toFinset.erase x, p₀.roots.count y := by
            calc (p₀.roots.toFinset.erase x).card = ∑ _y ∈ p₀.roots.toFinset.erase x, 1 := by simp
              _ ≤ ∑ y ∈ p₀.roots.toFinset.erase x, p₀.roots.count y := by
                  apply Finset.sum_le_sum; intro y hy
                  exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hy))
          have hcer := Finset.card_erase_of_mem hxmem
          omega
        have hle_n : p₀.roots.card ≤ n := by rw [← hp₀_deg]; exact Polynomial.card_roots' p₀
        omega
      have h0 := congrArg (Polynomial.eval x) hUV_zero
      simp only [eval_add, eval_mul, eval_zero, hx, mul_zero, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_right hdx
    have hV0 : V = 0 := by
      by_contra hVne
      have hV_deg : V.natDegree ≤ n - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ =>
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
      have hle := (real_poly_roots_card_le V hVne).2
      have hsub : {x : ℝ | p₀.eval x = 0} ⊆ {x : ℝ | V.eval x = 0} := fun x hx => hV_root x hx
      have hnc := Set.ncard_le_ncard hsub (real_poly_roots_card_le V hVne).1
      rw [hp₀_roots] at hnc
      omega
    have hU0 : U = 0 := by
      rw [hV0, zero_mul, add_zero] at hUV_zero
      exact (mul_eq_zero.mp hUV_zero).resolve_right hp₀_ne
    -- U = 0 and V = 0 implies w = 0, contradicting hw_ne!
    apply hw_ne
    ext i
    simp only [Pi.zero_apply]
    have hilt := i.isLt
    by_cases hi : i.val < n - 1
    · have hc := congrArg (fun q : ℝ[X] => q.coeff (n - 2 - i.val)) hU0
      dsimp only [U] at hc
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
      rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin (n - 1))] at hc
      · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl] at hc
        exact hc
      · intro b _ hbi
        have hne : b.val ≠ i.val := fun h => hbi (Fin.ext h)
        have hblt := b.isLt
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · have hc := congrArg (fun q : ℝ[X] => q.coeff (n - 1 - (i.val - (n - 1)))) hV0
      dsimp only [V] at hc
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
      rw [Finset.sum_eq_single (⟨i.val - (n - 1), by omega⟩ : Fin n)] at hc
      · have hidx : (⟨n - 1 + (i.val - (n - 1)), by omega⟩ : Fin m) = i := by ext; dsimp; omega
        rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl] at hc
        simpa [hidx] using hc
      · intro b _ hbi
        have hne : b.val ≠ i.val - (n - 1) := fun h => hbi (Fin.ext h)
        have hblt := b.isLt
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
  -- Finally, the root set of R ≠ 0 is finite, and contains all repeated-root heights!
  exact (real_poly_roots_card_le R hR_ne).1.subset hroot_det

/-- For fixed `θ` with `sin (n * θ) ≠ 0`, any height `h` with no repeated real root has
`n - ncard` even (so `0` or `≥ 2`). -/
lemma slicePolyR_deficit_ge_two {n : ℕ} (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n)
    {θ : ℝ} (hsin : Real.sin ((n : ℝ) * θ) ≠ 0) {h : ℝ}
    (hno_rep : ¬ ∃ x : ℝ, (slicePolyR G θ h).eval x = 0 ∧
      (slicePolyR G θ h).derivative.eval x = 0)
    (hne : ({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard ≠ n) :
    2 ≤ n - ({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard := by
  let p := slicePolyR G θ h
  have hp_deg : p.natDegree = n := slicePolyR_natDegree_eq G hG hdG hsin h
  have hp_ne : p ≠ 0 := by
    intro h0
    have hlc := slicePolyR_leading_coeff G hG hdG θ h
    rw [show slicePolyR G θ h = 0 from h0, Polynomial.coeff_zero] at hlc
    exact hsin hlc.symm
  -- Over ℂ, p_C = p.map (algebraMap ℝ ℂ) splits with n roots (with multiplicity).
  -- Each real root has multiplicity 1 (by hno_rep), and non-real roots come in conjugate pairs!
  let pC : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hpC_deg : pC.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hp_deg]
  have hpC_card : pC.roots.card = n := by
    rw [← hpC_deg]; exact Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits pC) |>.symm
  -- Partition pC.roots into real roots (z.im = 0) and non-real roots (z.im ≠ 0)
  have hreal_part : (pC.roots.filter (fun z : ℂ => z.im = 0)).card =
      ({x : ℝ | p.eval x = 0}).ncard := by
    have hfin := (real_poly_roots_card_le p hp_ne).1
    rw [Set.ncard_eq_toFinset_card _ hfin]
    -- Every real root of pC has multiplicity 1
    have hnodup : (pC.roots.filter (fun z : ℂ => z.im = 0)).Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro z
      by_cases hz : z.im = 0
      · rw [Multiset.count_filter_of_pos (p := fun w : ℂ => w.im = 0) hz]
        by_contra hgt
        push Not at hgt
        have hz_eq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz]
        have hrm2 : 2 ≤ pC.rootMultiplicity z := by rwa [← Polynomial.count_roots]
        have hcnt_pos : 0 < pC.roots.count z := by omega
        have hpC_eval : ∀ r : ℝ, pC.eval (r : ℂ) = ((p.eval r : ℝ) : ℂ) := fun r => by
          dsimp only [pC]; rw [Polynomial.eval_map]
          simpa using (Polynomial.hom_eval₂ p (RingHom.id ℝ) (algebraMap ℝ ℂ) r).symm
        have hz_root : p.eval z.re = 0 := by
          have hr := (Polynomial.mem_roots (Polynomial.map_ne_zero hp_ne)).mp
            (Multiset.count_pos.mp hcnt_pos)
          rw [Polynomial.IsRoot, hz_eq, hpC_eval] at hr
          exact Complex.ofReal_injective hr
        have hdz_root : p.derivative.eval z.re = 0 := by
          have hdvd2 : (X - C z) ^ 2 ∣ pC :=
            (Polynomial.le_rootMultiplicity_iff (Polynomial.map_ne_zero hp_ne)).mp hrm2
          obtain ⟨q, hq⟩ := hdvd2
          have hd_eval : pC.derivative.eval z = 0 := by
            have hd := congrArg (Polynomial.eval z) (congrArg Polynomial.derivative hq)
            rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
              Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one] at hd
            simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C,
              sub_self] at hd
            norm_num at hd
            exact hd
          rw [hz_eq] at hd_eval
          have hdpC_eval : pC.derivative.eval (z.re : ℂ) = ((p.derivative.eval z.re : ℝ) : ℂ) := by
            dsimp only [pC]; rw [Polynomial.derivative_map, Polynomial.eval_map]
            simpa using (Polynomial.hom_eval₂ p.derivative (RingHom.id ℝ) (algebraMap ℝ ℂ) z.re).symm
          rw [hdpC_eval] at hd_eval
          exact Complex.ofReal_injective hd_eval
        exact hno_rep ⟨z.re, hz_root, hdz_root⟩
      · rw [Multiset.count_filter_of_neg (p := fun w : ℂ => w.im = 0) hz]; omega
    rw [← Multiset.toFinset_card_of_nodup hnodup]
    symm
    have hpC_eval : ∀ r : ℝ, pC.eval (r : ℂ) = ((p.eval r : ℝ) : ℂ) := fun r => by
      dsimp only [pC]; rw [Polynomial.eval_map]
      simpa using (Polynomial.hom_eval₂ p (RingHom.id ℝ) (algebraMap ℝ ℂ) r).symm
    apply Finset.card_bij (fun (x : ℝ) _ => (x : ℂ))
    · intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      rw [Multiset.mem_toFinset, Multiset.mem_filter, Polynomial.mem_roots (Polynomial.map_ne_zero hp_ne)]
      refine ⟨?_, Complex.ofReal_im x⟩
      change pC.eval (x : ℂ) = 0
      rw [hpC_eval, hx, Complex.ofReal_zero]
    · intro x₁ _ x₂ _ heq; exact Complex.ofReal_injective heq
    · intro z hz
      rw [Multiset.mem_toFinset, Multiset.mem_filter, Polynomial.mem_roots (Polynomial.map_ne_zero hp_ne)] at hz
      refine ⟨z.re, ?_, by apply Complex.ext <;> simp [hz.2]⟩
      rw [Set.Finite.mem_toFinset]
      have hz_eq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz.2]
      have h0 : pC.eval (z.re : ℂ) = 0 := by rw [← hz_eq]; exact hz.1
      rw [hpC_eval] at h0
      exact Complex.ofReal_injective h0
  -- Non-real roots split into im > 0 and im < 0, which are in bijection via star!
  have hconj_roots : pC.roots.map (starRingEnd ℂ) = pC.roots := by
    have hmap : pC.map (starRingEnd ℂ) = pC := by
      dsimp only [pC]
      rw [Polynomial.map_map]
      congr 1; ext x; simp
    conv_rhs => rw [← hmap]
    rw [Polynomial.roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective]
    rw [hpC_card, hpC_deg]
  have hpos_neg_eq : (pC.roots.filter (fun z : ℂ => 0 < z.im)).card =
      (pC.roots.filter (fun z : ℂ => z.im < 0)).card := by
    have h1 : (pC.roots.filter (fun z : ℂ => 0 < z.im)).map (starRingEnd ℂ) =
        (pC.roots.map (starRingEnd ℂ)).filter (fun z : ℂ => z.im < 0) := by
      rw [Multiset.filter_map]
      congr 1; ext z; simp
    rw [hconj_roots] at h1
    rw [← h1, Multiset.card_map]
  have hsum_card : pC.roots.card = (pC.roots.filter (fun z : ℂ => z.im = 0)).card +
      (pC.roots.filter (fun z : ℂ => 0 < z.im)).card +
      (pC.roots.filter (fun z : ℂ => z.im < 0)).card := by
    have h1 := Multiset.filter_add_not (fun z : ℂ => z.im = 0) pC.roots
    have h2 := Multiset.filter_add_not (fun z : ℂ => 0 < z.im) (pC.roots.filter (fun z : ℂ => ¬ z.im = 0))
    have h3 : (pC.roots.filter (fun z : ℂ => ¬ z.im = 0)).filter (fun z : ℂ => 0 < z.im) =
        pC.roots.filter (fun z : ℂ => 0 < z.im) := by
      rw [Multiset.filter_filter]; congr 1; ext z
      exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, ne_of_gt h⟩⟩
    have h4 : (pC.roots.filter (fun z : ℂ => ¬ z.im = 0)).filter (fun z : ℂ => ¬ 0 < z.im) =
        pC.roots.filter (fun z : ℂ => z.im < 0) := by
      rw [Multiset.filter_filter]; congr 1; ext z
      exact ⟨fun ⟨h1, h2⟩ => lt_of_le_of_ne (not_lt.mp h1) h2,
        fun h => ⟨not_lt.mpr h.le, ne_of_lt h⟩⟩
    have hc1 := congrArg Multiset.card h1
    have hc2 := congrArg Multiset.card h2
    rw [Multiset.card_add] at hc1 hc2
    rw [h3, h4] at hc2
    omega
  change ({x : ℝ | p.eval x = 0}).ncard ≠ n at hne
  change 2 ≤ n - ({x : ℝ | p.eval x = 0}).ncard
  omega

/-- Averaging + pigeonhole selection of a good angle `θ` and two zero-deficit heights `h₁, h₂`
of the same sign in `[3/100, 33/200]` or `[-33/200, -3/100]` with
`1 / (900 * k) ≤ h₁ - h₂ ≤ 9 / (200 * k)`. -/
lemma real_deficit_bridge {n k : ℕ} (hn : 256 ≤ n) (hk : 2 ≤ k)
    (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n)
    (hD : (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
      (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤ (4 : ℝ) / 5) :
    (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (n:ℝ≥0∞) - (({x : ℝ | (G.eval (Complex.exp ((θ:ℂ)*Complex.I)*
        ((x:ℂ)+(h:ℂ)*Complex.I))).im=0}.encard : ℝ≥0∞))) ≤ ENNReal.ofReal (4/5:ℝ) := by
  let R₀ : ℝ := 2 + ∑ j ∈ Finset.range n, ‖G.coeff j‖
  have hR₀_pos : 0 < R₀ := by
    have : 0 ≤ ∑ j ∈ Finset.range n, ‖G.coeff j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  let D : ℝ → ℝ → ℝ := fun θ h =>
    (n : ℝ) - (({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard : ℝ)
  have hD_eq : ∀ θ h, D θ h = (n : ℝ) -
      (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ) := by
    intro θ h; simp only [D, slicePolyR_eval]
  -- 1. Joint measurability of (θ, h) ↦ D θ h on {(θ, h) | sin(nθ) ≠ 0}
  let goodAng : Set ℝ := {θ : ℝ | Real.sin ((n : ℝ) * θ) ≠ 0}
  have hgoodAng_meas : MeasurableSet goodAng :=
    (isClosed_eq (Real.continuous_sin.comp (continuous_const.mul continuous_id)) continuous_const).isOpen_compl.measurableSet
  have hbadAng_null : volume (goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi) = 0 := by
    have hfin : (goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi).Finite := by
      have hsub : goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi ⊆
          (fun j : ℕ => (j : ℝ) * Real.pi / (n : ℝ)) '' (Finset.range (n + 1) : Set ℕ) := by
        intro θ ⟨hsin0, h0, hpi⟩
        simp only [goodAng, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hsin0
        rw [Real.sin_eq_zero_iff] at hsin0
        obtain ⟨m, hm⟩ := hsin0
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hm_pos : 0 < m := by
          by_contra hle; push Not at hle
          have : (m : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hle) Real.pi_pos.le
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
  -- Joint measurability of D_good(p) = indicator of (goodAng ×ˢ univ) * D
  let D_good : ℝ × ℝ → ℝ := fun p => if p.1 ∈ goodAng then D p.1 p.2 else 0
  have hD_good_meas : Measurable D_good := by
    -- For p.1 ∈ goodAng, ncard(p) = ∑ m ∈ Icc 1 n, indicator {m ≤ ncard}
    have hF_cont : Continuous (Function.uncurry fun p : ℝ × ℝ => fun x : ℝ =>
        (G.eval (Complex.exp ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I))).im) := by
      have hc1 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
          Complex.exp ((q.1.1 : ℂ) * Complex.I) * ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I)) := by
        fun_prop
      exact Complex.continuous_im.comp (G.continuous.comp hc1)
    have hncard_meas : ∀ m : ℕ, MeasurableSet
        {p : ℝ × ℝ | p.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard} := by
      intro m
      have heq : {p : ℝ × ℝ | p.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard} =
          (goodAng ×ˢ Set.univ) ∩ {p : ℝ × ℝ | ∃ x : Fin m → ℝ, Function.Injective x ∧
            ∀ i, (G.eval (Complex.exp ((p.1 : ℂ) * Complex.I) * ((x i : ℂ) + (p.2 : ℂ) * Complex.I))).im = 0} := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
          ← slicePolyR_eval]
        constructor
        · rintro ⟨hg, hge⟩
          refine ⟨hg, ?_⟩
          have hp_ne : slicePolyR G p.1 p.2 ≠ 0 := by
            intro h0; have := slicePolyR_leading_coeff G hG hdG p.1 p.2
            rw [h0, Polynomial.coeff_zero] at this; exact hg this.symm
          have hfin := (real_poly_roots_card_le _ hp_ne).1
          rw [Set.ncard_eq_toFinset_card _ hfin] at hge
          obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hge
          let e := t.equivFinOfCardEq ht_card
          refine ⟨fun i => (e.symm i).1, fun i j hij => e.symm.injective (Subtype.ext hij), fun i => ?_⟩
          have hmem := ht_sub (e.symm i).2
          exact (Set.Finite.mem_toFinset hfin).mp hmem
        · rintro ⟨hg, x, hinj, hx0⟩
          refine ⟨hg, ?_⟩
          have hp_ne : slicePolyR G p.1 p.2 ≠ 0 := by
            intro h0; have := slicePolyR_leading_coeff G hG hdG p.1 p.2
            rw [h0, Polynomial.coeff_zero] at this; exact hg this.symm
          have hfin := (real_poly_roots_card_le _ hp_ne).1
          have hsub : Set.range x ⊆ {r : ℝ | (slicePolyR G p.1 p.2).eval r = 0} := by
            rintro _ ⟨i, rfl⟩; exact hx0 i
          calc m = Nat.card (Fin m) := (Nat.card_fin m).symm
            _ = (Set.range x).ncard := (Set.ncard_range_of_injective hinj).symm
            _ ≤ ({r : ℝ | (slicePolyR G p.1 p.2).eval r = 0}).ncard := Set.ncard_le_ncard hsub hfin
      rw [heq]
      exact (hgoodAng_meas.prod MeasurableSet.univ).inter (measurableSet_ncard_ge hF_cont m)
    have hD_sum : D_good = fun p =>
        (goodAng ×ˢ Set.univ).indicator (fun _ => (n : ℝ)) p -
        ∑ m ∈ Finset.Icc 1 n,
          {p : ℝ × ℝ | p.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard}.indicator
            (fun _ => (1 : ℝ)) p := by
      ext p
      dsimp only [D_good, D]
      by_cases hg : p.1 ∈ goodAng
      · have hp_ne : slicePolyR G p.1 p.2 ≠ 0 := by
          intro h0; have := slicePolyR_leading_coeff G hG hdG p.1 p.2
          rw [h0, Polynomial.coeff_zero] at this; exact hg this.symm
        have hle_n : ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard ≤ n := by
          rw [← slicePolyR_natDegree_eq G hG hdG hg p.2]
          exact (real_poly_roots_card_le _ hp_ne).2
        set c := ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard
        rw [Set.indicator_of_mem (Set.mk_mem_prod hg (Set.mem_univ _))]
        have hsum_c : (∑ m ∈ Finset.Icc 1 n,
            {q : ℝ × ℝ | q.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G q.1 q.2).eval x = 0}).ncard}.indicator
              (fun _ => (1 : ℝ)) p) = (c : ℝ) := by
          calc ∑ m ∈ Finset.Icc 1 n, _
              = ∑ m ∈ Finset.Icc 1 n, if m ≤ c then (1 : ℝ) else 0 := by
                  apply Finset.sum_congr rfl; intro m _
                  by_cases hm : m ≤ c
                  · rw [Set.indicator_of_mem (show p ∈ {q : ℝ × ℝ | q.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G q.1 q.2).eval x = 0}).ncard} from ⟨hg, hm⟩), if_pos hm]
                  · rw [Set.indicator_of_notMem (fun h => hm h.2), if_neg hm]
            _ = ((Finset.Icc 1 n).filter (fun m => m ≤ c)).card := by simp
            _ = (Finset.Icc 1 c).card := by
                  congr 2; ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
                  constructor <;> intro h <;> omega
            _ = (c : ℝ) := by simp
        rw [hsum_c, if_pos hg]
      · rw [if_neg hg, Set.indicator_of_notMem (fun h => hg h.1)]
        have : ∑ m ∈ Finset.Icc 1 n,
            {q : ℝ × ℝ | q.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G q.1 q.2).eval x = 0}).ncard}.indicator
              (fun _ => (1 : ℝ)) p = 0 := by
          apply Finset.sum_eq_zero; intro m _
          rw [Set.indicator_of_notMem (fun h => hg h.1)]
        rw [this, sub_zero]
    rw [hD_sum]
    refine (measurable_const.indicator (hgoodAng_meas.prod MeasurableSet.univ)).sub ?_
    exact Finset.measurable_sum _ fun m _ => measurable_const.indicator (hncard_meas m)
  -- 2. Bounds on D_good: 0 ≤ D_good ≤ n, and D_good(θ, h) = 0 for |h| ≥ R₀!
  have hD_nonneg : ∀ θ h, θ ∈ goodAng → 0 ≤ D θ h := by
    intro θ h hg
    dsimp only [D]
    have hp_ne : slicePolyR G θ h ≠ 0 := by
      intro h0; have := slicePolyR_leading_coeff G hG hdG θ h
      rw [h0, Polynomial.coeff_zero] at this; exact hg this.symm
    have hle : ({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard ≤ n := by
      rw [← slicePolyR_natDegree_eq G hG hdG hg h]
      exact (real_poly_roots_card_le _ hp_ne).2
    have : (({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hle
    linarith
  have hD_supp : ∀ θ h, θ ∈ goodAng → R₀ ≤ |h| → D θ h = 0 := by
    intro θ h hg hh
    dsimp only [D]
    rw [slicePolyR_uniform_full_roots (by omega) G hG hdG hg hh, sub_self]
  -- 3. Integrability of θ ↦ ∫ h, D θ h on Ioo 0 π, and averaging to find good θ!
  have hInt_slice' : ∀ θ ∈ goodAng, Integrable (D θ) volume := by
    intro θ hg
    have hmeas : Measurable (D θ) := by
      have : D θ = fun h => D_good (θ, h) := by ext h; simp [D_good, hg]
      rw [this]; exact hD_good_meas.comp (measurable_const.prodMk measurable_id)
    have hdom : Integrable ((Set.Icc (-R₀) R₀).indicator (fun _ : ℝ => (n : ℝ))) volume :=
      (integrableOn_const (by simp [Real.volume_Icc] : volume (Set.Icc (-R₀) R₀) ≠ ⊤)).integrable_indicator measurableSet_Icc
    refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hD_nonneg θ h hg)]
    by_cases hh : h ∈ Set.Icc (-R₀) R₀
    · rw [Set.indicator_of_mem hh]; dsimp only [D]
      linarith [Nat.cast_nonneg (α := ℝ) ({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard]
    · rw [Set.indicator_of_notMem hh]
      have habs : R₀ ≤ |h| := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hh
        rcases hh with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hD_supp θ h hg habs]
  have hphi_meas : Measurable (fun θ : ℝ => ∫ h : ℝ, D_good (θ, h)) :=
    hD_good_meas.stronglyMeasurable.integral_prod_right.measurable
  have hphi_ae : (fun θ : ℝ => ∫ h : ℝ, D θ h) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) Real.pi)]
      (fun θ : ℝ => ∫ h : ℝ, D_good (θ, h)) := by
    have hae : ∀ᵐ θ ∂volume.restrict (Set.Ioo (0 : ℝ) Real.pi), θ ∈ goodAng := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      have : {θ : ℝ | ¬ (θ ∈ Set.Ioo (0 : ℝ) Real.pi → θ ∈ goodAng)} =
          goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi := by ext θ; simp; tauto
      rw [ae_iff, this]; exact hbadAng_null
    filter_upwards [hae] with θ hg
    congr 1; ext h; simp [D_good, hg]
  have hphi_bound : ∀ θ ∈ goodAng, ∫ h : ℝ, D θ h ≤ (n : ℝ) * (2 * R₀) := by
    intro θ hg
    have hdom : Integrable ((Set.Icc (-R₀) R₀).indicator (fun _ : ℝ => (n : ℝ))) volume :=
      (integrableOn_const (by simp [Real.volume_Icc] : volume (Set.Icc (-R₀) R₀) ≠ ⊤)).integrable_indicator measurableSet_Icc
    calc ∫ h : ℝ, D θ h
        ≤ ∫ h : ℝ, (Set.Icc (-R₀) R₀).indicator (fun _ : ℝ => (n : ℝ)) h := by
            apply integral_mono (hInt_slice' θ hg) hdom
            intro h
            by_cases hh : h ∈ Set.Icc (-R₀) R₀
            · rw [Set.indicator_of_mem hh]; dsimp only [D]
              linarith [Nat.cast_nonneg (α := ℝ) ({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard]
            · rw [Set.indicator_of_notMem hh]
              have habs : R₀ ≤ |h| := by
                simp only [Set.mem_Icc, not_and_or, not_le] at hh
                rcases hh with hlt | hgt
                · rw [abs_of_neg (by linarith)]; linarith
                · rw [abs_of_pos (by linarith)]; linarith
              rw [hD_supp θ h hg habs]
      _ = (n : ℝ) * (2 * R₀) := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
              Real.volume_real_Icc_of_le (by linarith)]
            ring
  have hphi_int : IntegrableOn (fun θ : ℝ => ∫ h : ℝ, D θ h) (Set.Ioo (0 : ℝ) Real.pi) := by
    have hdom : IntegrableOn (fun _ : ℝ => (n : ℝ) * (2 * R₀)) (Set.Ioo (0 : ℝ) Real.pi) :=
      integrableOn_const (by simp [Real.volume_Ioo])
    refine hdom.mono' (hphi_meas.aestronglyMeasurable.congr hphi_ae.symm) ?_
    have hae : ∀ᵐ θ ∂volume.restrict (Set.Ioo (0 : ℝ) Real.pi), θ ∈ goodAng := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      have : {θ : ℝ | ¬ (θ ∈ Set.Ioo (0 : ℝ) Real.pi → θ ∈ goodAng)} =
          goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi := by ext θ; simp; tauto
      rw [ae_iff, this]; exact hbadAng_null
    filter_upwards [hae] with θ hg
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (hD_nonneg θ · hg))]
    exact hphi_bound θ hg

  have hae : ∀ᵐ θ ∂volume.restrict (Set.Ioo (0 : ℝ) Real.pi), θ ∈ goodAng := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have : {θ : ℝ | ¬ (θ ∈ Set.Ioo (0 : ℝ) Real.pi → θ ∈ goodAng)} =
        goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi := by ext θ; simp; tauto
    rw [ae_iff, this]; exact hbadAng_null
  have hinner : ∀ᵐ θ : ℝ ∂volume.restrict (Set.Ioo (0 : ℝ) Real.pi),
      (∫⁻ h : ℝ, (n:ℝ≥0∞) - (({x : ℝ | (G.eval (Complex.exp ((θ:ℂ)*Complex.I)*
        ((x:ℂ)+(h:ℂ)*Complex.I))).im=0}.encard : ℝ≥0∞))) =
      ENNReal.ofReal (∫ h : ℝ, D θ h) := by
    filter_upwards [hae] with θ hg
    rw [ofReal_integral_eq_lintegral_ofReal (hInt_slice' θ hg) (ae_of_all _ fun h => hD_nonneg θ h hg)]
    apply lintegral_congr
    intro h
    have hp_ne : slicePolyR G θ h ≠ 0 := by
      intro h0; have he := slicePolyR_leading_coeff G hG hdG θ h
      rw [h0, Polynomial.coeff_zero] at he; exact hg he.symm
    have hf : {x : ℝ | (slicePolyR G θ h).eval x = 0}.Finite :=
      (real_poly_roots_card_le _ hp_ne).1
    simp_rw [← slicePolyR_eval]
    rw [← Set.Finite.cast_ncard_eq hf]
    simp [D, ENNReal.ofReal_sub _ (Nat.cast_nonneg _)]
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, lintegral_congr_ae hinner,
    ← ofReal_integral_eq_lintegral_ofReal hphi_int (hae.mono fun θ hg => integral_nonneg (hD_nonneg θ · hg))]
  have hval : (1/2:ℝ) * (∫ θ in Set.Ioo (0:ℝ) Real.pi, ∫ h : ℝ, D θ h) ≤ 4/5 := by
    simpa only [hD_eq] using hD
  have heq : (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2:ℝ) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2), ENNReal.ofReal_ofNat]
  rw [heq, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2)]
  exact ENNReal.ofReal_le_ofReal hval

end OMA.Erdos114H4

open Polynomial MeasureTheory Filter Set
open scoped ENNReal
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hn G hG hd hD
  simpa only [Nat.cast_zero,zero_mul,sub_zero,Complex.ofReal_zero,neg_zero,Complex.exp_zero,one_mul] using
    OMA.Erdos114H4.real_deficit_bridge (k:=2) hn (by decide) G hG hd hD
