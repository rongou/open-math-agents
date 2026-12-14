import OMAStatements.S_aist_compact_4d_shrinking_ricci_solitons
import Mathlib

-- Reduction aist-compact-4d-shrinking-ricci-solitons.R1 of Compact four-dimensional shrinking Ricci solitons: Einstein or Kahler?
-- Credit: @minimumnz

namespace OMA.R_aist_compact_4d_shrinking_ricci_solitons_R1

open Bundle Matrix
open scoped Bundle ContDiff Manifold
open OMA.S_aist_compact_4d_shrinking_ricci_solitons
  (Model4 basisVec partialDeriv metricInChart invMetricInChart christoffelInChart
   ricciInChart funInChart hessianInChart IsGradientShrinkingRicciSoliton
   IsEinstein endomInChart IsKahler)

/-!
Layer 1: Coordinate basis algebra on Euclidean 4-space, spectral trace contraction for
positive-definite matrices, and second-derivative local extremum inequalities.
-/

lemma basisVec_ofLp (i j : Fin 4) :
    (basisVec i).ofLp j = if j = i then (1 : ℝ) else 0 := by
  simp [basisVec]

lemma eq_sum_basisVec (v : Model4) :
    v = ∑ i : Fin 4, v.ofLp i • basisVec i := by
  ext j
  simp [basisVec_ofLp]

lemma linear_combo_basisVec_ofLp (c : Fin 4 → ℝ) (j : Fin 4) :
    (∑ i : Fin 4, c i • basisVec i).ofLp j = c j := by
  simp [basisVec_ofLp]

lemma linear_combo_basisVec_ne_zero {c : Fin 4 → ℝ} (hc : c ≠ 0) :
    (∑ i : Fin 4, c i • basisVec i) ≠ 0 := by
  intro h
  apply hc
  ext j
  have hj := congr_arg (fun v : Model4 => v.ofLp j) h
  simpa [linear_combo_basisVec_ofLp] using hj

lemma ofLp_sum_smul (c : Fin 4 → ℝ) (F : Fin 4 → Model4) (k : Fin 4) :
    (∑ l : Fin 4, c l • F l).ofLp k = ∑ l : Fin 4, (F l).ofLp k * c l := by
  simp [mul_comm]

lemma fderiv_apply_eq_sum_partialDeriv (φ : Model4 → ℝ) (y v : Model4) :
    fderiv ℝ φ y v = ∑ i : Fin 4, v.ofLp i * partialDeriv φ i y := by
  conv_lhs => rw [eq_sum_basisVec v]
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [ContinuousLinearMap.map_smul, smul_eq_mul]
  rfl

lemma fderiv_eq_zero_iff_forall_partialDeriv_zero (φ : Model4 → ℝ) (y : Model4) :
    fderiv ℝ φ y = 0 ↔ ∀ i : Fin 4, partialDeriv φ i y = 0 := by
  constructor
  · intro h i
    simp [partialDeriv, h]
  · intro h
    ext v
    rw [fderiv_apply_eq_sum_partialDeriv]
    simp [h]

lemma partialDeriv_const (c : ℝ) (i : Fin 4) (y : Model4) :
    partialDeriv (fun _ : Model4 => c) i y = 0 := by
  simp [partialDeriv]

lemma partialDeriv_partialDeriv_eq_snd_fderiv {φ : Model4 → ℝ} {y : Model4}
    (hφ : ContDiffAt ℝ 2 φ y) (j k : Fin 4) :
    partialDeriv (partialDeriv φ k) j y =
      fderiv ℝ (fderiv ℝ φ) y (basisVec j) (basisVec k) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ φ) y :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let Lk : (Model4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec k)
  have hcomp : HasFDerivAt (fun z => partialDeriv φ k z)
      (Lk.comp (fderiv ℝ (fderiv ℝ φ) y)) y := by
    change HasFDerivAt (Lk ∘ fderiv ℝ φ) (Lk.comp (fderiv ℝ (fderiv ℝ φ) y)) y
    exact Lk.hasFDerivAt.comp y hdf.hasFDerivAt
  change fderiv ℝ (fun z => partialDeriv φ k z) y (basisVec j) = _
  rw [hcomp.fderiv]
  rfl

lemma partialDeriv_comm {φ : Model4 → ℝ} {y : Model4}
    (hφ : ContDiffAt ℝ 2 φ y) (j k : Fin 4) :
    partialDeriv (partialDeriv φ k) j y = partialDeriv (partialDeriv φ j) k y := by
  rw [partialDeriv_partialDeriv_eq_snd_fderiv hφ j k,
      partialDeriv_partialDeriv_eq_snd_fderiv hφ k j]
  exact (hφ.isSymmSndFDerivAt (by simp)).eq (basisVec j) (basisVec k)

lemma isHermitian_entry_eq_sum_eigenvalues {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A.IsHermitian) (j k : Fin 4) :
    A j k = ∑ m : Fin 4,
      hA.eigenvalues m * (hA.eigenvectorBasis m).ofLp j * (hA.eigenvectorBasis m).ofLp k := by
  let eb := hA.eigenvectorBasis
  have hdecomp : basisVec k = ∑ m : Fin 4, ((eb m).ofLp k) • eb m := by
    conv_lhs => rw [← eb.sum_repr' (basisVec k)]
    refine Finset.sum_congr rfl ?_
    intro m _
    congr 1
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, basisVec_ofLp]
  have hvec : (basisVec k).ofLp = ∑ m : Fin 4, ((eb m).ofLp k) • (eb m).ofLp := by
    ext i
    have hi := congr_arg (fun v : Model4 => v.ofLp i) hdecomp
    simpa using hi
  have hAk : A j k = (A *ᵥ (basisVec k).ofLp) j := by
    simp [mulVec, dotProduct, basisVec_ofLp]
  rw [hAk, hvec, Matrix.mulVec_sum]
  simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl ?_
  intro m _
  have heig := congr_fun (hA.mulVec_eigenvectorBasis m) j
  simp only [Pi.smul_apply, smul_eq_mul] at heig
  rw [heig]
  ring

lemma sum_isHermitian_mul_eq_sum_eigenvalues {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A.IsHermitian) (B : Matrix (Fin 4) (Fin 4) ℝ) :
    ∑ j : Fin 4, ∑ k : Fin 4, A j k * B j k =
      ∑ m : Fin 4, hA.eigenvalues m *
        ((hA.eigenvectorBasis m).ofLp ⬝ᵥ (B *ᵥ (hA.eigenvectorBasis m).ofLp)) := by
  simp_rw [isHermitian_entry_eq_sum_eigenvalues hA, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext k
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro m _
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro k _
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

lemma sum_posDef_mul_nonneg {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A.PosDef) (hB : ∀ v : Fin 4 → ℝ, 0 ≤ v ⬝ᵥ (B *ᵥ v)) :
    0 ≤ ∑ j : Fin 4, ∑ k : Fin 4, A j k * B j k := by
  rw [sum_isHermitian_mul_eq_sum_eigenvalues hA.isHermitian B]
  refine Finset.sum_nonneg ?_
  intro m _
  exact mul_nonneg (le_of_lt (hA.eigenvalues_pos m)) (hB _)

lemma sum_posDef_mul_nonpos {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A.PosDef) (hB : ∀ v : Fin 4 → ℝ, v ⬝ᵥ (B *ᵥ v) ≤ 0) :
    ∑ j : Fin 4, ∑ k : Fin 4, A j k * B j k ≤ 0 := by
  rw [sum_isHermitian_mul_eq_sum_eigenvalues hA.isHermitian B]
  refine Finset.sum_nonpos ?_
  intro m _
  exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hA.eigenvalues_pos m)) (hB _)

lemma nsd_eq_zero_of_posDef_trace_zero {A H : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A.PosDef) (hH_symm : H.IsSymm)
    (hH_nsd : ∀ c : Fin 4 → ℝ, c ⬝ᵥ (H *ᵥ c) ≤ 0)
    (htr : ∑ j : Fin 4, ∑ k : Fin 4, A j k * H j k = 0) :
    H = 0 := by
  have hHerm : A.IsHermitian := hA.isHermitian
  rw [sum_isHermitian_mul_eq_sum_eigenvalues hHerm H] at htr
  let eb := hHerm.eigenvectorBasis
  have hdiag_zero : ∀ m : Fin 4, (eb m).ofLp ⬝ᵥ (H *ᵥ (eb m).ofLp) = 0 := by
    intro m
    have hnonpos : ∀ r ∈ (Finset.univ : Finset (Fin 4)),
        hHerm.eigenvalues r * ((eb r).ofLp ⬝ᵥ (H *ᵥ (eb r).ofLp)) ≤ 0 := by
      intro r _
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hA.eigenvalues_pos r)) (hH_nsd _)
    have hall := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp htr m (Finset.mem_univ m)
    exact (mul_eq_zero.mp hall).resolve_left (ne_of_gt (hA.eigenvalues_pos m))
  have hbilin_symm : ∀ u w : Fin 4 → ℝ, w ⬝ᵥ (H *ᵥ u) = u ⬝ᵥ (H *ᵥ w) := by
    intro u w
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    have hij : H j i = H i j := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hH_symm i) j
    rw [hij]
    ring
  have hmul_eb : ∀ (m : Fin 4) (w : Fin 4 → ℝ), (eb m).ofLp ⬝ᵥ (H *ᵥ w) = 0 := by
    intro m w
    let u := (eb m).ofLp
    let b := u ⬝ᵥ (H *ᵥ w)
    let a := w ⬝ᵥ (H *ᵥ w)
    have ha : a ≤ 0 := hH_nsd w
    have hpoly : ∀ t : ℝ, 2 * t * b + t ^ 2 * a ≤ 0 := by
      intro t
      have h1 := hH_nsd (u + t • w)
      have hexp : (u + t • w) ⬝ᵥ (H *ᵥ (u + t • w)) =
          (u ⬝ᵥ (H *ᵥ u)) + t * (u ⬝ᵥ (H *ᵥ w)) + t * (w ⬝ᵥ (H *ᵥ u)) +
            t ^ 2 * (w ⬝ᵥ (H *ᵥ w)) := by
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
          smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      rw [hexp, hdiag_zero m, hbilin_symm u w] at h1
      change 0 + t * b + t * b + t ^ 2 * a ≤ 0 at h1
      linarith
    by_cases ha0 : a = 0
    · have hb := hpoly b
      rw [ha0] at hb
      nlinarith
    · have ha_neg : a < 0 := lt_of_le_of_ne ha ha0
      have hb := hpoly (-b / a)
      have hid : 2 * (-b / a) * b + (-b / a) ^ 2 * a = -(b ^ 2 / a) := by
        field_simp [ha0]
        ring
      rw [hid] at hb
      have hdiv_nonneg : 0 ≤ b ^ 2 / a := by linarith
      have hb2_nonpos : b ^ 2 ≤ 0 := by
        by_contra hpos
        have hb2_pos : 0 < b ^ 2 := lt_of_not_ge hpos
        have hneg : b ^ 2 / a < 0 := div_neg_of_pos_of_neg hb2_pos ha_neg
        linarith
      nlinarith
  ext j k
  simp only [Matrix.zero_apply]
  have hdecomp : basisVec j = ∑ m : Fin 4, ((eb m).ofLp j) • eb m := by
    conv_lhs => rw [← eb.sum_repr' (basisVec j)]
    refine Finset.sum_congr rfl ?_
    intro m _
    congr 1
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, basisVec_ofLp]
  have hj_vec : (basisVec j).ofLp = ∑ m : Fin 4, ((eb m).ofLp j) • (eb m).ofLp := by
    ext l
    have hl := congr_arg (fun v : Model4 => v.ofLp l) hdecomp
    simpa using hl
  have hHjk : H j k = (basisVec j).ofLp ⬝ᵥ (H *ᵥ (basisVec k).ofLp) := by
    simp [dotProduct, mulVec, basisVec_ofLp]
  rw [hHjk, hj_vec, sum_dotProduct]
  refine Finset.sum_eq_zero ?_
  intro m _
  rw [smul_dotProduct, smul_eq_mul, hmul_eb m (basisVec k).ofLp, mul_zero]

lemma deriv2_nonpos_of_isLocalMax {g : ℝ → ℝ} (hmax : IsLocalMax g 0)
    (hg : ContDiffAt ℝ 2 g 0) :
    deriv (deriv g) 0 ≤ 0 := by
  by_contra hnot
  have hpos : 0 < deriv (deriv g) 0 := lt_of_not_ge hnot
  have hd0 : deriv g 0 = 0 := hmax.deriv_eq_zero
  have hdfg : DifferentiableAt ℝ (fderiv ℝ g) 0 :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdg : DifferentiableAt ℝ (deriv g) 0 := by
    have h_eq : deriv g = fun t => fderiv ℝ g t 1 := rfl
    rw [h_eq]
    exact hdfg.clm_apply (differentiableAt_const (1 : ℝ))
  have hhas : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 := hdg.hasDerivAt
  have hlim : Filter.Tendsto (slope (deriv g) 0)
      (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (nhds (deriv (deriv g) 0)) := by
    rw [hasDerivAt_iff_tendsto_slope] at hhas
    exact hhas.mono_left (nhdsWithin_mono 0 (fun x (hx : 0 < x) => ne_of_gt hx))
  have hev_pos : ∀ᶠ t in nhdsWithin 0 (Set.Ioi (0 : ℝ)), 0 < slope (deriv g) 0 t :=
    hlim.eventually (lt_mem_nhds hpos)
  have hg_diff_ev : ∀ᶠ t in nhds 0, DifferentiableAt ℝ g t :=
    (hg.eventually (by simp)).mono (fun t ht => ht.differentiableAt (by norm_num))
  rw [eventually_nhdsWithin_iff] at hev_pos
  have hcomb : ∀ᶠ t in nhds 0,
      (t ∈ Set.Ioi (0 : ℝ) → 0 < slope (deriv g) 0 t) ∧
      DifferentiableAt ℝ g t ∧ g t ≤ g 0 :=
    hev_pos.and (hg_diff_ev.and hmax)
  rw [Metric.eventually_nhds_iff] at hcomb
  rcases hcomb with ⟨ε, hε, hball⟩
  let t₀ : ℝ := ε / 2
  have ht₀_pos : 0 < t₀ := half_pos hε
  have ht₀_lt : t₀ < ε := half_lt_self hε
  have h_diff_on : ∀ x ∈ Set.Icc (0 : ℝ) t₀, DifferentiableAt ℝ g x := by
    intro x hx
    refine (hball (y := x) ?_).2.1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact lt_of_le_of_lt hx.2 ht₀_lt
  have h_cont_on : ContinuousOn g (Set.Icc 0 t₀) :=
    fun x hx => (h_diff_on x hx).continuousAt.continuousWithinAt
  have h_deriv_on : ∀ x ∈ Set.Ioo (0 : ℝ) t₀, HasDerivAt g (deriv g x) x :=
    fun x hx => (h_diff_on x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).hasDerivAt
  rcases exists_hasDerivAt_eq_slope g (deriv g) ht₀_pos h_cont_on h_deriv_on with ⟨c, hc, hslope⟩
  have hc_dist : dist c 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    exact lt_trans hc.2 ht₀_lt
  have hc_quot : 0 < slope (deriv g) 0 c := (hball hc_dist).1 hc.1
  rw [slope_def_field, hd0, sub_zero, sub_zero] at hc_quot
  have hderiv_c_pos : 0 < deriv g c := (div_pos_iff_of_pos_right hc.1).mp hc_quot
  rw [hslope] at hderiv_c_pos
  have hgt_pos : 0 < g t₀ - g 0 :=
    (div_pos_iff_of_pos_right (by simpa using ht₀_pos)).mp hderiv_c_pos
  have ht₀_dist : dist t₀ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact ht₀_lt
  have hle : g t₀ ≤ g 0 := (hball ht₀_dist).2.2
  linarith

lemma deriv2_nonneg_of_isLocalMin {g : ℝ → ℝ} (hmin : IsLocalMin g 0)
    (hg : ContDiffAt ℝ 2 g 0) :
    0 ≤ deriv (deriv g) 0 := by
  have hmax : IsLocalMax (fun t => -g t) 0 := hmin.neg
  have hng : ContDiffAt ℝ 2 (fun t => -g t) 0 := hg.neg
  have hle := deriv2_nonpos_of_isLocalMax hmax hng
  have hd1 : deriv (fun t => -g t) = fun t => -deriv g t := by
    ext t; exact deriv.neg
  have hd2 : deriv (deriv (fun t => -g t)) 0 = -deriv (deriv g) 0 := by
    rw [hd1]; exact deriv.neg
  linarith

lemma directional_deriv2_eq_quad {φ : Model4 → ℝ} {y : Model4}
    (hφ : ContDiffAt ℝ 2 φ y) (c : Fin 4 → ℝ) :
    let v : Model4 := ∑ i : Fin 4, c i • basisVec i
    deriv (deriv (fun t : ℝ => φ (y + t • v))) 0 =
      ∑ j : Fin 4, ∑ k : Fin 4, c j * partialDeriv (partialDeriv φ k) j y * c k := by
  intro v
  have hline : ContDiff ℝ 2 (fun t : ℝ => y + t • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hφ_ev : ∀ᶠ z in nhds y, ContDiffAt ℝ 2 φ z := hφ.eventually (by simp)
  have hline_cont : Continuous (fun t : ℝ => y + t • v) := hline.continuous
  have ht_ev : ∀ᶠ t : ℝ in nhds 0, ContDiffAt ℝ 2 φ (y + t • v) := by
    have h0 : (fun t : ℝ => y + t • v) 0 = y := by simp
    exact hline_cont.continuousAt.eventually (h0.symm ▸ hφ_ev)
  have hderiv1_ev : ∀ᶠ t : ℝ in nhds 0,
      deriv (fun s : ℝ => φ (y + s • v)) t =
        ∑ k : Fin 4, c k * partialDeriv φ k (y + t • v) := by
    filter_upwards [ht_ev] with t ht
    have hdiff_φ : DifferentiableAt ℝ φ (y + t • v) := ht.differentiableAt (by norm_num)
    have hhas_line : HasDerivAt (fun s : ℝ => y + s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v |>.const_add y
    have hcomp : HasDerivAt (fun s : ℝ => φ (y + s • v)) (fderiv ℝ φ (y + t • v) v) t :=
      hdiff_φ.hasFDerivAt.comp_hasDerivAt t hhas_line
    rw [hcomp.deriv, fderiv_apply_eq_sum_partialDeriv]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [linear_combo_basisVec_ofLp]
  have heq_deriv2 : deriv (deriv (fun s : ℝ => φ (y + s • v))) 0 =
      deriv (fun t : ℝ => ∑ k : Fin 4, c k * partialDeriv φ k (y + t • v)) 0 :=
    Filter.EventuallyEq.deriv_eq hderiv1_ev
  rw [heq_deriv2]
  have hdf : DifferentiableAt ℝ (fderiv ℝ φ) y :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hhas_line0 : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add y
  have hterm : ∀ k : Fin 4,
      HasDerivAt (fun t : ℝ => c k * partialDeriv φ k (y + t • v))
        (∑ j : Fin 4, c j * partialDeriv (partialDeriv φ k) j y * c k) 0 := by
    intro k
    let Lk : (Model4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec k)
    have hpk_diff : HasFDerivAt (fun z => partialDeriv φ k z)
        (Lk.comp (fderiv ℝ (fderiv ℝ φ) y)) y := by
      change HasFDerivAt (Lk ∘ fderiv ℝ φ) (Lk.comp (fderiv ℝ (fderiv ℝ φ) y)) y
      exact Lk.hasFDerivAt.comp y hdf.hasFDerivAt
    have hpk0 : HasFDerivAt (fun z => partialDeriv φ k z)
        (fderiv ℝ (partialDeriv φ k) y) y := by
      rw [← hpk_diff.fderiv] at hpk_diff
      exact hpk_diff
    have hcomp0 : HasDerivAt (fun t : ℝ => partialDeriv φ k (y + t • v))
        (fderiv ℝ (partialDeriv φ k) y v) 0 := by
      have hpk_at : HasFDerivAt (partialDeriv φ k) (fderiv ℝ (partialDeriv φ k) y)
          (y + (0 : ℝ) • v) := by
        simpa using hpk0
      exact hpk_at.comp_hasDerivAt 0 hhas_line0
    have hmul0 : HasDerivAt (fun t : ℝ => c k * partialDeriv φ k (y + t • v))
        (c k * fderiv ℝ (partialDeriv φ k) y v) 0 := hcomp0.const_mul (c k)
    have hval : c k * fderiv ℝ (partialDeriv φ k) y v =
        ∑ j : Fin 4, c j * partialDeriv (partialDeriv φ k) j y * c k := by
      rw [fderiv_apply_eq_sum_partialDeriv, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [linear_combo_basisVec_ofLp]
      ring
    rwa [hval] at hmul0
  have hsum : HasDerivAt (fun t : ℝ => ∑ k : Fin 4, c k * partialDeriv φ k (y + t • v))
      (∑ k : Fin 4, ∑ j : Fin 4, c j * partialDeriv (partialDeriv φ k) j y * c k) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hterm k)
  rw [hsum.deriv, Finset.sum_comm]

/-!
Layer 2: Chart linear isomorphism, metric positive-definiteness, 4D trace identity,
global extremum curvature inequalities, stationary Einstein theorem, Einstein scalar-curvature
obstruction, and Kahler endomorphism matrix identities.
-/

section ManifoldGeometry

variable (M : Type) [TopologicalSpace M] [ChartedSpace Model4 M]

lemma metricInChart_isSymm
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    (p : M) (y : Model4) :
    (metricInChart M p y).IsSymm := by
  ext i j
  simp only [metricInChart, Matrix.transpose_apply, Matrix.of_apply]
  exact real_inner_comm _ _

lemma metricInChart_comm
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    (p : M) (y : Model4) (i j : Fin 4) :
    metricInChart M p y i j = metricInChart M p y j i := by
  simpa [Matrix.transpose_apply] using congr_fun (congr_fun (metricInChart_isSymm M p y) j) i

lemma christoffelInChart_symm
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    (p : M) (k i j : Fin 4) (y : Model4) :
    christoffelInChart M p k i j y = christoffelInChart M p k j i y := by
  unfold christoffelInChart
  congr 1
  refine Finset.sum_congr rfl ?_
  intro l _
  congr 1
  have hfun : (fun z => metricInChart M p z i j) = (fun z => metricInChart M p z j i) := by
    ext z; exact metricInChart_comm M p z i j
  rw [hfun]
  ring

lemma mfderiv_extChartAt_comp_symm [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    (p : M) {y : Model4} (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) :
    (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) (extChartAt (𝓘(ℝ, Model4)) p)
      ((extChartAt (𝓘(ℝ, Model4)) p).symm y)).comp
      (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) (extChartAt (𝓘(ℝ, Model4)) p).symm y) =
      ContinuousLinearMap.id ℝ Model4 := by
  let e := extChartAt (𝓘(ℝ, Model4)) p
  have hq : e.symm y ∈ (chartAt Model4 p).source := by
    rw [← extChartAt_source (𝓘(ℝ, Model4)) p]
    exact e.map_target hy
  have h_open : IsOpen e.target := isOpen_extChartAt_target p
  have h_nhds : e.target ∈ nhds y := h_open.mem_nhds hy
  have hde : MDifferentiableAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e (e.symm y) :=
    (contMDiffAt_extChartAt' (n := ∞) hq).mdifferentiableAt (by simp)
  have hds : MDifferentiableAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm y :=
    ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt h_nhds).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp y hde hds
  rw [← hcomp]
  have heq : (e ∘ e.symm) =ᶠ[nhds y] (id : Model4 → Model4) := by
    filter_upwards [h_nhds] with z hz
    exact e.right_inv hz
  rw [heq.mfderiv_eq, mfderiv_id]
  rfl

lemma mfderiv_extChartAt_symm_comp [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    (p : M) {q : M} (hq : q ∈ (extChartAt (𝓘(ℝ, Model4)) p).source) :
    (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) (extChartAt (𝓘(ℝ, Model4)) p).symm
      (extChartAt (𝓘(ℝ, Model4)) p q)).comp
      (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) (extChartAt (𝓘(ℝ, Model4)) p) q) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓘(ℝ, Model4)) q) := by
  let e := extChartAt (𝓘(ℝ, Model4)) p
  have hy : e q ∈ e.target := e.map_source hq
  have hq_chart : q ∈ (chartAt Model4 p).source := by
    rwa [← extChartAt_source (𝓘(ℝ, Model4)) p]
  have h_nhds_q : e.source ∈ nhds q := (isOpen_extChartAt_source p).mem_nhds hq
  have h_nhds_y : e.target ∈ nhds (e q) := (isOpen_extChartAt_target p).mem_nhds hy
  have hde : MDifferentiableAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e q :=
    (contMDiffAt_extChartAt' (n := ∞) hq_chart).mdifferentiableAt (by simp)
  have hds : MDifferentiableAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm (e q) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt h_nhds_y).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp q hds hde
  rw [← hcomp]
  have heq : (e.symm ∘ e) =ᶠ[nhds q] (id : M → M) := by
    filter_upwards [h_nhds_q] with z hz
    exact e.left_inv hz
  rw [heq.mfderiv_eq, mfderiv_id]

lemma mfderiv_extChartAt_symm_injective [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    (p : M) {y : Model4} (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) :
    Function.Injective
      (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) (extChartAt (𝓘(ℝ, Model4)) p).symm y) := by
  intro u v huv
  have hid := mfderiv_extChartAt_comp_symm M p hy
  have h1 : (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) (extChartAt (𝓘(ℝ, Model4)) p)
      ((extChartAt (𝓘(ℝ, Model4)) p).symm y))
      ((mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) (extChartAt (𝓘(ℝ, Model4)) p).symm y) u) = u :=
    congr_arg (fun L => L u) hid
  have h2 : (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) (extChartAt (𝓘(ℝ, Model4)) p)
      ((extChartAt (𝓘(ℝ, Model4)) p).symm y))
      ((mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) (extChartAt (𝓘(ℝ, Model4)) p).symm y) v) = v :=
    congr_arg (fun L => L v) hid
  rw [← h1, ← h2, huv]

lemma metricInChart_posDef [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    (p : M) {y : Model4} (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) :
    (metricInChart M p y).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨metricInChart_isSymm M p y, ?_⟩
  intro c hc
  let e := extChartAt (𝓘(ℝ, Model4)) p
  let d := mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm y
  let v : Model4 := ∑ i : Fin 4, c i • basisVec i
  have hv : v ≠ 0 := linear_combo_basisVec_ne_zero hc
  have hdv : d v ≠ 0 := by
    intro h0
    apply hv
    apply mfderiv_extChartAt_symm_injective M p hy
    change d v = d 0
    rw [h0, map_zero]
  have hquad : star c ⬝ᵥ (metricInChart M p y *ᵥ c) = inner ℝ (d v) (d v) := by
    have hdv_sum : d v = ∑ i : Fin 4, c i • d (basisVec i) := by
      have h1 : d v = ∑ i : Fin 4, d (c i • basisVec i) :=
        map_sum (d : Model4 →L[ℝ] TangentSpace (𝓘(ℝ, Model4)) (e.symm y))
          (fun i => c i • basisVec i) Finset.univ
      rw [h1]
      refine Finset.sum_congr rfl ?_
      intro i _
      exact (d : Model4 →L[ℝ] TangentSpace (𝓘(ℝ, Model4)) (e.symm y)).map_smul (c i) (basisVec i)
    rw [hdv_sum, inner_sum]
    simp only [dotProduct, mulVec, star_trivial, metricInChart, Matrix.of_apply]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [real_inner_smul_left, real_inner_smul_right]
    have hinner : inner ℝ ((mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm y) (basisVec i))
        ((mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm y) (basisVec j)) =
        inner ℝ (d (basisVec j)) (d (basisVec i)) :=
      real_inner_comm _ _
    rw [hinner]
    ring
  rw [hquad, real_inner_self_eq_norm_sq]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hdv)

lemma invMetricInChart_posDef [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    (p : M) {y : Model4} (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) :
    (invMetricInChart M p y).PosDef :=
  (metricInChart_posDef M p hy).inv

lemma metricInChart_mul_invMetricInChart [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    (p : M) {y : Model4} (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) :
    metricInChart M p y * invMetricInChart M p y = 1 := by
  have hdet : 0 < (metricInChart M p y).det := (metricInChart_posDef M p hy).det_pos
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ne_of_gt hdet))

lemma invMetricInChart_mul_metricInChart [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    (p : M) {y : Model4} (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) :
    invMetricInChart M p y * metricInChart M p y = 1 := by
  have hdet : 0 < (metricInChart M p y).det := (metricInChart_posDef M p hy).det_pos
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (ne_of_gt hdet))

lemma sum_invMetricInChart_mul_metricInChart [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    (p : M) {y : Model4} (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) :
    ∑ j : Fin 4, ∑ k : Fin 4,
      invMetricInChart M p y j k * metricInChart M p y j k = (4 : ℝ) := by
  have hmul := invMetricInChart_mul_metricInChart M p hy
  have hrow : ∀ j : Fin 4,
      ∑ k : Fin 4, invMetricInChart M p y j k * metricInChart M p y j k = 1 := by
    intro j
    have h1 : ∑ k : Fin 4, invMetricInChart M p y j k * metricInChart M p y j k =
        (invMetricInChart M p y * metricInChart M p y) j j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [metricInChart_comm M p y j k]
    rw [h1, hmul, Matrix.one_apply_eq]
  simp [hrow]

lemma funInChart_contDiffAt [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) ∞ f)
    (p : M) {y : Model4} (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) :
    ContDiffAt ℝ 2 (funInChart M f p) y := by
  let e := extChartAt (𝓘(ℝ, Model4)) p
  have h_nhds : e.target ∈ nhds y := (isOpen_extChartAt_target p).mem_nhds hy
  have h_esymm : ContMDiffAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) ∞ e.symm y :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt h_nhds
  have hcomp : ContMDiffAt (𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) ∞ (f ∘ e.symm) y :=
    hf.contMDiffAt.comp y h_esymm
  exact (hcomp.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt

lemma hessianInChart_symm [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) ∞ f)
    (p : M) {y : Model4} (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) (j k : Fin 4) :
    hessianInChart M f p j k y = hessianInChart M f p k j y := by
  unfold hessianInChart
  rw [partialDeriv_comm (funInChart_contDiffAt M hf p hy) j k]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [christoffelInChart_symm M p l j k y]

lemma ricciInChart_symm_of_soliton [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    {f : M → ℝ} {lam : ℝ} (hsol : IsGradientShrinkingRicciSoliton M f lam)
    (p : M) (j k : Fin 4) :
    let y := extChartAt (𝓘(ℝ, Model4)) p p
    ricciInChart M p j k y = ricciInChart M p k j y := by
  intro y
  dsimp only [y]
  have hjk := hsol.2.2 p j k
  have hkj := hsol.2.2 p k j
  dsimp only at hjk hkj
  have hhess := hessianInChart_symm M hsol.1 p (mem_extChartAt_target p) j k
  have hmet := metricInChart_comm M p (extChartAt (𝓘(ℝ, Model4)) p p) j k
  rw [hhess, hmet] at hjk
  linarith

lemma soliton_trace_identity [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    {f : M → ℝ} {lam : ℝ} (hsol : IsGradientShrinkingRicciSoliton M f lam) (p : M) :
    let y := extChartAt (𝓘(ℝ, Model4)) p p
    (∑ j : Fin 4, ∑ k : Fin 4, invMetricInChart M p y j k * ricciInChart M p j k y) +
    (∑ j : Fin 4, ∑ k : Fin 4, invMetricInChart M p y j k * hessianInChart M f p j k y) =
      4 * lam := by
  intro y
  have hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target := mem_extChartAt_target p
  have hsum :
      (∑ j : Fin 4, ∑ k : Fin 4, invMetricInChart M p y j k * ricciInChart M p j k y) +
      (∑ j : Fin 4, ∑ k : Fin 4, invMetricInChart M p y j k * hessianInChart M f p j k y) =
      ∑ j : Fin 4, ∑ k : Fin 4,
        invMetricInChart M p y j k * (lam * metricInChart M p y j k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [← mul_add, hsol.2.2 p j k]
  rw [hsum]
  have hfactor :
      (∑ j : Fin 4, ∑ k : Fin 4,
        invMetricInChart M p y j k * (lam * metricInChart M p y j k)) =
      lam * (∑ j : Fin 4, ∑ k : Fin 4,
        invMetricInChart M p y j k * metricInChart M p y j k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  rw [hfactor, sum_invMetricInChart_mul_metricInChart M p hy]
  ring

lemma isLocalMax_funInChart_of_isMaxOn {f : M → ℝ} {p : M}
    (hmax : ∀ q : M, f q ≤ f p) :
    IsLocalMax (funInChart M f p) (extChartAt (𝓘(ℝ, Model4)) p p) := by
  let e := extChartAt (𝓘(ℝ, Model4)) p
  have h_nhds : e.target ∈ nhds (e p) :=
    (isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)
  filter_upwards [h_nhds] with z _
  simp only [funInChart]
  rw [e.left_inv (mem_extChartAt_source p)]
  exact hmax (e.symm z)

lemma isLocalMin_funInChart_of_isMinOn {f : M → ℝ} {p : M}
    (hmin : ∀ q : M, f p ≤ f q) :
    IsLocalMin (funInChart M f p) (extChartAt (𝓘(ℝ, Model4)) p p) := by
  let e := extChartAt (𝓘(ℝ, Model4)) p
  have h_nhds : e.target ∈ nhds (e p) :=
    (isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)
  filter_upwards [h_nhds] with z _
  simp only [funInChart]
  rw [e.left_inv (mem_extChartAt_source p)]
  exact hmin (e.symm z)

lemma laplacian_nonpos_of_isMax [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) ∞ f)
    {p : M} (hmax : ∀ q : M, f q ≤ f p) :
    let y := extChartAt (𝓘(ℝ, Model4)) p p
    (∀ i : Fin 4, partialDeriv (funInChart M f p) i y = 0) ∧
    ∑ j : Fin 4, ∑ k : Fin 4, invMetricInChart M p y j k * hessianInChart M f p j k y ≤ 0 := by
  intro y
  have hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target := mem_extChartAt_target p
  have hloc : IsLocalMax (funInChart M f p) y := isLocalMax_funInChart_of_isMaxOn M hmax
  have hgrad : ∀ i : Fin 4, partialDeriv (funInChart M f p) i y = 0 :=
    (fderiv_eq_zero_iff_forall_partialDeriv_zero _ _).mp hloc.fderiv_eq_zero
  refine ⟨hgrad, ?_⟩
  have hhess_eq : ∀ j k : Fin 4,
      hessianInChart M f p j k y = partialDeriv (partialDeriv (funInChart M f p) k) j y := by
    intro j k
    simp [hessianInChart, hgrad]
  let H : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun j k => hessianInChart M f p j k y)
  have hH_nsd : ∀ c : Fin 4 → ℝ, c ⬝ᵥ (H *ᵥ c) ≤ 0 := by
    intro c
    let v : Model4 := ∑ i : Fin 4, c i • basisVec i
    have hcd : ContDiffAt ℝ 2 (funInChart M f p) y := funInChart_contDiffAt M hf p hy
    have h1d_max : IsLocalMax (fun t : ℝ => funInChart M f p (y + t • v)) 0 := by
      have hcont : ContinuousAt (fun t : ℝ => y + t • v) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hlim : Filter.Tendsto (fun t : ℝ => y + t • v) (nhds 0) (nhds y) := by
        have h0 : y + (0 : ℝ) • v = y := by simp
        simpa [h0] using hcont.tendsto
      exact (hlim.eventually hloc).mono (fun t ht => by simpa using ht)
    have h1d_cd : ContDiffAt ℝ 2 (fun t : ℝ => funInChart M f p (y + t • v)) 0 := by
      have hline_cd : ContDiffAt ℝ 2 (fun t : ℝ => y + t • v) 0 :=
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
      exact ContDiffAt.comp (g := funInChart M f p) (f := fun t : ℝ => y + t • v) 0
        (by simpa using hcd) hline_cd
    have hd2 := deriv2_nonpos_of_isLocalMax h1d_max h1d_cd
    rw [directional_deriv2_eq_quad hcd c] at hd2
    have hquad_eq : c ⬝ᵥ (H *ᵥ c) =
        ∑ j : Fin 4, ∑ k : Fin 4,
          c j * partialDeriv (partialDeriv (funInChart M f p) k) j y * c k := by
      simp only [dotProduct, mulVec, H, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [hhess_eq j k]
      ring
    rwa [hquad_eq]
  exact sum_posDef_mul_nonpos (invMetricInChart_posDef M p hy) hH_nsd

lemma laplacian_nonneg_of_isMin [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) ∞ f)
    {p : M} (hmin : ∀ q : M, f p ≤ f q) :
    let y := extChartAt (𝓘(ℝ, Model4)) p p
    (∀ i : Fin 4, partialDeriv (funInChart M f p) i y = 0) ∧
    0 ≤ ∑ j : Fin 4, ∑ k : Fin 4, invMetricInChart M p y j k * hessianInChart M f p j k y := by
  intro y
  have hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target := mem_extChartAt_target p
  have hloc : IsLocalMin (funInChart M f p) y := isLocalMin_funInChart_of_isMinOn M hmin
  have hgrad : ∀ i : Fin 4, partialDeriv (funInChart M f p) i y = 0 :=
    (fderiv_eq_zero_iff_forall_partialDeriv_zero _ _).mp hloc.fderiv_eq_zero
  refine ⟨hgrad, ?_⟩
  have hhess_eq : ∀ j k : Fin 4,
      hessianInChart M f p j k y = partialDeriv (partialDeriv (funInChart M f p) k) j y := by
    intro j k
    simp [hessianInChart, hgrad]
  let H : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun j k => hessianInChart M f p j k y)
  have hH_psd : ∀ c : Fin 4 → ℝ, 0 ≤ c ⬝ᵥ (H *ᵥ c) := by
    intro c
    let v : Model4 := ∑ i : Fin 4, c i • basisVec i
    have hcd : ContDiffAt ℝ 2 (funInChart M f p) y := funInChart_contDiffAt M hf p hy
    have h1d_min : IsLocalMin (fun t : ℝ => funInChart M f p (y + t • v)) 0 := by
      have hcont : ContinuousAt (fun t : ℝ => y + t • v) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hlim : Filter.Tendsto (fun t : ℝ => y + t • v) (nhds 0) (nhds y) := by
        have h0 : y + (0 : ℝ) • v = y := by simp
        simpa [h0] using hcont.tendsto
      exact (hlim.eventually hloc).mono (fun t ht => by simpa using ht)
    have h1d_cd : ContDiffAt ℝ 2 (fun t : ℝ => funInChart M f p (y + t • v)) 0 := by
      have hline_cd : ContDiffAt ℝ 2 (fun t : ℝ => y + t • v) 0 :=
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
      exact ContDiffAt.comp (g := funInChart M f p) (f := fun t : ℝ => y + t • v) 0
        (by simpa using hcd) hline_cd
    have hd2 := deriv2_nonneg_of_isLocalMin h1d_min h1d_cd
    rw [directional_deriv2_eq_quad hcd c] at hd2
    have hquad_eq : c ⬝ᵥ (H *ᵥ c) =
        ∑ j : Fin 4, ∑ k : Fin 4,
          c j * partialDeriv (partialDeriv (funInChart M f p) k) j y * c k := by
      simp only [dotProduct, mulVec, H, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [hhess_eq j k]
      ring
    rwa [hquad_eq]
  exact sum_posDef_mul_nonneg (invMetricInChart_posDef M p hy) hH_psd

lemma pointwise_einstein_at_max_of_scalarCurv_le [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    {f : M → ℝ} {lam : ℝ} (hsol : IsGradientShrinkingRicciSoliton M f lam)
    {p : M} (hmax : ∀ q : M, f q ≤ f p)
    (hR_le : ∑ j : Fin 4, ∑ k : Fin 4,
      invMetricInChart M p (extChartAt (𝓘(ℝ, Model4)) p p) j k *
        ricciInChart M p j k (extChartAt (𝓘(ℝ, Model4)) p p) ≤ 4 * lam) :
    let y := extChartAt (𝓘(ℝ, Model4)) p p
    (∀ j k : Fin 4, hessianInChart M f p j k y = 0) ∧
    (∀ j k : Fin 4, ricciInChart M p j k y = lam * metricInChart M p y j k) := by
  intro y
  have hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target := mem_extChartAt_target p
  have hgrad_lap := laplacian_nonpos_of_isMax M hsol.1 hmax
  dsimp only at hgrad_lap
  have hgrad := hgrad_lap.1
  have hlap_le := hgrad_lap.2
  have htr := soliton_trace_identity M hsol p
  dsimp only at htr
  have hlap_zero : ∑ j : Fin 4, ∑ k : Fin 4,
      invMetricInChart M p y j k * hessianInChart M f p j k y = 0 := by
    dsimp only [y]
    linarith
  let H : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun j k => hessianInChart M f p j k y)
  have hH_symm : H.IsSymm := by
    ext j k
    simp only [H, Matrix.transpose_apply, Matrix.of_apply]
    exact hessianInChart_symm M hsol.1 p hy k j
  have hhess_eq : ∀ j k : Fin 4,
      hessianInChart M f p j k y = partialDeriv (partialDeriv (funInChart M f p) k) j y := by
    intro j k
    unfold hessianInChart
    have hzero_sum : ∑ l : Fin 4,
        christoffelInChart M p l j k y * partialDeriv (funInChart M f p) l y = 0 := by
      refine Finset.sum_eq_zero ?_
      intro l _
      have hl : partialDeriv (funInChart M f p) l y = 0 := hgrad l
      rw [hl, mul_zero]
    rw [hzero_sum, sub_zero]
  have hloc : IsLocalMax (funInChart M f p) y := isLocalMax_funInChart_of_isMaxOn M hmax
  have hH_nsd : ∀ c : Fin 4 → ℝ, c ⬝ᵥ (H *ᵥ c) ≤ 0 := by
    intro c
    let v : Model4 := ∑ i : Fin 4, c i • basisVec i
    have hcd : ContDiffAt ℝ 2 (funInChart M f p) y := funInChart_contDiffAt M hsol.1 p hy
    have h1d_max : IsLocalMax (fun t : ℝ => funInChart M f p (y + t • v)) 0 := by
      have hcont : ContinuousAt (fun t : ℝ => y + t • v) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hlim : Filter.Tendsto (fun t : ℝ => y + t • v) (nhds 0) (nhds y) := by
        have h0 : y + (0 : ℝ) • v = y := by simp
        simpa [h0] using hcont.tendsto
      exact (hlim.eventually hloc).mono (fun t ht => by simpa using ht)
    have h1d_cd : ContDiffAt ℝ 2 (fun t : ℝ => funInChart M f p (y + t • v)) 0 := by
      have hline_cd : ContDiffAt ℝ 2 (fun t : ℝ => y + t • v) 0 :=
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
      exact ContDiffAt.comp (g := funInChart M f p) (f := fun t : ℝ => y + t • v) 0
        (by simpa using hcd) hline_cd
    have hd2 := deriv2_nonpos_of_isLocalMax h1d_max h1d_cd
    rw [directional_deriv2_eq_quad hcd c] at hd2
    have hquad_eq : c ⬝ᵥ (H *ᵥ c) =
        ∑ j : Fin 4, ∑ k : Fin 4,
          c j * partialDeriv (partialDeriv (funInChart M f p) k) j y * c k := by
      simp only [dotProduct, mulVec, H, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [hhess_eq j k]
      ring
    rwa [hquad_eq]
  have hH_zero : H = 0 :=
    nsd_eq_zero_of_posDef_trace_zero (invMetricInChart_posDef M p hy) hH_symm hH_nsd hlap_zero
  have hhess0 : ∀ j k : Fin 4, hessianInChart M f p j k y = 0 := by
    intro j k
    simpa [H] using congr_fun (congr_fun hH_zero j) k
  refine ⟨hhess0, fun j k => ?_⟩
  have hsol_jk := hsol.2.2 p j k
  dsimp only at hsol_jk
  have hh0 := hhess0 j k
  dsimp only [y] at hh0 ⊢
  linarith

lemma isEinstein_of_isEmpty
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    (hemp : IsEmpty M) : IsEinstein M :=
  ⟨0, fun p => hemp.elim p⟩

lemma isEinstein_of_const_potential
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    {f : M → ℝ} {lam : ℝ} (hsol : IsGradientShrinkingRicciSoliton M f lam)
    (hconst : ∀ p q : M, f p = f q) :
    IsEinstein M := by
  refine ⟨lam, fun p j k => ?_⟩
  let y := extChartAt (𝓘(ℝ, Model4)) p p
  have hfun : funInChart M f p = fun _ : Model4 => f p := by
    ext z
    exact hconst ((extChartAt (𝓘(ℝ, Model4)) p).symm z) p
  have hp1 : ∀ l : Fin 4, partialDeriv (funInChart M f p) l = fun _ : Model4 => 0 := by
    intro l
    ext z
    rw [hfun, partialDeriv_const]
  have hhess : hessianInChart M f p j k y = 0 := by
    unfold hessianInChart
    rw [hp1 k, partialDeriv_const]
    simp [hp1]
  have hsol_eq := hsol.2.2 p j k
  dsimp only at hsol_eq
  linarith

lemma const_of_forall_partialDeriv_zero [ConnectedSpace M] [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) ∞ f)
    (hzero : ∀ (p : M) (i : Fin 4),
      partialDeriv (funInChart M f p) i (extChartAt (𝓘(ℝ, Model4)) p p) = 0) :
    ∀ p q : M, f p = f q := by
  intro p₀ q₀
  have hmfderiv_zero : ∀ q : M, mfderiv (𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) f q = 0 := by
    intro q
    let eq := extChartAt (𝓘(ℝ, Model4)) q
    let yq := eq q
    have hq_src : q ∈ eq.source := mem_extChartAt_source q
    have hyq_tgt : yq ∈ eq.target := mem_extChartAt_target q
    have h_nhds_y : eq.target ∈ nhds yq := (isOpen_extChartAt_target q).mem_nhds hyq_tgt
    have hds : MDifferentiableAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) eq.symm yq :=
      ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt h_nhds_y).mdifferentiableAt (by simp)
    have hdf : MDifferentiableAt (𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) f (eq.symm yq) := by
      rw [eq.left_inv hq_src]
      exact hf.contMDiffAt.mdifferentiableAt (by simp)
    have hchart_fderiv : fderiv ℝ (funInChart M f q) yq = 0 :=
      (fderiv_eq_zero_iff_forall_partialDeriv_zero _ _).mpr (hzero q)
    have hcomp_f : mfderiv (𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) (funInChart M f q) yq =
        (mfderiv (𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) f (eq.symm yq)).comp
        (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) eq.symm yq) :=
      mfderiv_comp yq hdf hds
    have hmf_eq_fd : mfderiv (𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) (funInChart M f q) yq =
        fderiv ℝ (funInChart M f q) yq :=
      mfderiv_eq_fderiv
    rw [hmf_eq_fd, hchart_fderiv, eq.left_inv hq_src] at hcomp_f
    have hinv := mfderiv_extChartAt_symm_comp M q hq_src
    ext v
    have hv : v = (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) eq.symm yq)
        ((mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) eq q) v) :=
      (congr_arg (fun L => L v) hinv).symm
    rw [hv]
    change ((mfderiv (𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) f q).comp
        (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) eq.symm yq))
        ((mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) eq q) v) = 0
    rw [← hcomp_f]
    rfl
  let S : Set M := {q : M | f q = f p₀}
  have hS_closed : IsClosed S := isClosed_eq hf.continuous continuous_const
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    let eq := extChartAt (𝓘(ℝ, Model4)) q
    let yq := eq q
    have hyq_tgt : yq ∈ eq.target := mem_extChartAt_target q
    have h_tgt_nhds : eq.target ∈ nhds yq := (isOpen_extChartAt_target q).mem_nhds hyq_tgt
    rcases Metric.mem_nhds_iff.mp h_tgt_nhds with ⟨r, hr_pos, hball_sub⟩
    let B := Metric.ball yq r
    have hB_open : IsOpen B := Metric.isOpen_ball
    have hB_conv : Convex ℝ B := convex_ball yq r
    have h_diff_B : DifferentiableOn ℝ (funInChart M f q) B := by
      intro z hz
      exact (funInChart_contDiffAt M hf q (hball_sub hz)).differentiableAt (by norm_num)
        |>.differentiableWithinAt
    have h_fderiv_B : ∀ z ∈ B, fderivWithin ℝ (funInChart M f q) B z = 0 := by
      intro z hz
      rw [fderivWithin_eq_fderiv (hB_open.uniqueDiffWithinAt hz)
        ((funInChart_contDiffAt M hf q (hball_sub hz)).differentiableAt (by norm_num))]
      have hz_tgt : z ∈ eq.target := hball_sub hz
      have h_nhds_z : eq.target ∈ nhds z := (isOpen_extChartAt_target q).mem_nhds hz_tgt
      have hds_z : MDifferentiableAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) eq.symm z :=
        ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt h_nhds_z).mdifferentiableAt (by simp)
      have hdf_z : MDifferentiableAt (𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) f (eq.symm z) :=
        hf.contMDiffAt.mdifferentiableAt (by simp)
      have hcomp_z := mfderiv_comp z hdf_z hds_z
      have hmf_eq : mfderiv (𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) (funInChart M f q) z =
          fderiv ℝ (funInChart M f q) z :=
        mfderiv_eq_fderiv
      change mfderiv (𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) (funInChart M f q) z = _ at hcomp_z
      rw [hmf_eq, hmfderiv_zero (eq.symm z), ContinuousLinearMap.zero_comp] at hcomp_z
      exact hcomp_z
    have h_pre_nhds : (eq ⁻¹' B ∩ eq.source) ∈ nhds q := by
      refine Filter.inter_mem ?_ ((isOpen_extChartAt_source q).mem_nhds (mem_extChartAt_source q))
      have hcont_eq : ContinuousAt eq q := continuousAt_extChartAt q
      exact hcont_eq.preimage_mem_nhds (hB_open.mem_nhds (Metric.mem_ball_self hr_pos))
    filter_upwards [h_pre_nhds] with x hx
    have hex_B : eq x ∈ B := hx.1
    have hyq_B : yq ∈ B := Metric.mem_ball_self hr_pos
    have hconst := hB_conv.is_const_of_fderivWithin_eq_zero h_diff_B h_fderiv_B hex_B hyq_B
    dsimp only [funInChart, yq, eq] at hconst
    rw [(extChartAt (𝓘(ℝ, Model4)) q).left_inv hx.2,
        (extChartAt (𝓘(ℝ, Model4)) q).left_inv (mem_extChartAt_source q)] at hconst
    change f x = f p₀
    have hfq : f q = f p₀ := hq
    rw [hconst, hfq]
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨p₀, rfl⟩
  have hq₀ : q₀ ∈ S := by rw [hS_univ]; trivial
  exact hq₀.symm

lemma scalarCurv_eq_four_lam_of_isEinstein
    [CompactSpace M] [Nonempty M] [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    {f : M → ℝ} {lam : ℝ} (hsol : IsGradientShrinkingRicciSoliton M f lam)
    (heinst : IsEinstein M) :
    ∀ p : M,
      let y := extChartAt (𝓘(ℝ, Model4)) p p
      ∑ j : Fin 4, ∑ k : Fin 4, invMetricInChart M p y j k * ricciInChart M p j k y =
        4 * lam := by
  rcases heinst with ⟨μ, hμ⟩
  have hR : ∀ p : M,
      let y := extChartAt (𝓘(ℝ, Model4)) p p
      ∑ j : Fin 4, ∑ k : Fin 4, invMetricInChart M p y j k * ricciInChart M p j k y = 4 * μ := by
    intro p y
    have hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target := mem_extChartAt_target p
    have hrew :
        (∑ j : Fin 4, ∑ k : Fin 4, invMetricInChart M p y j k * ricciInChart M p j k y) =
        μ * (∑ j : Fin 4, ∑ k : Fin 4, invMetricInChart M p y j k * metricInChart M p y j k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [hμ p j k]
      ring
    rw [hrew, sum_invMetricInChart_mul_metricInChart M p hy]
    ring
  rcases isCompact_univ.exists_isMaxOn Set.univ_nonempty hsol.1.continuous.continuousOn with
    ⟨p_max, _, hmax_on⟩
  rcases isCompact_univ.exists_isMinOn Set.univ_nonempty hsol.1.continuous.continuousOn with
    ⟨p_min, _, hmin_on⟩
  have hmax : ∀ q : M, f q ≤ f p_max := fun q => hmax_on (Set.mem_univ q)
  have hmin : ∀ q : M, f p_min ≤ f q := fun q => hmin_on (Set.mem_univ q)
  have hlap_max := (laplacian_nonpos_of_isMax M hsol.1 hmax).2
  have hlap_min := (laplacian_nonneg_of_isMin M hsol.1 hmin).2
  have htr_max := soliton_trace_identity M hsol p_max
  have htr_min := soliton_trace_identity M hsol p_min
  have hR_max := hR p_max
  have hR_min := hR p_min
  dsimp only at hlap_max hlap_min htr_max htr_min hR_max hR_min
  have hμ_eq : μ = lam := by linarith
  intro p
  dsimp only
  have hRp := hR p
  dsimp only at hRp
  rw [hRp, hμ_eq]

lemma endomInChart_sq_eq_neg_one [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    (J : (p : M) → TangentSpace (𝓘(ℝ, Model4)) p →L[ℝ] TangentSpace (𝓘(ℝ, Model4)) p)
    (hJ2 : ∀ (p : M) (v : TangentSpace (𝓘(ℝ, Model4)) p), J p (J p v) = -v)
    (p : M) {y : Model4} (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) :
    endomInChart M J p y * endomInChart M J p y = -1 := by
  let e := extChartAt (𝓘(ℝ, Model4)) p
  let q := e.symm y
  have hq_src : q ∈ e.source := e.map_target hy
  let dInv : Model4 →L[ℝ] TangentSpace (𝓘(ℝ, Model4)) q :=
    mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm y
  let dFwd : TangentSpace (𝓘(ℝ, Model4)) q →L[ℝ] Model4 :=
    mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e q
  have h_right : dFwd.comp dInv = ContinuousLinearMap.id ℝ Model4 :=
    mfderiv_extChartAt_comp_symm M p hy
  have h_left : dInv.comp dFwd = ContinuousLinearMap.id ℝ (TangentSpace (𝓘(ℝ, Model4)) q) := by
    have h := mfderiv_extChartAt_symm_comp M p hq_src
    have heq_y : e q = y := e.right_inv hy
    change (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm (e q)).comp dFwd = _ at h
    rwa [heq_y] at h
  ext k j
  simp only [Matrix.mul_apply, endomInChart, Matrix.of_apply]
  change ∑ l : Fin 4,
      (dFwd (J q (dInv (basisVec l)))).ofLp k *
      (dFwd (J q (dInv (basisVec j)))).ofLp l = (-1 : Matrix (Fin 4) (Fin 4) ℝ) k j
  let w : Model4 := dFwd (J q (dInv (basisVec j)))
  have hw_decomp : dInv w = J q (dInv (basisVec j)) :=
    congr_arg (fun L => L (J q (dInv (basisVec j)))) h_left
  have hsum_vec : ∑ l : Fin 4, w.ofLp l • basisVec l = w := (eq_sum_basisVec w).symm
  have hdInv_sum : J q (dInv (basisVec j)) = ∑ l : Fin 4, w.ofLp l • dInv (basisVec l) := by
    conv_lhs => rw [← hw_decomp, ← hsum_vec]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro l _
    exact dInv.map_smul (w.ofLp l) (basisVec l)
  have hJ_apply : dFwd (J q (J q (dInv (basisVec j)))) =
      ∑ l : Fin 4, w.ofLp l • dFwd (J q (dInv (basisVec l))) := by
    rw [hdInv_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [(J q).map_smul, dFwd.map_smul]
  have h_lhs : (∑ l : Fin 4, (dFwd (J q (dInv (basisVec l)))).ofLp k * w.ofLp l) =
      (dFwd (J q (J q (dInv (basisVec j))))).ofLp k := by
    rw [hJ_apply]
    exact (ofLp_sum_smul (fun l => w.ofLp l) (fun l => dFwd (J q (dInv (basisVec l)))) k).symm
  rw [h_lhs, hJ2 q (dInv (basisVec j)), map_neg]
  have hid_j : dFwd (dInv (basisVec j)) = basisVec j :=
    congr_arg (fun L => L (basisVec j)) h_right
  rw [hid_j]
  by_cases hkj : k = j
  · subst hkj
    simp [basisVec_ofLp]
  · simp [basisVec_ofLp, hkj, Matrix.one_apply_ne hkj]

lemma endomInChart_det_sq_eq_one [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    (J : (p : M) → TangentSpace (𝓘(ℝ, Model4)) p →L[ℝ] TangentSpace (𝓘(ℝ, Model4)) p)
    (hJ2 : ∀ (p : M) (v : TangentSpace (𝓘(ℝ, Model4)) p), J p (J p v) = -v)
    (p : M) {y : Model4} (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) :
    (endomInChart M J p y).det ^ 2 = 1 := by
  have hsq := congr_arg Matrix.det (endomInChart_sq_eq_neg_one M J hJ2 p hy)
  rw [Matrix.det_mul, Matrix.det_neg, Fintype.card_fin, Matrix.det_one] at hsq
  linarith

lemma endomInChart_metric_compat [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    (J : (p : M) → TangentSpace (𝓘(ℝ, Model4)) p →L[ℝ] TangentSpace (𝓘(ℝ, Model4)) p)
    (horth : ∀ (p : M) (u v : TangentSpace (𝓘(ℝ, Model4)) p),
      inner ℝ (J p u) (J p v) = inner ℝ u v)
    (p : M) {y : Model4} (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) :
    (endomInChart M J p y).transpose * metricInChart M p y * endomInChart M J p y =
      metricInChart M p y := by
  let e := extChartAt (𝓘(ℝ, Model4)) p
  let q := e.symm y
  have hq_src : q ∈ e.source := e.map_target hy
  let dInv : Model4 →L[ℝ] TangentSpace (𝓘(ℝ, Model4)) q :=
    mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm y
  let dFwd : TangentSpace (𝓘(ℝ, Model4)) q →L[ℝ] Model4 :=
    mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e q
  have h_left : dInv.comp dFwd = ContinuousLinearMap.id ℝ (TangentSpace (𝓘(ℝ, Model4)) q) := by
    have h := mfderiv_extChartAt_symm_comp M p hq_src
    have heq_y : e q = y := e.right_inv hy
    change (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm (e q)).comp dFwd = _ at h
    rwa [heq_y] at h
  have hJ_vec : ∀ i : Fin 4,
      J q (dInv (basisVec i)) =
        ∑ l : Fin 4, (endomInChart M J p y l i) • dInv (basisVec l) := by
    intro i
    let w : Model4 := dFwd (J q (dInv (basisVec i)))
    have hw : dInv w = J q (dInv (basisVec i)) :=
      congr_arg (fun L => L (J q (dInv (basisVec i)))) h_left
    have hsum_w : w = ∑ l : Fin 4, w.ofLp l • basisVec l := eq_sum_basisVec w
    rw [← hw]
    conv_lhs => rw [hsum_w]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro l _
    exact dInv.map_smul (w.ofLp l) (basisVec l)
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, metricInChart, Matrix.of_apply]
  change ∑ k : Fin 4,
      (∑ l : Fin 4, endomInChart M J p y l i * inner ℝ (dInv (basisVec l)) (dInv (basisVec k))) *
        endomInChart M J p y k j =
      inner ℝ (dInv (basisVec i)) (dInv (basisVec j))
  rw [← horth q (dInv (basisVec i)) (dInv (basisVec j))]
  conv_rhs => rw [hJ_vec i, hJ_vec j]
  rw [inner_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [sum_inner, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

end ManifoldGeometry

/-!
Layer 3: Clean two-hypothesis geometric split of compact 4D gradient shrinking Ricci solitons.
- H1 is the true elliptic subharmonic rigidity theorem on compact connected Riemannian
  4-manifolds (Hopf maximum principle / Bochner divergence identity): nonnegative Laplacian
  everywhere implies vanishing first partials everywhere, which by our unconditional stationary
  rigidity theorems settles the Einstein branch (`IsEinstein M`) for all solitons with
  `R <= 4 * lam` everywhere (including all constant-scalar-curvature solitons).
- H2 is the open Kahler classification of genuinely non-constant strictly super-threshold
  compact 4D gradient shrinking Ricci solitons (`f p_min < f p_max` and `R(p_pos) > 4 * lam`),
  where our unconditional obstruction `scalarCurv_eq_four_lam_of_isEinstein` rules out
  `IsEinstein M` completely, reducing the conclusion purely to `IsKahler M`.
-/

/-- Elliptic subharmonic rigidity on compact connected smooth Riemannian 4-manifolds:
every smooth function whose Riemannian Laplacian `g^{jk} (∇²f)_{jk}` is nonnegative at every
point has vanishing coordinate partial derivatives everywhere. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [Nonempty M]
    [ChartedSpace Model4 M] [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, Model4)) ∞ Model4
      (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    (f : M → ℝ),
    ContMDiff (𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) ∞ f →
    (∀ p : M,
      let y := extChartAt (𝓘(ℝ, Model4)) p p
      0 ≤ ∑ j : Fin 4, ∑ k : Fin 4,
        invMetricInChart M p y j k * hessianInChart M f p j k y) →
    ∀ (p : M) (i : Fin 4),
      partialDeriv (funInChart M f p) i (extChartAt (𝓘(ℝ, Model4)) p p) = 0

/-- Kahler classification of strictly super-threshold non-constant compact 4D gradient
shrinking Ricci solitons (whose strict scalar curvature overshoot `R(p_pos) > 4 * lam`
unconditionally precludes `IsEinstein M`). -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace Model4 M] [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, Model4)) ∞ Model4
      (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    (f : M → ℝ) (lam : ℝ),
    IsGradientShrinkingRicciSoliton M f lam →
    (∃ p_min p_max : M,
      (∀ q : M, f p_min ≤ f q) ∧
      (∀ q : M, f q ≤ f p_max) ∧
      f p_min < f p_max) →
    (∃ p_pos : M,
      let y := extChartAt (𝓘(ℝ, Model4)) p_pos p_pos
      4 * lam < ∑ j : Fin 4, ∑ k : Fin 4,
        invMetricInChart M p_pos y j k * ricciInChart M p_pos j k y) →
    IsKahler M

theorem main : H1 → H2 → type_of% @OMA.S_aist_compact_4d_shrinking_ricci_solitons.main := by
  intro hH1 hH2 M _ _ _ _ _ _ _ _ _ f lam hsol
  by_cases hne : Nonempty M
  · have : Nonempty M := hne
    by_cases hsuper : ∃ p_pos : M,
        let y := extChartAt (𝓘(ℝ, Model4)) p_pos p_pos
        4 * lam < ∑ j : Fin 4, ∑ k : Fin 4,
          invMetricInChart M p_pos y j k * ricciInChart M p_pos j k y
    · rcases isCompact_univ.exists_isMinOn Set.univ_nonempty hsol.1.continuous.continuousOn with
        ⟨p_min, _, hmin_on⟩
      rcases isCompact_univ.exists_isMaxOn Set.univ_nonempty hsol.1.continuous.continuousOn with
        ⟨p_max, _, hmax_on⟩
      have hmin : ∀ q : M, f p_min ≤ f q := fun q => hmin_on (Set.mem_univ q)
      have hmax : ∀ q : M, f q ≤ f p_max := fun q => hmax_on (Set.mem_univ q)
      have hlt : f p_min < f p_max := by
        refine lt_of_le_of_ne (hmin p_max) ?_
        intro heq
        have hconst : ∀ p q : M, f p = f q := by
          intro p q
          have hp_ge := hmin p
          have hp_le := hmax p
          have hq_ge := hmin q
          have hq_le := hmax q
          linarith
        have heinst : IsEinstein M := isEinstein_of_const_potential M hsol hconst
        rcases hsuper with ⟨p_pos, hp_pos⟩
        have hR4 := scalarCurv_eq_four_lam_of_isEinstein M hsol heinst p_pos
        dsimp only at hp_pos hR4
        linarith
      exact Or.inr (hH2 M f lam hsol ⟨p_min, p_max, hmin, hmax, hlt⟩ hsuper)
    · have hsub : ∀ p : M,
          let y := extChartAt (𝓘(ℝ, Model4)) p p
          0 ≤ ∑ j : Fin 4, ∑ k : Fin 4,
            invMetricInChart M p y j k * hessianInChart M f p j k y := by
        intro p y
        have hR_le : ∑ j : Fin 4, ∑ k : Fin 4,
            invMetricInChart M p y j k * ricciInChart M p j k y ≤ 4 * lam := by
          by_contra hgt
          exact hsuper ⟨p, lt_of_not_ge hgt⟩
        have htr := soliton_trace_identity M hsol p
        dsimp only at htr
        dsimp only [y] at hR_le ⊢
        linarith
      have hgrad0 := hH1 M f hsol.1 hsub
      have hconst := const_of_forall_partialDeriv_zero M hsol.1 hgrad0
      exact Or.inl (isEinstein_of_const_potential M hsol hconst)
  · exact Or.inl (isEinstein_of_isEmpty M (not_nonempty_iff.mp hne))

end OMA.R_aist_compact_4d_shrinking_ricci_solitons_R1
