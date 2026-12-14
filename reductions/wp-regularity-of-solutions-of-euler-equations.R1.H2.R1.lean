import OMAReductions.R_wp_regularity_of_solutions_of_euler_equations_R1

/-!
# Full Lie-Symmetry Normalization (`ℝ³ ⋊ O(3) × ℝ₊`) of 3D Incompressible Euler Regularity

Reduces `OMA.R_wp_regularity_of_solutions_of_euler_equations_R1.H2` (unit sup-norm initial data)
by quotienting out the remaining 7-parameter continuous symmetry group of the unforced 3D
incompressible Euler equations:

1. **Spatial translation invariance (`ℝ³`)**: shifts the attained unit-norm peak `x₀` to the
   origin `0`, yielding `‖u₀ 0‖ = 1`.
2. **Orthogonal rotational invariance (`O(3)`)**: constructs an explicit Householder linear
   isometry `R : Vec ≃ₗᵢ[ℝ] Vec` mapping `u₀ 0` to the first standard basis vector
   `e₀ = EuclideanSpace.single 0 1`, proving exact trace invariance of `divergence`,
   equivariance of `gradient` and `(v · ∇) v`, preservation of Schwartz decay norms, and
   measure preservation of `L²` kinetic energy.
3. **Spatial-temporal length-scale invariance (`ℝ₊`)**: establishes `0 < ∫ ‖u₀‖² < ∞` from
   Schwartz decay (`K = 2`) and continuity at the unit peak, then applies the exact rescaling
   `(v x t, p x t) ↦ (w (λ⁻¹ • x) (λ⁻¹ * t), q (λ⁻¹ • x) (λ⁻¹ * t))` with `λ = (∫ ‖u₀‖²)^(1/3)`
   to simultaneously pin `u₀ 0 = e₀`, `∀ x, ‖u₀ x‖ ≤ 1`, and exact unit kinetic energy
   `∫ x : Vec, ‖u₀ x‖ ^ 2 = 1`.

The resulting canonical unit-peak, origin-aligned, unit-energy data is split into:
* `H1`: compactly supported canonical initial data (`HasCompactSupport u₀`);
* `H2`: non-compactly supported Schwartz-decaying canonical initial data (`¬ HasCompactSupport u₀`).
-/

namespace OMA.R_wp_regularity_of_solutions_of_euler_equations_R1_H2_R1

noncomputable section

open OMA.S_wp_regularity_of_solutions_of_euler_equations MeasureTheory Set InnerProductSpace
open scoped ContDiff Pointwise

/-! ### Helper lemmas for slices, coordinates, and divergence -/

private lemma slice_space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Vec → ℝ → F)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) (Set.univ ×ˢ Set.Ici 0)) (s : ℝ) (hs : 0 ≤ s) :
    ContDiff ℝ ∞ (fun y => w y s) :=
  contDiffOn_univ.mp <| hw.comp (f := fun y : Vec => (y, s)) (s := Set.univ)
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨Set.mem_univ _, hs⟩)

private lemma slice_time {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Vec → ℝ → F)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) (Set.univ ×ˢ Set.Ici 0)) (x : Vec) :
    ContDiffOn ℝ ∞ (fun s => w x s) (Set.Ici 0) :=
  hw.comp (f := fun s : ℝ => (x, s)) (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ hs => ⟨Set.mem_univ _, hs⟩)

private lemma divergence_eq_sum_inner (f : Vec → Vec) (x : Vec) (hf : DifferentiableAt ℝ f x) :
    divergence f x = ∑ i : Fin 3,
      ⟪EuclideanSpace.single i (1 : ℝ), fderiv ℝ f x (EuclideanSpace.single i 1)⟫_ℝ := by
  unfold divergence
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfd : fderiv ℝ (fun y : Vec => f y i) x =
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).comp (fderiv ℝ f x) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  rw [hfd]
  change (fderiv ℝ f x (EuclideanSpace.single i 1)) i = _
  rw [EuclideanSpace.inner_single_left]
  simp

private lemma inner_single_basis (v : Vec) :
    v = ∑ i : Fin 3, ⟪EuclideanSpace.single i (1 : ℝ), v⟫_ℝ • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [EuclideanSpace.inner_single_left, Pi.single_apply]

/-! ### Explicit Householder reflection in `O(3)` mapping a unit vector to `e₀` -/

private lemma exists_linearIsometryEquiv_map_e0 (u : Vec) (hu : ‖u‖ = 1) :
    ∃ R : Vec ≃ₗᵢ[ℝ] Vec, R u = EuclideanSpace.single 0 1 := by
  set e0 : Vec := EuclideanSpace.single 0 (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  by_cases hue : u = e0
  · exact ⟨LinearIsometryEquiv.refl ℝ Vec, by simp [hue, e0]⟩
  · set d : Vec := u - e0
    have hd0 : d ≠ 0 := sub_ne_zero.mpr hue
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    set w : Vec := ‖d‖⁻¹ • d
    have hw : ‖w‖ = 1 := by
      simp [w, norm_smul, inv_mul_cancel₀ hd_pos.ne']
    have hww : ⟪w, w⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hw, one_pow]
    let refFun : Vec → Vec := fun v => v - (2 * ⟪w, v⟫_ℝ) • w
    have href_add : ∀ x y : Vec, refFun (x + y) = refFun x + refFun y := by
      intro x y
      simp only [refFun, inner_add_right, mul_add, add_smul]
      abel
    have href_smul : ∀ (a : ℝ) (x : Vec), refFun (a • x) = a • refFun x := by
      intro a x
      simp only [refFun, inner_smul_right, smul_sub, smul_smul]
      ring_nf
    have href_inv : ∀ x : Vec, refFun (refFun x) = x := by
      intro x
      simp only [refFun, inner_sub_right, inner_smul_right, hww, mul_one]
      have hsub : 2 * (⟪w, x⟫_ℝ - 2 * ⟪w, x⟫_ℝ) = -(2 * ⟪w, x⟫_ℝ) := by ring
      rw [hsub, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have href_norm : ∀ x : Vec, ‖refFun x‖ = ‖x‖ := by
      intro x
      have hsq : ‖refFun x‖ ^ 2 = ‖x‖ ^ 2 := by
        simp only [refFun, norm_sub_sq_real, norm_smul, hw, mul_one, real_inner_smul_right,
          real_inner_comm x w, Real.norm_eq_abs, sq_abs]
        ring
      nlinarith [norm_nonneg (refFun x), norm_nonneg x]
    let R : Vec ≃ₗᵢ[ℝ] Vec :=
      { toFun := refFun
        invFun := refFun
        left_inv := href_inv
        right_inv := href_inv
        map_add' := href_add
        map_smul' := href_smul
        norm_map' := href_norm }
    refine ⟨R, ?_⟩
    change u - (2 * ⟪w, u⟫_ℝ) • w = e0
    have hd_sq : ‖d‖ ^ 2 = 2 * (1 - ⟪e0, u⟫_ℝ) := by
      have := norm_sub_sq_real u e0
      rw [hu, he0, real_inner_comm e0 u] at this
      linarith
    have hdu : ⟪d, u⟫_ℝ = 1 - ⟪e0, u⟫_ℝ := by
      simp only [d, inner_sub_left, real_inner_self_eq_norm_sq, hu, one_pow]
    have hcoeff : 2 * ⟪w, u⟫_ℝ * ‖d‖⁻¹ = 1 := by
      simp only [w, inner_smul_left, RCLike.conj_to_real]
      have hne : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 hd_pos.ne'
      calc
        2 * (‖d‖⁻¹ * ⟪d, u⟫_ℝ) * ‖d‖⁻¹
            = (2 * (1 - ⟪e0, u⟫_ℝ)) / ‖d‖ ^ 2 := by rw [hdu]; ring
        _ = ‖d‖ ^ 2 / ‖d‖ ^ 2 := by rw [hd_sq]
        _ = 1 := div_self hne
    rw [show (2 * ⟪w, u⟫_ℝ) • w = (2 * ⟪w, u⟫_ℝ * ‖d‖⁻¹) • d by simp [w, smul_smul],
      hcoeff, one_smul]
    simp [d]

/-! ### Symmetry 1: Spatial Translation Invariance -/

private lemma decay_add_right (u₀ : Vec → Vec) (h : InitialVelocityConditionDecay u₀) (a : Vec) :
    ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x : Vec,
      ‖iteratedFDeriv ℝ m (fun y => u₀ (y + a)) x‖ ≤ C / (1 + ‖x‖) ^ K := by
  intro m K
  by_cases hK : 0 ≤ K
  · obtain ⟨C, hC⟩ := h.decay m K
    have hC0 : 0 ≤ max C 0 := le_max_right C 0
    refine ⟨max C 0 * (1 + ‖a‖) ^ K, fun x => ?_⟩
    rw [iteratedFDeriv_comp_add_right]
    have h1 : 0 < 1 + ‖x + a‖ := by positivity
    have h2 : 0 < 1 + ‖x‖ := by positivity
    have h3 : 0 < 1 + ‖a‖ := by positivity
    have htri : 1 + ‖x‖ ≤ (1 + ‖a‖) * (1 + ‖x + a‖) := by
      have hx : ‖x‖ ≤ ‖x + a‖ + ‖a‖ := by
        calc ‖x‖ = ‖(x + a) - a‖ := by abel_nf
        _ ≤ ‖x + a‖ + ‖a‖ := norm_sub_le _ _
      nlinarith [norm_nonneg (x + a), norm_nonneg a]
    have hpow : (1 + ‖x‖) ^ K ≤ (1 + ‖a‖) ^ K * (1 + ‖x + a‖) ^ K := by
      rw [← Real.mul_rpow h3.le h1.le]
      exact Real.rpow_le_rpow h2.le htri hK
    have hstep := le_trans (hC (x + a))
      (div_le_div_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg h1.le K))
    refine le_trans hstep ?_
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos h1 K) (Real.rpow_pos_of_pos h2 K)]
    have hmul : max C 0 * (1 + ‖x‖) ^ K ≤
        max C 0 * ((1 + ‖a‖) ^ K * (1 + ‖x + a‖) ^ K) :=
      mul_le_mul_of_nonneg_left hpow hC0
    linarith
  · push Not at hK
    obtain ⟨C, hC⟩ := h.decay m 0
    have hC0 : 0 ≤ max C 0 := le_max_right C 0
    refine ⟨max C 0, fun x => ?_⟩
    rw [iteratedFDeriv_comp_add_right]
    have hstep : ‖iteratedFDeriv ℝ m u₀ (x + a)‖ ≤ max C 0 := by
      have hx := hC (x + a)
      simp only [Real.rpow_zero, div_one] at hx
      exact le_trans hx (le_max_left C 0)
    have hle1 : (1 + ‖x‖) ^ K ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) hK.le
    have hpos : 0 < (1 + ‖x‖) ^ K := Real.rpow_pos_of_pos (by positivity) K
    exact le_trans hstep (le_div_iff₀ hpos |>.mpr (by nlinarith))

private lemma initial_translate (u₀ : Vec → Vec) (h : InitialVelocityConditionDecay u₀) (a : Vec) :
    InitialVelocityConditionDecay (fun y => u₀ (y + a)) where
  div_free x := by
    have hdiff : DifferentiableAt ℝ u₀ (x + a) := (h.smooth.differentiable (by simp)) _
    have hdiff' : DifferentiableAt ℝ (fun y => u₀ (y + a)) x :=
      hdiff.comp x (differentiableAt_id.add_const a)
    have hfd : fderiv ℝ (fun y => u₀ (y + a)) x = fderiv ℝ u₀ (x + a) :=
      fderiv_comp_add_right a
    rw [divergence_eq_sum_inner _ x hdiff', hfd, ← divergence_eq_sum_inner u₀ (x + a) hdiff]
    exact h.div_free (x + a)
  smooth := h.smooth.comp (contDiff_id.add contDiff_const)
  decay := decay_add_right u₀ h a

private lemma solution_translate_back (u₀ : Vec → Vec) (a : Vec)
    (w : Vec → ℝ → Vec) (q : Vec → ℝ → ℝ)
    (hw : EulerGlobalSmoothSolution (fun y => u₀ (y + a)) w q) :
    EulerGlobalSmoothSolution u₀ (fun x t => w (x - a) t) (fun x t => q (x - a) t) where
  euler x t ht := by
    have hE := hw.euler (x - a) t ht
    have hsp : fderiv ℝ (fun y => w (y - a) t) x = fderiv ℝ (fun y => w y t) (x - a) := by
      simpa [sub_eq_add_neg] using fderiv_comp_add_right (f := fun y => w y t) (-a) (x := x)
    have hgp : gradient (fun y => q (y - a) t) x = gradient (fun y => q y t) (x - a) := by
      unfold gradient
      simpa [sub_eq_add_neg] using congrArg (toDual ℝ Vec).symm
        (fderiv_comp_add_right (f := fun y => q y t) (-a) (x := x))
    rw [hsp, hgp]
    exact hE
  div_free x t ht := by
    have hdiff : DifferentiableAt ℝ (fun y => w y t) (x - a) :=
      ((slice_space w hw.velocity_smooth t ht).differentiable (by simp)) _
    have hdiff' : DifferentiableAt ℝ (fun y => w (y - a) t) x :=
      hdiff.comp x (differentiableAt_id.sub_const a)
    have hfd : fderiv ℝ (fun y => w (y - a) t) x = fderiv ℝ (fun y => w y t) (x - a) := by
      simpa [sub_eq_add_neg] using fderiv_comp_add_right (f := fun y => w y t) (-a) (x := x)
    rw [divergence_eq_sum_inner _ x hdiff', hfd, ← divergence_eq_sum_inner _ (x - a) hdiff]
    exact hw.div_free (x - a) t ht
  initial_condition x := by
    simpa [sub_add_cancel] using hw.initial_condition (x - a)
  velocity_smooth :=
    hw.velocity_smooth.comp (s := Set.univ ×ˢ Set.Ici 0)
      ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn
      (fun z hz => ⟨Set.mem_univ _, (Set.mem_prod.mp hz).2⟩)
  pressure_smooth :=
    hw.pressure_smooth.comp (s := Set.univ ×ˢ Set.Ici 0)
      ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn
      (fun z hz => ⟨Set.mem_univ _, (Set.mem_prod.mp hz).2⟩)
  integrable t ht := by
    have hmp : MeasurePreserving (fun x : Vec => x + (-a)) volume volume :=
      measurePreserving_add_right volume (-a)
    simpa [Function.comp_def, sub_eq_add_neg] using (hw.integrable t ht).comp_measurePreserving hmp
  globally_bounded_energy := by
    obtain ⟨E, hE⟩ := hw.globally_bounded_energy
    refine ⟨E, fun t ht => ?_⟩
    have hint : (∫ x : Vec, ‖w (x - a) t‖ ^ 2) = ∫ x : Vec, ‖w x t‖ ^ 2 := by
      simpa [sub_eq_add_neg] using integral_add_right_eq_self (fun x : Vec => ‖w x t‖ ^ 2) (-a)
    rw [hint]
    exact hE t ht

/-! ### Symmetry 2: Full Orthogonal Rotational Invariance `O(3)` -/

private lemma divergence_conj_isometry (R : Vec ≃ₗᵢ[ℝ] Vec) (f : Vec → Vec) (x : Vec)
    (hf : DifferentiableAt ℝ f (R.symm x)) :
    divergence (fun y => R (f (R.symm y))) x = divergence f (R.symm x) := by
  let A : Vec →L[ℝ] Vec := fderiv ℝ f (R.symm x)
  have hcomp : HasFDerivAt (fun y => R (f (R.symm y)))
      (R.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (A.comp R.symm.toContinuousLinearEquiv.toContinuousLinearMap)) x :=
    R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
      (hf.hasFDerivAt.comp x R.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)
  rw [divergence_eq_sum_inner _ x hcomp.differentiableAt, hcomp.fderiv,
    divergence_eq_sum_inner f (R.symm x) hf]
  have hterm : ∀ i : Fin 3,
      ⟪EuclideanSpace.single i (1 : ℝ),
        R (A (R.symm (EuclideanSpace.single i 1)))⟫_ℝ =
      ⟪R.symm (EuclideanSpace.single i 1), A (R.symm (EuclideanSpace.single i 1))⟫_ℝ := by
    intro i
    have := R.inner_map_map (R.symm (EuclideanSpace.single i 1)) (A (R.symm (EuclideanSpace.single i 1)))
    simpa using this
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, hterm]
  have hexp : ∀ i : Fin 3,
      ⟪R.symm (EuclideanSpace.single i 1), A (R.symm (EuclideanSpace.single i 1))⟫_ℝ =
      ∑ j : Fin 3, ⟪EuclideanSpace.single j (1 : ℝ), R.symm (EuclideanSpace.single i 1)⟫_ℝ *
        ⟪EuclideanSpace.single j (1 : ℝ), A (R.symm (EuclideanSpace.single i 1))⟫_ℝ := by
    intro i
    have h0 := congrArg (fun v => ⟪v, A (R.symm (EuclideanSpace.single i 1))⟫_ℝ)
      (inner_single_basis (R.symm (EuclideanSpace.single i 1)))
    rw [h0, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlin : ∑ i : Fin 3,
      ⟪EuclideanSpace.single j (1 : ℝ), R.symm (EuclideanSpace.single i 1)⟫_ℝ *
        ⟪EuclideanSpace.single j (1 : ℝ), A (R.symm (EuclideanSpace.single i 1))⟫_ℝ =
      ⟪EuclideanSpace.single j (1 : ℝ),
        A (∑ i : Fin 3,
          ⟪EuclideanSpace.single j (1 : ℝ), R.symm (EuclideanSpace.single i 1)⟫_ℝ •
            R.symm (EuclideanSpace.single i 1))⟫_ℝ := by
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, real_inner_smul_right]
  rw [hlin]
  congr 2
  have hrec : ∑ i : Fin 3,
      ⟪EuclideanSpace.single j (1 : ℝ), R.symm (EuclideanSpace.single i 1)⟫_ℝ •
        R.symm (EuclideanSpace.single i 1) =
      R.symm (∑ i : Fin 3,
        ⟪EuclideanSpace.single i (1 : ℝ), R (EuclideanSpace.single j 1)⟫_ℝ •
          EuclideanSpace.single i (1 : ℝ)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    congr 1
    have h1 := R.inner_map_map (EuclideanSpace.single j 1) (R.symm (EuclideanSpace.single i 1))
    simp only [LinearIsometryEquiv.apply_symm_apply] at h1
    rw [← h1, real_inner_comm]
  rw [hrec, ← inner_single_basis (R (EuclideanSpace.single j 1)), R.symm_apply_apply]

private lemma initial_rotate (u₀ : Vec → Vec) (h : InitialVelocityConditionDecay u₀)
    (R : Vec ≃ₗᵢ[ℝ] Vec) :
    InitialVelocityConditionDecay (fun y => R (u₀ (R.symm y))) where
  div_free x := by
    have hdiff : DifferentiableAt ℝ u₀ (R.symm x) := (h.smooth.differentiable (by simp)) _
    rw [divergence_conj_isometry R u₀ x hdiff]
    exact h.div_free (R.symm x)
  smooth :=
    R.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (h.smooth.comp R.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff)
  decay m K := by
    obtain ⟨C, hC⟩ := h.decay m K
    refine ⟨max C 0, fun x => ?_⟩
    let L : Vec →L[ℝ] Vec := R.toContinuousLinearEquiv.toContinuousLinearMap
    let Linv : Vec →L[ℝ] Vec := R.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hL_norm : ‖L‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      simp [L]
    have hLinv_norm : ‖Linv‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      simp [Linv]
    have hcomp_smooth : ContDiff ℝ ∞ (u₀ ∘ Linv) := h.smooth.comp Linv.contDiff
    have hm_le : (m : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
    have h1 : iteratedFDeriv ℝ m (fun y => R (u₀ (R.symm y))) x =
        L.compContinuousMultilinearMap
          ((iteratedFDeriv ℝ m u₀ (R.symm x)).compContinuousLinearMap fun _ => Linv) := by
      have ha : iteratedFDeriv ℝ m (L ∘ (u₀ ∘ Linv)) x =
          L.compContinuousMultilinearMap (iteratedFDeriv ℝ m (u₀ ∘ Linv) x) :=
        L.iteratedFDeriv_comp_left hcomp_smooth.contDiffAt hm_le
      have hb : iteratedFDeriv ℝ m (u₀ ∘ Linv) x =
          (iteratedFDeriv ℝ m u₀ (Linv x)).compContinuousLinearMap fun _ => Linv :=
        Linv.iteratedFDeriv_comp_right h.smooth x hm_le
      simpa [Function.comp_def, L, Linv] using ha.trans (congrArg _ hb)
    rw [h1]
    have hn1 : ‖L.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ m u₀ (R.symm x)).compContinuousLinearMap fun _ => Linv)‖ ≤
        ‖L‖ * ‖(iteratedFDeriv ℝ m u₀ (R.symm x)).compContinuousLinearMap fun _ => Linv‖ :=
      L.norm_compContinuousMultilinearMap_le _
    have hn2 : ‖(iteratedFDeriv ℝ m u₀ (R.symm x)).compContinuousLinearMap fun _ => Linv‖ ≤
        ‖iteratedFDeriv ℝ m u₀ (R.symm x)‖ * ∏ _i : Fin m, ‖Linv‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    have hprod : (∏ _i : Fin m, ‖Linv‖) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg Linv) (fun _ _ => hLinv_norm)
    have hle : ‖L.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ m u₀ (R.symm x)).compContinuousLinearMap fun _ => Linv)‖ ≤
        ‖iteratedFDeriv ℝ m u₀ (R.symm x)‖ := by
      have hmul2 : ‖iteratedFDeriv ℝ m u₀ (R.symm x)‖ * ∏ _i : Fin m, ‖Linv‖ ≤
          ‖iteratedFDeriv ℝ m u₀ (R.symm x)‖ := by
        nlinarith [norm_nonneg (iteratedFDeriv ℝ m u₀ (R.symm x))]
      have hmul1 : ‖L‖ * ‖(iteratedFDeriv ℝ m u₀ (R.symm x)).compContinuousLinearMap fun _ => Linv‖ ≤
          1 * ‖iteratedFDeriv ℝ m u₀ (R.symm x)‖ :=
        mul_le_mul hL_norm (le_trans hn2 hmul2) (norm_nonneg _) zero_le_one
      linarith
    have hx := hC (R.symm x)
    rw [R.symm.norm_map] at hx
    have hpos : 0 ≤ (1 + ‖x‖) ^ K := Real.rpow_nonneg (by positivity) K
    exact le_trans hle (le_trans hx (div_le_div_of_nonneg_right (le_max_left C 0) hpos))

private lemma solution_rotate_back (u₀ : Vec → Vec) (R : Vec ≃ₗᵢ[ℝ] Vec)
    (w : Vec → ℝ → Vec) (q : Vec → ℝ → ℝ)
    (hw : EulerGlobalSmoothSolution (fun y => R (u₀ (R.symm y))) w q) :
    EulerGlobalSmoothSolution u₀ (fun x t => R.symm (w (R x) t)) (fun x t => q (R x) t) where
  euler x t ht := by
    have hE := hw.euler (R x) t ht
    -- time derivative
    have hdt : DifferentiableWithinAt ℝ (fun s => w (R x) s) (Set.Ici 0) t :=
      ((slice_time w hw.velocity_smooth (R x)).differentiableOn (by simp)) _ ht
    have hD : derivWithin (fun s => R.symm (w (R x) s)) (Set.Ici 0) t =
        R.symm (derivWithin (fun s => w (R x) s) (Set.Ici 0) t) := by
      have := R.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt
        t hdt.hasDerivWithinAt
      exact this.derivWithin (uniqueDiffOn_Ici 0 t ht)
    -- spatial derivative
    have hsp : DifferentiableAt ℝ (fun y => w y t) (R x) :=
      ((slice_space w hw.velocity_smooth t ht).differentiable (by simp)) _
    have hF : fderiv ℝ (fun y => R.symm (w (R y) t)) x (R.symm (w (R x) t)) =
        R.symm (fderiv ℝ (fun y => w y t) (R x) (w (R x) t)) := by
      have hcomp : HasFDerivAt (fun y => R.symm (w (R y) t))
          (R.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((fderiv ℝ (fun y => w y t) (R x)).comp
              R.toContinuousLinearEquiv.toContinuousLinearMap)) x :=
        R.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
          (hsp.hasFDerivAt.comp x R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)
      rw [hcomp.fderiv]
      simp
    -- pressure gradient
    have hqp : DifferentiableAt ℝ (fun y => q y t) (R x) :=
      ((slice_space q hw.pressure_smooth t ht).differentiable (by simp)) _
    have hG : gradient (fun y => q (R y) t) x = R.symm (gradient (fun y => q y t) (R x)) := by
      refine ext_inner_right ℝ fun h => ?_
      have hcomp : HasFDerivAt (fun y => q (R y) t)
          ((fderiv ℝ (fun y => q y t) (R x)).comp R.toContinuousLinearEquiv.toContinuousLinearMap) x :=
        hqp.hasFDerivAt.comp x R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      unfold gradient
      rw [toDual_symm_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply]
      have h1 := R.inner_map_map (R.symm ((toDual ℝ Vec).symm (fderiv ℝ (fun y => q y t) (R x)))) h
      simp only [LinearIsometryEquiv.apply_symm_apply, toDual_symm_apply] at h1
      exact h1
    rw [hD, hF, hG, ← map_add, hE, map_neg]
  div_free x t ht := by
    have hsp : DifferentiableAt ℝ (fun y => w y t) (R x) :=
      ((slice_space w hw.velocity_smooth t ht).differentiable (by simp)) _
    have h := divergence_conj_isometry R.symm (fun y => w y t) x (by simpa using hsp)
    simpa using h.trans (hw.div_free (R x) t ht)
  initial_condition x := by
    simp [hw.initial_condition (R x)]
  velocity_smooth :=
    R.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffOn.comp
      (hw.velocity_smooth.comp (s := Set.univ ×ˢ Set.Ici 0)
        ((R.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp contDiff_fst).prodMk
          contDiff_snd).contDiffOn
        (fun z hz => ⟨Set.mem_univ _, (Set.mem_prod.mp hz).2⟩))
      (fun _ _ => Set.mem_univ _)
  pressure_smooth :=
    hw.pressure_smooth.comp (s := Set.univ ×ˢ Set.Ici 0)
      ((R.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp contDiff_fst).prodMk
        contDiff_snd).contDiffOn
      (fun z hz => ⟨Set.mem_univ _, (Set.mem_prod.mp hz).2⟩)
  integrable t ht := by
    have h1 := (hw.integrable t ht).comp_measurePreserving R.measurePreserving
    simpa [Function.comp_def, R.symm.norm_map] using h1
  globally_bounded_energy := by
    obtain ⟨E, hE⟩ := hw.globally_bounded_energy
    refine ⟨E, fun t ht => ?_⟩
    have hint : (∫ x : Vec, ‖R.symm (w (R x) t)‖ ^ 2) = ∫ x : Vec, ‖w x t‖ ^ 2 := by
      simp only [R.symm.norm_map]
      exact R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
        (fun x : Vec => ‖w x t‖ ^ 2)
    rw [hint]
    exact hE t ht

/-! ### Symmetry 3: Spatial-Temporal Length-Scale Invariance & Unit `L²` Energy Normalization -/

private lemma integrable_norm_sq_of_decay (u₀ : Vec → Vec) (h : InitialVelocityConditionDecay u₀) :
    Integrable (fun x : Vec => ‖u₀ x‖ ^ 2) (volume : Measure Vec) := by
  obtain ⟨C, hC⟩ := h.decay 0 2
  have hfin : (Module.finrank ℝ Vec : ℝ) < 4 := by
    simp [Vec]
    norm_num
  have hdom : Integrable (fun x : Vec => (max C 0) ^ 2 * (1 + ‖x‖) ^ (-(4 : ℝ)))
      (volume : Measure Vec) :=
    (integrable_one_add_norm hfin).const_mul ((max C 0) ^ 2)
  refine hdom.mono' ((h.smooth.continuous.norm.pow 2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  have hx0 : ‖u₀ x‖ ≤ max C 0 / (1 + ‖x‖) ^ (2 : ℝ) := by
    have hx := hC x
    rw [norm_iteratedFDeriv_zero] at hx
    exact le_trans hx (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity))
  have hsq : ‖u₀ x‖ ^ 2 ≤ (max C 0 / (1 + ‖x‖) ^ (2 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hx0 2
  have hrew : (max C 0 / (1 + ‖x‖) ^ (2 : ℝ)) ^ 2 = (max C 0) ^ 2 * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
    have hpos : 0 < 1 + ‖x‖ := by positivity
    rw [div_pow, Real.rpow_neg hpos.le, div_eq_mul_inv, ← Real.rpow_natCast ((1 + ‖x‖) ^ (2 : ℝ)) 2,
      ← Real.rpow_mul hpos.le]
    norm_num
  rw [Real.norm_of_nonneg (sq_nonneg _), ← hrew]
  exact hsq

private lemma integral_norm_sq_pos (u₀ : Vec → Vec) (h : InitialVelocityConditionDecay u₀)
    (h0 : u₀ 0 = EuclideanSpace.single 0 1) :
    0 < ∫ x : Vec, ‖u₀ x‖ ^ 2 := by
  have hint := integrable_norm_sq_of_decay u₀ h
  rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) hint]
  have hopen : IsOpen (Function.support (fun x : Vec => ‖u₀ x‖ ^ 2)) :=
    isOpen_ne_fun (h.smooth.continuous.norm.pow 2) continuous_const
  have hmem : (0 : Vec) ∈ Function.support (fun x : Vec => ‖u₀ x‖ ^ 2) := by
    simp [Function.mem_support, h0]
  exact hopen.measure_pos volume ⟨0, hmem⟩

private lemma initial_scale (u₀ : Vec → Vec) (h : InitialVelocityConditionDecay u₀)
    (c : ℝ) (hc : 0 < c) :
    InitialVelocityConditionDecay (fun y => u₀ (c • y)) where
  div_free x := by
    let S : Vec →L[ℝ] Vec := c • ContinuousLinearMap.id ℝ Vec
    have hdiff : DifferentiableAt ℝ u₀ (c • x) := (h.smooth.differentiable (by simp)) _
    have hcomp : HasFDerivAt (fun y => u₀ (c • y)) ((fderiv ℝ u₀ (c • x)).comp S) x :=
      hdiff.hasFDerivAt.comp x S.hasFDerivAt
    rw [divergence_eq_sum_inner _ x hcomp.differentiableAt, hcomp.fderiv]
    have hsum : ∑ i : Fin 3, ⟪EuclideanSpace.single i (1 : ℝ),
          ((fderiv ℝ u₀ (c • x)).comp S) (EuclideanSpace.single i 1)⟫_ℝ =
        c * divergence u₀ (c • x) := by
      rw [divergence_eq_sum_inner u₀ (c • x) hdiff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [S, real_inner_smul_right]
    rw [hsum, h.div_free (c • x), mul_zero]
  smooth := h.smooth.comp (contDiff_id.const_smul c)
  decay m K := by
    let S : Vec →L[ℝ] Vec := c • ContinuousLinearMap.id ℝ Vec
    have hS_norm : ‖S‖ ≤ c := by
      refine ContinuousLinearMap.opNorm_le_bound _ hc.le fun v => ?_
      simp [S, norm_smul, abs_of_pos hc]
    have hm_le : (m : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
    have hfd : ∀ x : Vec, ‖iteratedFDeriv ℝ m (fun y => u₀ (c • y)) x‖ ≤
        c ^ m * ‖iteratedFDeriv ℝ m u₀ (c • x)‖ := by
      intro x
      have heq : iteratedFDeriv ℝ m (fun y => u₀ (c • y)) x =
          (iteratedFDeriv ℝ m u₀ (c • x)).compContinuousLinearMap fun _ => S := by
        simpa [Function.comp_def, S] using S.iteratedFDeriv_comp_right h.smooth x hm_le
      rw [heq]
      have hn := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ m u₀ (c • x)) (fun _ : Fin m => S)
      have hprod : (∏ _i : Fin m, ‖S‖) ≤ c ^ m := by
        simpa using Finset.prod_le_prod (s := Finset.univ)
          (fun (_ : Fin m) _ => norm_nonneg S) (fun (_ : Fin m) _ => hS_norm)
      calc
        ‖(iteratedFDeriv ℝ m u₀ (c • x)).compContinuousLinearMap fun _ => S‖
            ≤ ‖iteratedFDeriv ℝ m u₀ (c • x)‖ * ∏ _i : Fin m, ‖S‖ := hn
        _ ≤ ‖iteratedFDeriv ℝ m u₀ (c • x)‖ * c ^ m :=
            mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
        _ = c ^ m * ‖iteratedFDeriv ℝ m u₀ (c • x)‖ := mul_comm _ _
    by_cases hK : 0 ≤ K
    · obtain ⟨C, hC⟩ := h.decay m K
      set μ : ℝ := min 1 c
      have hμ : 0 < μ := lt_min zero_lt_one hc
      have hC0 : 0 ≤ max C 0 := le_max_right C 0
      refine ⟨c ^ m * max C 0 / μ ^ K, fun x => ?_⟩
      have htri : μ * (1 + ‖x‖) ≤ 1 + ‖c • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hc.le]
        have h1 : μ ≤ 1 := min_le_left 1 c
        have h2 : μ ≤ c := min_le_right 1 c
        nlinarith [norm_nonneg x]
      have h1 : 0 < 1 + ‖x‖ := by positivity
      have h2 : 0 < 1 + ‖c • x‖ := by positivity
      have hpow : μ ^ K * (1 + ‖x‖) ^ K ≤ (1 + ‖c • x‖) ^ K := by
        rw [← Real.mul_rpow hμ.le h1.le]
        exact Real.rpow_le_rpow (mul_nonneg hμ.le h1.le) htri hK
      have hbound : ‖iteratedFDeriv ℝ m u₀ (c • x)‖ ≤ max C 0 / (1 + ‖c • x‖) ^ K :=
        le_trans (hC (c • x)) (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity))
      have hstep := le_trans (hfd x) (mul_le_mul_of_nonneg_left hbound (pow_nonneg hc.le m))
      refine le_trans hstep ?_
      rw [← mul_div_assoc, div_div, div_le_div_iff₀ (Real.rpow_pos_of_pos h2 K)
        (mul_pos (Real.rpow_pos_of_pos hμ K) (Real.rpow_pos_of_pos h1 K))]
      exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (pow_nonneg hc.le m) hC0)
    · push Not at hK
      obtain ⟨C, hC⟩ := h.decay m 0
      have hC0 : 0 ≤ max C 0 := le_max_right C 0
      refine ⟨c ^ m * max C 0, fun x => ?_⟩
      have hx := hC (c • x)
      simp only [Real.rpow_zero, div_one] at hx
      have hstep : ‖iteratedFDeriv ℝ m (fun y => u₀ (c • y)) x‖ ≤ c ^ m * max C 0 :=
        le_trans (hfd x) (mul_le_mul_of_nonneg_left (le_trans hx (le_max_left C 0)) (pow_nonneg hc.le m))
      have hle1 : (1 + ‖x‖) ^ K ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) hK.le
      have hpos : 0 < (1 + ‖x‖) ^ K := Real.rpow_pos_of_pos (by positivity) K
      exact le_trans hstep ((le_div_iff₀ hpos).mpr
        (mul_le_of_le_one_right (mul_nonneg (pow_nonneg hc.le m) hC0) hle1))

private lemma memLp_comp_smul (f : Vec → ℝ) (hf : MemLp f 2 (volume : Measure Vec))
    (a : ℝ) (ha : 0 < a) :
    MemLp (fun x : Vec => f (a • x)) 2 (volume : Measure Vec) := by
  have hsm : Measurable (fun x : Vec => a • x) := (continuous_id.const_smul a).measurable
  have hmap : Measure.map (fun x : Vec => a • x) (volume : Measure Vec) =
      ENNReal.ofReal |(a ^ Module.finrank ℝ Vec)⁻¹| • (volume : Measure Vec) := by
    ext s hs
    rw [Measure.map_apply hsm hs, Measure.smul_apply, smul_eq_mul]
    have hpre : (fun x : Vec => a • x) ⁻¹' s = a⁻¹ • s := by
      ext x
      change a • x ∈ s ↔ x ∈ a⁻¹ • s
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero ha.ne'), inv_inv]
    rw [hpre, Measure.addHaar_smul, inv_pow]
  have hmeas : AEStronglyMeasurable (fun x : Vec => f (a • x)) (volume : Measure Vec) := by
    have hdom : Measure.map (fun x : Vec => a • x) (volume : Measure Vec) ≪ volume := by
      rw [hmap]
      exact Measure.smul_absolutelyContinuous
    exact hf.aestronglyMeasurable.comp_quasiMeasurePreserving ⟨hsm, hdom⟩
  have hint : Integrable (fun x : Vec => ‖f (a • x)‖ ^ 2) (volume : Measure Vec) := by
    have hf2 : Integrable (fun x : Vec => ‖f x‖ ^ 2) (volume : Measure Vec) :=
      hf.integrable_norm_pow (by norm_num)
    have hfin : ENNReal.ofReal |(a ^ Module.finrank ℝ Vec)⁻¹| ≠ ⊤ := ENNReal.ofReal_ne_top
    have hf2_map : Integrable (fun x : Vec => ‖f x‖ ^ 2)
        (Measure.map (fun x : Vec => a • x) volume) := by
      rw [hmap]
      exact hf2.smul_measure hfin
    exact (integrable_map_measure hf2_map.aestronglyMeasurable hsm.aemeasurable).mp hf2_map
  exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hint

private lemma solution_scale_back (u₀ : Vec → Vec) (c : ℝ) (hc : 0 < c)
    (w : Vec → ℝ → Vec) (q : Vec → ℝ → ℝ)
    (hw : EulerGlobalSmoothSolution (fun y => u₀ (c • y)) w q) :
    EulerGlobalSmoothSolution u₀
      (fun x t => w (c⁻¹ • x) (c⁻¹ * t)) (fun x t => q (c⁻¹ • x) (c⁻¹ * t)) where
  euler x t ht := by
    have hct : 0 ≤ c⁻¹ * t := mul_nonneg (inv_nonneg.mpr hc.le) ht
    have hE := hw.euler (c⁻¹ • x) (c⁻¹ * t) hct
    -- time derivative
    have hdt : DifferentiableWithinAt ℝ (fun s => w (c⁻¹ • x) s) (Set.Ici 0) (c⁻¹ * t) :=
      ((slice_time w hw.velocity_smooth (c⁻¹ • x)).differentiableOn (by simp)) _ hct
    have hh : HasDerivWithinAt (fun s : ℝ => c⁻¹ * s) c⁻¹ (Set.Ici 0) t := by
      simpa using ((hasDerivAt_id t).const_mul c⁻¹).hasDerivWithinAt
    have hcomp_t := hdt.hasDerivWithinAt.scomp t hh (fun s hs => mul_nonneg (inv_nonneg.mpr hc.le) hs)
    have hD : derivWithin (fun s => w (c⁻¹ • x) (c⁻¹ * s)) (Set.Ici 0) t =
        c⁻¹ • derivWithin (fun s => w (c⁻¹ • x) s) (Set.Ici 0) (c⁻¹ * t) :=
      hcomp_t.derivWithin (uniqueDiffOn_Ici 0 t ht)
    -- spatial derivative
    let S : Vec →L[ℝ] Vec := c⁻¹ • ContinuousLinearMap.id ℝ Vec
    have hsp : DifferentiableAt ℝ (fun y => w y (c⁻¹ * t)) (c⁻¹ • x) :=
      ((slice_space w hw.velocity_smooth (c⁻¹ * t) hct).differentiable (by simp)) _
    have hcomp_x : HasFDerivAt (fun y => w (c⁻¹ • y) (c⁻¹ * t))
        ((fderiv ℝ (fun y => w y (c⁻¹ * t)) (c⁻¹ • x)).comp S) x :=
      hsp.hasFDerivAt.comp x S.hasFDerivAt
    have hF : fderiv ℝ (fun y => w (c⁻¹ • y) (c⁻¹ * t)) x (w (c⁻¹ • x) (c⁻¹ * t)) =
        c⁻¹ • fderiv ℝ (fun y => w y (c⁻¹ * t)) (c⁻¹ • x) (w (c⁻¹ • x) (c⁻¹ * t)) := by
      rw [hcomp_x.fderiv]
      simp [S]
    -- pressure gradient
    have hqp : DifferentiableAt ℝ (fun y => q y (c⁻¹ * t)) (c⁻¹ • x) :=
      ((slice_space q hw.pressure_smooth (c⁻¹ * t) hct).differentiable (by simp)) _
    have hG : gradient (fun y => q (c⁻¹ • y) (c⁻¹ * t)) x =
        c⁻¹ • gradient (fun y => q y (c⁻¹ * t)) (c⁻¹ • x) := by
      refine ext_inner_right ℝ fun h => ?_
      have hcomp_q : HasFDerivAt (fun y => q (c⁻¹ • y) (c⁻¹ * t))
          ((fderiv ℝ (fun y => q y (c⁻¹ * t)) (c⁻¹ • x)).comp S) x :=
        hqp.hasFDerivAt.comp x S.hasFDerivAt
      unfold gradient
      rw [toDual_symm_apply, hcomp_q.fderiv, ContinuousLinearMap.comp_apply,
        real_inner_smul_left, toDual_symm_apply]
      simp [S]
    rw [hD, hF, hG, ← smul_add, hE, smul_neg]
  div_free x t ht := by
    have hct : 0 ≤ c⁻¹ * t := mul_nonneg (inv_nonneg.mpr hc.le) ht
    let S : Vec →L[ℝ] Vec := c⁻¹ • ContinuousLinearMap.id ℝ Vec
    have hsp : DifferentiableAt ℝ (fun y => w y (c⁻¹ * t)) (c⁻¹ • x) :=
      ((slice_space w hw.velocity_smooth (c⁻¹ * t) hct).differentiable (by simp)) _
    have hcomp_x : HasFDerivAt (fun y => w (c⁻¹ • y) (c⁻¹ * t))
        ((fderiv ℝ (fun y => w y (c⁻¹ * t)) (c⁻¹ • x)).comp S) x :=
      hsp.hasFDerivAt.comp x S.hasFDerivAt
    rw [divergence_eq_sum_inner _ x hcomp_x.differentiableAt, hcomp_x.fderiv]
    have hsum : ∑ i : Fin 3, ⟪EuclideanSpace.single i (1 : ℝ),
          ((fderiv ℝ (fun y => w y (c⁻¹ * t)) (c⁻¹ • x)).comp S) (EuclideanSpace.single i 1)⟫_ℝ =
        c⁻¹ * divergence (fun y => w y (c⁻¹ * t)) (c⁻¹ • x) := by
      rw [divergence_eq_sum_inner _ (c⁻¹ • x) hsp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [S, real_inner_smul_right]
    rw [hsum, hw.div_free (c⁻¹ • x) (c⁻¹ * t) hct, mul_zero]
  initial_condition x := by
    simp only [mul_zero, hw.initial_condition (c⁻¹ • x), smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  velocity_smooth :=
    hw.velocity_smooth.comp (s := Set.univ ×ˢ Set.Ici 0)
      ((contDiff_fst.const_smul c⁻¹).prodMk (contDiff_const.mul contDiff_snd)).contDiffOn
      (fun z hz => ⟨Set.mem_univ _, mul_nonneg (inv_nonneg.mpr hc.le) (Set.mem_prod.mp hz).2⟩)
  pressure_smooth :=
    hw.pressure_smooth.comp (s := Set.univ ×ˢ Set.Ici 0)
      ((contDiff_fst.const_smul c⁻¹).prodMk (contDiff_const.mul contDiff_snd)).contDiffOn
      (fun z hz => ⟨Set.mem_univ _, mul_nonneg (inv_nonneg.mpr hc.le) (Set.mem_prod.mp hz).2⟩)
  integrable t ht := by
    have hct : 0 ≤ c⁻¹ * t := mul_nonneg (inv_nonneg.mpr hc.le) ht
    exact memLp_comp_smul (fun y => ‖w y (c⁻¹ * t)‖) (hw.integrable (c⁻¹ * t) hct) c⁻¹
      (inv_pos.mpr hc)
  globally_bounded_energy := by
    obtain ⟨E, hE⟩ := hw.globally_bounded_energy
    refine ⟨c ^ 3 * E, fun t ht => ?_⟩
    have hct : 0 ≤ c⁻¹ * t := mul_nonneg (inv_nonneg.mpr hc.le) ht
    have hint : (∫ x : Vec, ‖w (c⁻¹ • x) (c⁻¹ * t)‖ ^ 2) =
        c ^ 3 * (∫ x : Vec, ‖w x (c⁻¹ * t)‖ ^ 2) := by
      rw [Measure.integral_comp_smul volume (fun y : Vec => ‖w y (c⁻¹ * t)‖ ^ 2) c⁻¹]
      have hdim : Module.finrank ℝ Vec = 3 := by simp [Vec]
      rw [hdim, inv_pow, inv_inv, abs_of_pos (pow_pos hc 3), smul_eq_mul]
    rw [hint]
    exact mul_lt_mul_of_pos_left (hE (c⁻¹ * t) hct) (pow_pos hc 3)

/-- Compactly supported canonical initial data: divergence-free, smooth, Schwartz-decaying,
unit sup-norm pinned at `u₀ 0 = e₀`, unit `L²` kinetic energy, and compactly supported. -/
def H1 : Prop :=
  ∀ u₀ : Vec → Vec, InitialVelocityConditionDecay u₀ →
    (∀ x : Vec, ‖u₀ x‖ ≤ 1) →
    u₀ 0 = EuclideanSpace.single 0 1 →
    (∫ x : Vec, ‖u₀ x‖ ^ 2) = 1 →
    HasCompactSupport u₀ →
    ∃ (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ), EulerGlobalSmoothSolution u₀ v p

/-- Non-compactly supported canonical initial data: divergence-free, smooth, Schwartz-decaying,
unit sup-norm pinned at `u₀ 0 = e₀`, unit `L²` kinetic energy, without compact support. -/
def H2 : Prop :=
  ∀ u₀ : Vec → Vec, InitialVelocityConditionDecay u₀ →
    (∀ x : Vec, ‖u₀ x‖ ≤ 1) →
    u₀ 0 = EuclideanSpace.single 0 1 →
    (∫ x : Vec, ‖u₀ x‖ ^ 2) = 1 →
    ¬ HasCompactSupport u₀ →
    ∃ (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ), EulerGlobalSmoothSolution u₀ v p

/-! ### Main Reduction Theorem -/

theorem main : H1 → H2 → OMA.R_wp_regularity_of_solutions_of_euler_equations_R1.H2 := by
  intro h1 h2 u₀ hu₀ hle ⟨x₀, hx₀⟩
  -- Step 1: Translate the attained unit peak `x₀` to the origin `0`.
  let u₁ : Vec → Vec := fun y => u₀ (y + x₀)
  have hu₁ : InitialVelocityConditionDecay u₁ := initial_translate u₀ hu₀ x₀
  have hle₁ : ∀ y : Vec, ‖u₁ y‖ ≤ 1 := fun y => hle (y + x₀)
  have hpeak₁ : ‖u₁ 0‖ = 1 := by simpa [u₁] using hx₀
  -- Step 2: Rotate via an explicit Householder isometry `R ∈ O(3)` so `u₂ 0 = e₀`.
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_map_e0 (u₁ 0) hpeak₁
  let u₂ : Vec → Vec := fun y => R (u₁ (R.symm y))
  have hu₂ : InitialVelocityConditionDecay u₂ := initial_rotate u₁ hu₁ R
  have hle₂ : ∀ y : Vec, ‖u₂ y‖ ≤ 1 := fun y => by
    simpa [u₂] using hle₁ (R.symm y)
  have hpeak₂ : u₂ 0 = EuclideanSpace.single 0 1 := by
    simpa [u₂] using hR
  -- Step 3: Rescale space-time by `λ = (∫ ‖u₂‖²) ^ (1/3) > 0` to normalize `∫ ‖u₃‖² = 1`.
  set E₀ : ℝ := ∫ x : Vec, ‖u₂ x‖ ^ 2
  have hE₀ : 0 < E₀ := integral_norm_sq_pos u₂ hu₂ hpeak₂
  set lam : ℝ := E₀ ^ ((1 : ℝ) / 3)
  have hlam : 0 < lam := Real.rpow_pos_of_pos hE₀ _
  let u₃ : Vec → Vec := fun y => u₂ (lam • y)
  have hu₃ : InitialVelocityConditionDecay u₃ := initial_scale u₂ hu₂ lam hlam
  have hle₃ : ∀ y : Vec, ‖u₃ y‖ ≤ 1 := fun y => hle₂ (lam • y)
  have hpeak₃ : u₃ 0 = EuclideanSpace.single 0 1 := by
    simpa [u₃] using hpeak₂
  have henergy₃ : (∫ x : Vec, ‖u₃ x‖ ^ 2) = 1 := by
    change (∫ x : Vec, ‖u₂ (lam • x)‖ ^ 2) = 1
    rw [Measure.integral_comp_smul volume (fun y : Vec => ‖u₂ y‖ ^ 2) lam]
    have hdim : Module.finrank ℝ Vec = 3 := by simp [Vec]
    have hlam3 : lam ^ 3 = E₀ := by
      rw [show (3 : ℕ) = (3 : ℕ) from rfl, ← Real.rpow_natCast lam 3,
        ← Real.rpow_mul hE₀.le]
      norm_num
    rw [hdim, hlam3, abs_of_pos (inv_pos.mpr hE₀), smul_eq_mul, inv_mul_cancel₀ hE₀.ne']
  -- Step 4: Dispatch canonical normalized data by compact support and pull back via all 3 symmetries.
  have hsol₃ : ∃ (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ), EulerGlobalSmoothSolution u₃ v p := by
    by_cases hcs : HasCompactSupport u₃
    · exact h1 u₃ hu₃ hle₃ hpeak₃ henergy₃ hcs
    · exact h2 u₃ hu₃ hle₃ hpeak₃ henergy₃ hcs
  obtain ⟨v₃, p₃, hv₃⟩ := hsol₃
  have hv₂ := solution_scale_back u₂ lam hlam v₃ p₃ hv₃
  have hv₁ := solution_rotate_back u₁ R _ _ hv₂
  have hv₀ := solution_translate_back u₀ x₀ _ _ hv₁
  exact ⟨_, _, hv₀⟩

end

end OMA.R_wp_regularity_of_solutions_of_euler_equations_R1_H2_R1
