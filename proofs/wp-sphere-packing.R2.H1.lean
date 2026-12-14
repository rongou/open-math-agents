import OMAReductions.R_wp_sphere_packing_R2

-- Credit: @bigdegenenergy
namespace OMA.W_wp_sphere_packing_H1

open MeasureTheory Filter Topology
open scoped ENNReal
open OMA.S_wp_sphere_packing

/-- Every set of radius-1 balls has upper density at most 1. -/
lemma upperDensity_le_one (n : ℕ) (hn : 0 < n) (C : Set (EuclideanSpace ℝ (Fin n))) :
    upperDensity n C ≤ 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold upperDensity
  refine Filter.limsup_le_of_le ?_ ?_
  · refine Filter.IsBoundedUnder.isCoboundedUnder_le ?_
    exact ⟨0, Filter.eventually_atTop.2 ⟨0, fun R _ =>
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg⟩⟩
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    have hvol_pos : (0 : ℝ) < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal := by
      rw [EuclideanSpace.volume_ball]
      simp only [Fintype.card_fin]
      have hgamma : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
      have hpi : 0 < Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by positivity
      rw [ENNReal.toReal_mul, ← ENNReal.ofReal_pow hR.le,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hpi.le]
      positivity
    have hsub : (volume ((⋃ x ∈ C, Metric.ball x 1) ∩
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal ≤
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal := by
      refine ENNReal.toReal_mono ?_ (measure_mono Set.inter_subset_right)
      rw [EuclideanSpace.volume_ball]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    exact (div_le_one hvol_pos).2 hsub

lemma spherePackingDensity_bddAbove (n : ℕ) (hn : 0 < n) :
    BddAbove { d : ℝ | ∃ C : Set (EuclideanSpace ℝ (Fin n)),
      IsSpherePacking n C ∧ d = upperDensity n C } := by
  refine ⟨1, ?_⟩
  rintro d ⟨C, _, rfl⟩
  exact upperDensity_le_one n hn C

/-- General lattice packing lower bound from an invertible matrix `M` whose nonzero integer
combinations have squared Euclidean norm at least `4`. -/
lemma lattice_packing_lower_bound (n : ℕ) (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ)
    (hdet : M.det ≠ 0)
    (hpack : ∀ z : Fin n → ℤ, z ≠ 0 → 4 ≤ ∑ i : Fin n, (∑ j : Fin n, M i j * (z j : ℝ)) ^ 2) :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal / |M.det| ≤
      spherePackingDensity n := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let eLp : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) :=
    WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let eM : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    Matrix.toLinearEquiv (Pi.basisFun ℝ (Fin n)) M (isUnit_iff_ne_zero.2 hdet)
  have heM : (eM : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = Matrix.toLin' M := by
    change (Matrix.toLinearEquiv (Pi.basisFun ℝ (Fin n)) M _ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = _
    rw [← Matrix.toLin_eq_toLin']
    rfl
  let eT : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    eLp.trans (eM.trans eLp.symm)
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (eT : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  have hT_eq : T = (eLp.symm : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ
      Matrix.toLin' M ∘ₗ (eLp : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin n → ℝ)) := by
    rw [LinearMap.ext_iff]
    intro x
    change eLp.symm ((eM : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (eLp x)) =
      eLp.symm (Matrix.toLin' M (eLp x))
    rw [heM]
  have hdetT : LinearMap.det T = M.det := by
    rw [hT_eq]
    have hconj := LinearMap.det_conj (Matrix.toLin' M) eLp.symm
    simpa [LinearMap.det_toLin'] using hconj
  have heT_apply : ∀ x, eT x = T x := fun _ => rfl
  let ecT : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    eT.toContinuousLinearEquiv
  have hecT_apply : ∀ x, ecT x = T x := fun _ => rfl
  let zvec : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) :=
    fun z => WithLp.toLp 2 (fun i => (z i : ℝ))
  let center : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) := fun z => T (zvec z)
  have hcenter_inj : Function.Injective center := by
    intro z₁ z₂ h
    have hz : zvec z₁ = zvec z₂ := eT.injective h
    ext i
    have hi : (z₁ i : ℝ) = (z₂ i : ℝ) := congr_arg (fun v => v i) hz
    exact Int.cast_injective hi
  have hT_coord : ∀ x i, (T x) i = ∑ j : Fin n, M i j * x j := by
    intro x i
    rw [hT_eq]
    rfl
  let C : Set (EuclideanSpace ℝ (Fin n)) := Set.range center
  have hC_pack : IsSpherePacking n C := by
    rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩ hne
    have hz_ne : z₁ - z₂ ≠ 0 := by
      intro h0
      apply hne
      rw [sub_eq_zero.1 h0]
    have hnorm4 : 4 ≤ ‖center z₁ - center z₂‖ ^ 2 := by
      have hsub : center z₁ - center z₂ = T (zvec (z₁ - z₂)) := by
        rw [← map_sub]
        congr 1
        ext i
        simp [zvec, Int.cast_sub]
      rw [hsub, EuclideanSpace.norm_sq_eq]
      have hsq : ∑ i : Fin n, ‖(T (zvec (z₁ - z₂))) i‖ ^ 2 =
          ∑ i : Fin n, (∑ j : Fin n, M i j * ((z₁ - z₂) j : ℝ)) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs, hT_coord]
      rw [hsq]
      exact hpack (z₁ - z₂) hz_ne
    rw [dist_eq_norm]
    have h2 : (2 : ℝ) ^ 2 ≤ ‖center z₁ - center z₂‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (center z₁ - center z₂)]
  -- Unit cube Q and fundamental cell F = T '' Q
  let Q : Set (EuclideanSpace ℝ (Fin n)) := { q | ∀ i : Fin n, q i ∈ Set.Ico (0 : ℝ) 1 }
  have hQ_vol : volume Q = 1 := by
    have hpre : Q = WithLp.ofLp ⁻¹' (Set.pi Set.univ fun _ : Fin n => Set.Ico (0 : ℝ) 1) := by
      ext q
      simp [Q]
    rw [hpre, (PiLp.volume_preserving_ofLp (ι := Fin n)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet]
    rw [Real.volume_pi_Ico]
    simp
  let F : Set (EuclideanSpace ℝ (Fin n)) := T '' Q
  have hF_vol : volume F = ENNReal.ofReal |M.det| := by
    rw [Measure.addHaar_image_linearMap volume T Q, hQ_vol, mul_one, hdetT]
  -- Diameter bound K for F
  let K : ℝ := (∑ i : Fin n, ∑ j : Fin n, |M i j|) + 1
  have hK_pos : 0 < K := by positivity
  have hF_bound : ∀ f ∈ F, ‖f‖ < K := by
    rintro f ⟨q, hq, rfl⟩
    have hnorm_le_sum : ‖T q‖ ≤ ∑ i : Fin n, |(T q) i| := by
      have hsq : ‖T q‖ ^ 2 ≤ (∑ i : Fin n, |(T q) i|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have h1 : ∀ i, ‖(T q) i‖ ^ 2 = |(T q) i| ^ 2 := fun i => by rw [Real.norm_eq_abs]
        simp_rw [h1]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
      exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun i _ => abs_nonneg _)
    have hcoord_le : ∀ i, |(T q) i| ≤ ∑ j : Fin n, |M i j| := by
      intro i
      rw [hT_coord]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      have hqj : |q j| ≤ 1 := by
        have := hq j
        rw [abs_le]
        constructor <;> linarith [this.1, this.2]
      exact mul_le_of_le_one_right (abs_nonneg _) hqj
    calc ‖T q‖ ≤ ∑ i : Fin n, |(T q) i| := hnorm_le_sum
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j| := Finset.sum_le_sum fun i _ => hcoord_le i
      _ < K := by simp [K]
  -- Upper bound on lattice points inside ball(0, R - 1)
  have h_finite : ∀ R : ℝ, Set.Finite { z : Fin n → ℤ | ‖center z‖ < R - 1 } := by
    intro R
    have hCinv := (ecT.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).le_opNorm
    let B : ℤ := ⌈‖(ecT.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ *
      max (R - 1) 0⌉ + 1
    have hsub : { z : Fin n → ℤ | ‖center z‖ < R - 1 } ⊆
        (Fintype.piFinset fun _ : Fin n => Finset.Icc (-B) B : Set (Fin n → ℤ)) := by
      intro z hz
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have hzvec : zvec z = ecT.symm (center z) := by
        change zvec z = eT.symm (eT (zvec z))
        exact (eT.symm_apply_apply (zvec z)).symm
      have hi_le : |(z i : ℝ)| ≤ ‖zvec z‖ := by
        have h := PiLp.norm_apply_le (zvec z) i
        simpa [zvec, Real.norm_eq_abs] using h
      have hnorm_z : ‖zvec z‖ ≤ ‖(ecT.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ *
          max (R - 1) 0 := by
        rw [hzvec]
        refine (hCinv (center z)).trans ?_
        exact mul_le_mul_of_nonneg_left (hz.le.trans (le_max_left _ _)) (norm_nonneg _)
      have hzi_le : |(z i : ℝ)| ≤ (B : ℝ) := by
        have hceil : ‖(ecT.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ *
            max (R - 1) 0 ≤ (B : ℝ) := by
          have := Int.le_ceil (‖(ecT.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ *
            max (R - 1) 0)
          exact this.trans (by exact_mod_cast Int.le.intro 1 rfl)
        exact hi_le.trans (hnorm_z.trans hceil)
      rw [abs_le] at hzi_le
      exact ⟨by exact_mod_cast hzi_le.1, by exact_mod_cast hzi_le.2⟩
    exact (Finset.finite_toSet _).subset hsub
  -- Lower bound on upperDensity n C
  have h_dens : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal / |M.det| ≤
      upperDensity n C := by
    let g : ℝ → ℝ := fun R =>
      ((R - 1 - K) / R) ^ n *
        ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal / |M.det|)
    let f : ℝ → ℝ := fun R =>
      (volume ((⋃ x ∈ C, Metric.ball x 1) ∩
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal /
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal
    have hg_le_f : ∀ᶠ R in Filter.atTop, g R ≤ f R := by
      filter_upwards [Filter.eventually_gt_atTop (1 + K)] with R hR
      have hR_pos : 0 < R := by linarith
      have hR1K_pos : 0 < R - 1 - K := by linarith
      let FR : Finset (Fin n → ℤ) := (h_finite R).toFinset
      have hFR_mem : ∀ z, z ∈ FR ↔ ‖center z‖ < R - 1 := fun z =>
        (h_finite R).mem_toFinset
      -- Covering: ball 0 (R - 1 - K) ⊆ ⋃ z ∈ FR, (center z +ᵥ F)
      have hcover : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R - 1 - K) ⊆
          ⋃ z ∈ FR, (fun w => center z + w) '' F := by
        intro y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        let u := eT.symm y
        let z : Fin n → ℤ := fun i => ⌊u i⌋
        let q : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => Int.fract (u i))
        have hq_mem : q ∈ Q := fun i => ⟨Int.fract_nonneg (u i), Int.fract_lt_one (u i)⟩
        have hu_eq : u = zvec z + q := by
          ext i
          simp [zvec, z, q, Int.floor_add_fract]
        have hy_eq : y = center z + T q := by
          have : y = T u := by
            change y = eT (eT.symm y)
            exact (eT.apply_symm_apply y).symm
          rw [this, hu_eq, map_add]
        have hTq_mem : T q ∈ F := ⟨q, hq_mem, rfl⟩
        have hz_norm : ‖center z‖ < R - 1 := by
          have h1 : center z = y - T q := eq_sub_of_add_eq hy_eq.symm
          rw [h1]
          calc ‖y - T q‖ ≤ ‖y‖ + ‖T q‖ := norm_sub_le y (T q)
            _ < (R - 1 - K) + K := add_lt_add hy (hF_bound (T q) hTq_mem)
            _ = R - 1 := by ring
        rw [Set.mem_iUnion₂]
        exact ⟨z, (hFR_mem z).2 hz_norm, T q, hTq_mem, hy_eq.symm⟩
      -- Volume of covered ball ≤ FR.card * volume F
      have hcov_vol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R - 1 - K)) ≤
          (FR.card : ℝ≥0∞) * ENNReal.ofReal |M.det| := by
        calc volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R - 1 - K))
            ≤ volume (⋃ z ∈ FR, (fun w => center z + w) '' F) := measure_mono hcover
          _ ≤ ∑ z ∈ FR, volume ((fun w => center z + w) '' F) := measure_biUnion_finset_le _ _
          _ = ∑ _z ∈ FR, volume F := by
              refine Finset.sum_congr rfl fun z _ => ?_
              have hpre : (fun w => center z + w) '' F = (fun w => -center z + w) ⁻¹' F := by
                ext w
                simp only [Set.mem_image, Set.mem_preimage]
                constructor
                · rintro ⟨f, hf, rfl⟩
                  simpa using hf
                · intro hw
                  exact ⟨-center z + w, hw, by simp⟩
              rw [hpre, measure_preimage_add]
          _ = (FR.card : ℝ≥0∞) * ENNReal.ofReal |M.det| := by
              rw [hF_vol, Finset.sum_const, nsmul_eq_mul]
      -- Packing: ⋃ z ∈ FR, ball (center z) 1 ⊆ (⋃ x ∈ C, ball x 1) ∩ ball 0 R
      have hpack_sub : ⋃ z ∈ FR, Metric.ball (center z) 1 ⊆
          (⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
        intro y hy
        rw [Set.mem_iUnion₂] at hy
        rcases hy with ⟨z, hzFR, hyz⟩
        refine ⟨Set.mem_iUnion₂.2 ⟨center z, ⟨z, rfl⟩, hyz⟩, ?_⟩
        rw [Metric.mem_ball, dist_zero_right]
        rw [Metric.mem_ball, dist_eq_norm] at hyz
        have hz_lt : ‖center z‖ < R - 1 := (hFR_mem z).1 hzFR
        calc ‖y‖ = ‖(y - center z) + center z‖ := by rw [sub_add_cancel]
          _ ≤ ‖y - center z‖ + ‖center z‖ := norm_add_le _ _
          _ < 1 + (R - 1) := add_lt_add hyz hz_lt
          _ = R := by ring
      have hpack_disj : (FR : Set (Fin n → ℤ)).PairwiseDisjoint
          (fun z => Metric.ball (center z) 1) := by
        intro z₁ _ z₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro y hy1 hy2
        rw [Metric.mem_ball] at hy1 hy2
        have h2 := hC_pack (center z₁) ⟨z₁, rfl⟩ (center z₂) ⟨z₂, rfl⟩ (hcenter_inj.ne hne)
        linarith [dist_triangle (center z₁) y (center z₂), dist_comm (center z₁) y]
      have hpack_vol : (FR.card : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
          volume ((⋃ x ∈ C, Metric.ball x 1) ∩
            Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
        have hball_eq : ∀ z, volume (Metric.ball (center z) 1) =
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := fun z => by
          rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
        calc (FR.card : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
            = ∑ z ∈ FR, volume (Metric.ball (center z) 1) := by
              simp_rw [hball_eq]
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = volume (⋃ z ∈ FR, Metric.ball (center z) 1) := by
              rw [measure_biUnion_finset hpack_disj (fun _ _ => measurableSet_ball)]
          _ ≤ volume ((⋃ x ∈ C, Metric.ball x 1) ∩
                Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) := measure_mono hpack_sub
      -- Convert to ℝ and combine
      have hdet_pos : 0 < |M.det| := abs_pos.2 hdet
      have hcov_real : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R - 1 - K))).toReal ≤
          (FR.card : ℝ) * |M.det| := by
        have htop : (FR.card : ℝ≥0∞) * ENNReal.ofReal |M.det| ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
        have := ENNReal.toReal_mono htop hcov_vol
        rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hdet_pos.le] at this
      have hpack_real : (FR.card : ℝ) *
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ≤
          (volume ((⋃ x ∈ C, Metric.ball x 1) ∩
            Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal := by
        have htop : volume ((⋃ x ∈ C, Metric.ball x 1) ∩
            Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) ≠ ⊤ := by
          refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_right)
          rw [EuclideanSpace.volume_ball]
          exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
        have := ENNReal.toReal_mono htop hpack_vol
        rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
      -- Compute ball volume ratios
      let c_n : ℝ := Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)
      have hgamma : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
      have hc_pos : 0 < c_n := by positivity
      have hball_vol : ∀ r : ℝ, 0 < r →
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)).toReal = r ^ n * c_n := by
        intro r hr
        rw [EuclideanSpace.volume_ball]
        simp only [Fintype.card_fin]
        rw [ENNReal.toReal_mul, ← ENNReal.ofReal_pow hr.le,
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hc_pos.le]
      rw [hball_vol (R - 1 - K) hR1K_pos] at hcov_real
      have hFR_lb : (R - 1 - K) ^ n * c_n / |M.det| ≤ (FR.card : ℝ) :=
        (div_le_iff₀ hdet_pos).2 hcov_real
      have hvol1_eq : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal = c_n := by
        rw [hball_vol 1 zero_lt_one, one_pow, one_mul]
      have hvolR_eq : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal = R ^ n * c_n :=
        hball_vol R hR_pos
      have hvolR_pos : 0 < R ^ n * c_n := by positivity
      calc g R
          = ((R - 1 - K) / R) ^ n * (c_n / |M.det|) := by simp [g, hvol1_eq]
        _ = ((R - 1 - K) ^ n * c_n / |M.det|) * c_n / (R ^ n * c_n) := by
            rw [div_pow]
            field_simp [hR_pos.ne', hc_pos.ne', hdet_pos.ne']
        _ ≤ ((FR.card : ℝ) * c_n) / (R ^ n * c_n) := by
            refine div_le_div_of_nonneg_right ?_ hvolR_pos.le
            exact mul_le_mul_of_nonneg_right hFR_lb hc_pos.le
        _ = ((FR.card : ℝ) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) /
              (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal := by
            rw [hvol1_eq, hvolR_eq]
        _ ≤ f R := div_le_div_of_nonneg_right hpack_real (by rw [hvolR_eq]; exact hvolR_pos.le)
    -- Now take limsup!
    have hg_tendsto : Filter.Tendsto g Filter.atTop
        (𝓝 ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal / |M.det|)) := by
      have hlim_ratio : Filter.Tendsto (fun R : ℝ => (R - 1 - K) / R) Filter.atTop (𝓝 1) := by
        have hsub : Filter.Tendsto (fun R : ℝ => 1 - (1 + K) / R) Filter.atTop (𝓝 (1 - 0)) := by
          refine tendsto_const_nhds.sub ?_
          exact tendsto_const_nhds.div_atTop tendsto_id
        rw [sub_zero] at hsub
        refine hsub.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
        field_simp [hR.ne']
        ring
      have hpow : Filter.Tendsto (fun R : ℝ => ((R - 1 - K) / R) ^ n) Filter.atTop (𝓝 (1 ^ n)) :=
        hlim_ratio.pow n
      rw [one_pow] at hpow
      simpa [g] using hpow.mul tendsto_const_nhds
    have hf_bdd : Filter.atTop.IsBoundedUnder (· ≤ ·) f := by
      refine ⟨1, Filter.eventually_atTop.2 ⟨1, fun R hR => ?_⟩⟩
      have hR_pos : 0 < R := by linarith
      have hvol_pos : (0 : ℝ) < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal := by
        rw [EuclideanSpace.volume_ball]
        simp only [Fintype.card_fin]
        have hgamma : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
        have hpi : 0 < Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by positivity
        rw [ENNReal.toReal_mul, ← ENNReal.ofReal_pow hR_pos.le,
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hpi.le]
        positivity
      have hsub : (volume ((⋃ x ∈ C, Metric.ball x 1) ∩
            Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal ≤
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal := by
        refine ENNReal.toReal_mono ?_ (measure_mono Set.inter_subset_right)
        rw [EuclideanSpace.volume_ball]
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
      exact (div_le_one hvol_pos).2 hsub
    have h_eq : Filter.limsup g Filter.atTop =
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal / |M.det| :=
      hg_tendsto.limsup_eq
    unfold upperDensity
    rw [← h_eq]
    exact Filter.limsup_le_limsup hg_le_f hg_tendsto.isCoboundedUnder_le hf_bdd
  exact h_dens.trans (le_csSup (spherePackingDensity_bddAbove n hn) ⟨C, hC_pack, rfl⟩)

lemma int_one_le_sq {a : ℤ} (ha : a ≠ 0) : (1 : ℤ) ≤ a ^ 2 := by
  have h : a ≤ -1 ∨ 1 ≤ a := by omega
  rcases h with h | h <;> nlinarith

/-- Parity minimal-norm lemma for D_n: nonzero integer vectors with even sum have squared
norm at least 2. -/
lemma int_even_sum_sq_ge_two {m : ℕ} (x : Fin m → ℤ) (hx_ne : x ≠ 0)
    (hx_even : ∃ k : ℤ, ∑ i : Fin m, x i = 2 * k) :
    (2 : ℤ) ≤ ∑ i : Fin m, x i ^ 2 := by
  by_cases htwo : ∃ i j : Fin m, i ≠ j ∧ x i ≠ 0 ∧ x j ≠ 0
  · rcases htwo with ⟨i, j, hij, hi, hj⟩
    have hi1 : (1 : ℤ) ≤ x i ^ 2 := int_one_le_sq hi
    have hj1 : (1 : ℤ) ≤ x j ^ 2 := int_one_le_sq hj
    have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum : ∑ l ∈ ({i, j} : Finset (Fin m)), x l ^ 2 ≤ ∑ l : Fin m, x l ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ => sq_nonneg (x l)
    rw [Finset.sum_pair hij] at hsum
    linarith
  · push Not at htwo
    have hex : ∃ i : Fin m, x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx_ne (funext h)
    rcases hex with ⟨i, hi⟩
    have hzero : ∀ j : Fin m, j ≠ i → x j = 0 := fun j hji =>
      htwo i j hji.symm hi
    have hsum_eq : ∑ l : Fin m, x l = x i :=
      Finset.sum_eq_single i (fun j _ hji => hzero j hji) (fun h => absurd (Finset.mem_univ i) h)
    rcases hx_even with ⟨k, hk⟩
    rw [hsum_eq] at hk
    have hk_ne : k ≠ 0 := by
      rintro rfl
      exact hi (by linarith)
    have hk1 : (1 : ℤ) ≤ k ^ 2 := int_one_le_sq hk_ne
    have hxi_sq : (4 : ℤ) ≤ x i ^ 2 := by
      rw [hk]
      nlinarith
    have hle : x i ^ 2 ≤ ∑ l : Fin m, x l ^ 2 :=
      Finset.single_le_sum (fun l _ => sq_nonneg (x l)) (Finset.mem_univ i)
    linarith

/-- Matrix for scaled D_n (n ≥ 1). -/
noncomputable def matD (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i.val = 0 then (if j.val = 0 then 2 * Real.sqrt 2 else Real.sqrt 2)
    else (if i = j then Real.sqrt 2 else 0)

lemma matD_upper (n : ℕ) : (matD n).IsUpperTriangular := by
  intro i j hij
  simp only [matD, Matrix.of_apply]
  have hij_val : j.val < i.val := hij
  have hi0 : i.val ≠ 0 := by omega
  have hij_ne : i ≠ j := ne_of_gt hij
  simp [hi0, hij_ne]

lemma matD_det (n : ℕ) (hn : 0 < n) : (matD n).det = 2 * Real.sqrt 2 ^ n := by
  rw [Matrix.det_of_isUpperTriangular (matD_upper n)]
  let i0 : Fin n := ⟨0, hn⟩
  have hprod : ∏ i : Fin n, matD n i i =
      matD n i0 i0 * ∏ i ∈ Finset.univ.erase i0, matD n i i := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => matD n i i) (Finset.mem_univ i0)]
  rw [hprod]
  have h0 : matD n i0 i0 = 2 * Real.sqrt 2 := by simp [matD, i0]
  have hrest : ∏ i ∈ Finset.univ.erase i0, matD n i i = Real.sqrt 2 ^ (n - 1) := by
    have hcongr : ∏ i ∈ Finset.univ.erase i0, matD n i i =
        ∏ _i ∈ Finset.univ.erase i0, Real.sqrt 2 := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hine : i ≠ i0 := (Finset.mem_erase.1 hi).1
      have hi0 : i.val ≠ 0 := fun h => hine (Fin.ext h)
      simp [matD, hi0]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
      Finset.card_univ, Fintype.card_fin]
  rw [h0, hrest]
  have hn1 : n = (n - 1) + 1 := by omega
  conv_rhs => rw [hn1, pow_succ]
  ring

lemma matD_pack (n : ℕ) (hn : 0 < n) (z : Fin n → ℤ) (hz : z ≠ 0) :
    4 ≤ ∑ i : Fin n, (∑ j : Fin n, matD n i j * (z j : ℝ)) ^ 2 := by
  let i0 : Fin n := ⟨0, hn⟩
  let x : Fin n → ℤ := fun i =>
    if i = i0 then 2 * z i0 + ∑ j ∈ Finset.univ.erase i0, z j else z i
  have hx_ne : x ≠ 0 := by
    intro h0
    apply hz
    ext i
    by_cases hi : i = i0
    · subst hi
      have hrest : ∀ j ∈ Finset.univ.erase i0, z j = 0 := fun j hj => by
        have hji : j ≠ i0 := (Finset.mem_erase.1 hj).1
        have := congr_fun h0 j
        simpa [x, hji] using this
      have hsum0 : ∑ j ∈ Finset.univ.erase i0, z j = 0 :=
        Finset.sum_eq_zero hrest
      have hi0 : x i0 = 0 := congr_fun h0 i0
      dsimp only [x] at hi0
      rw [if_pos rfl, hsum0, add_zero] at hi0
      simp only [Pi.zero_apply]
      omega
    · have := congr_fun h0 i
      simpa [x, hi] using this
  have hx_even : ∃ k : ℤ, ∑ i : Fin n, x i = 2 * k := by
    refine ⟨z i0 + ∑ j ∈ Finset.univ.erase i0, z j, ?_⟩
    rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i0)]
    have hx0 : x i0 = 2 * z i0 + ∑ j ∈ Finset.univ.erase i0, z j := by simp [x]
    have hrest : ∑ i ∈ Finset.univ.erase i0, x i = ∑ i ∈ Finset.univ.erase i0, z i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ i0 := (Finset.mem_erase.1 hi).1
      simp [x, hne]
    rw [hx0, hrest]
    ring
  have hx2 : (2 : ℤ) ≤ ∑ i : Fin n, x i ^ 2 := int_even_sum_sq_ge_two x hx_ne hx_even
  have hrow : ∀ i : Fin n, ∑ j : Fin n, matD n i j * (z j : ℝ) = Real.sqrt 2 * (x i : ℝ) := by
    intro i
    by_cases hi : i = i0
    · subst hi
      rw [← Finset.add_sum_erase Finset.univ (fun j => matD n i0 j * (z j : ℝ)) (Finset.mem_univ i0)]
      have hm0 : matD n i0 i0 = 2 * Real.sqrt 2 := by simp [matD, i0]
      have hrest : ∑ j ∈ Finset.univ.erase i0, matD n i0 j * (z j : ℝ) =
          ∑ j ∈ Finset.univ.erase i0, Real.sqrt 2 * (z j : ℝ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ i0 := (Finset.mem_erase.1 hj).1
        have hj0 : j.val ≠ 0 := fun h => hne (Fin.ext h)
        simp [matD, i0, hj0]
      rw [hm0, hrest, ← Finset.mul_sum]
      simp only [x, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sum]
      ring
    · have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      have hsum : ∑ j : Fin n, matD n i j * (z j : ℝ) = matD n i i * (z i : ℝ) :=
        Finset.sum_eq_single i (fun j _ hji => by simp [matD, hi0, hji.symm])
          (fun h => absurd (Finset.mem_univ i) h)
      rw [hsum]
      simp [matD, hi0, x, hi]
  have hsq_eq : ∑ i : Fin n, (∑ j : Fin n, matD n i j * (z j : ℝ)) ^ 2 =
      2 * ((∑ i : Fin n, x i ^ 2 : ℤ) : ℝ) := by
    simp_rw [hrow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Finset.mul_sum]
    congr 1
    push_cast
    rfl
  rw [hsq_eq]
  have hx2R : (2 : ℝ) ≤ ((∑ i : Fin n, x i ^ 2 : ℤ) : ℝ) := by exact_mod_cast hx2
  linarith

/-- Matrix for scaled E_6 in R^6. -/
noncomputable def matE6 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    if i = 0 then
      if j = 0 then 2 * Real.sqrt 2
      else if j = 5 then Real.sqrt 2 / 2
      else Real.sqrt 2
    else if i = 5 then
      if j = 5 then Real.sqrt 6 / 2 else 0
    else
      if j = i then Real.sqrt 2
      else if j = 5 then Real.sqrt 2 / 2
      else 0

lemma matE6_upper : matE6.IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [matE6]

lemma matE6_det : matE6.det = 8 * Real.sqrt 3 := by
  rw [Matrix.det_of_isUpperTriangular matE6_upper, Fin.prod_univ_six]
  have d0 : matE6 0 0 = 2 * Real.sqrt 2 := by simp [matE6]
  have d1 : matE6 1 1 = Real.sqrt 2 := by simp [matE6]
  have d2 : matE6 2 2 = Real.sqrt 2 := by simp [matE6]
  have d3 : matE6 3 3 = Real.sqrt 2 := by simp [matE6]
  have d4 : matE6 4 4 = Real.sqrt 2 := by simp [matE6]
  have d5 : matE6 5 5 = Real.sqrt 6 / 2 := by simp [matE6]
  rw [d0, d1, d2, d3, d4, d5]
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [h6]
  calc 2 * Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 *
        (Real.sqrt 2 * Real.sqrt 3 / 2)
      = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt 2) *
          (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt 3 := by ring
    _ = 8 * Real.sqrt 3 := by rw [h2]; ring

lemma matE6_pack (z : Fin 6 → ℤ) (hz : z ≠ 0) :
    4 ≤ ∑ i : Fin 6, (∑ j : Fin 6, matE6 i j * (z j : ℝ)) ^ 2 := by
  let u0 : ℤ := 4 * z 0 + 2 * (z 1 + z 2 + z 3 + z 4) + z 5
  let u1 : ℤ := 2 * z 1 + z 5
  let u2 : ℤ := 2 * z 2 + z 5
  let u3 : ℤ := 2 * z 3 + z 5
  let u4 : ℤ := 2 * z 4 + z 5
  let u5 : ℤ := z 5
  have r0 : ∑ j : Fin 6, matE6 0 j * (z j : ℝ) = Real.sqrt 2 / 2 * (u0 : ℝ) := by
    rw [Fin.sum_univ_six]
    simp only [matE6, Matrix.of_apply]
    norm_num [Fin.ext_iff]
    push_cast [u0]; ring
  have r1 : ∑ j : Fin 6, matE6 1 j * (z j : ℝ) = Real.sqrt 2 / 2 * (u1 : ℝ) := by
    rw [Fin.sum_univ_six]
    simp only [matE6, Matrix.of_apply]
    norm_num [Fin.ext_iff]
    push_cast [u1]; ring
  have r2 : ∑ j : Fin 6, matE6 2 j * (z j : ℝ) = Real.sqrt 2 / 2 * (u2 : ℝ) := by
    rw [Fin.sum_univ_six]
    simp only [matE6, Matrix.of_apply]
    norm_num [Fin.ext_iff]
    push_cast [u2]; ring
  have r3 : ∑ j : Fin 6, matE6 3 j * (z j : ℝ) = Real.sqrt 2 / 2 * (u3 : ℝ) := by
    rw [Fin.sum_univ_six]
    simp only [matE6, Matrix.of_apply]
    norm_num [Fin.ext_iff]
    push_cast [u3]; ring
  have r4 : ∑ j : Fin 6, matE6 4 j * (z j : ℝ) = Real.sqrt 2 / 2 * (u4 : ℝ) := by
    rw [Fin.sum_univ_six]
    simp only [matE6, Matrix.of_apply]
    norm_num [Fin.ext_iff]
    push_cast [u4]; ring
  have r5 : ∑ j : Fin 6, matE6 5 j * (z j : ℝ) = Real.sqrt 6 / 2 * (u5 : ℝ) := by
    rw [Fin.sum_univ_six]
    simp only [matE6, Matrix.of_apply]
    norm_num [Fin.ext_iff]
    push_cast [u5]; ring
  have hsum_sq : ∑ i : Fin 6, (∑ j : Fin 6, matE6 i j * (z j : ℝ)) ^ 2 =
      ((u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 + 3 * u5 ^ 2 : ℤ) : ℝ) / 2 := by
    rw [Fin.sum_univ_six, r0, r1, r2, r3, r4, r5]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    push_cast
    ring_nf
    rw [h2, h6]
    ring
  rw [hsum_sq]
  suffices hint : (8 : ℤ) ≤ u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 + 3 * u5 ^ 2 by
    have : (8 : ℝ) ≤ ((u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 + 3 * u5 ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast hint
    linarith
  rcases Int.even_or_odd (z 5) with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- z 5 = k + k (even)
    have hz5 : z 5 = 2 * k := by omega
    let m : Fin 5 → ℤ := fun i => match i with
      | 0 => 2 * z 0 + z 1 + z 2 + z 3 + z 4 + k
      | 1 => z 1 + k
      | 2 => z 2 + k
      | 3 => z 3 + k
      | 4 => z 4 + k
    have hfactor : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 + 3 * u5 ^ 2 =
        4 * (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2 + m 4 ^ 2 + 3 * k ^ 2) := by
      simp only [u0, u1, u2, u3, u4, u5, hz5, m]
      ring
    rw [hfactor]
    by_cases hk0 : k = 0
    · subst hk0
      have hm_ne : m ≠ 0 := by
        intro h0
        apply hz
        have h1' : z 1 = 0 := by simpa [m] using congr_fun h0 1
        have h2' : z 2 = 0 := by simpa [m] using congr_fun h0 2
        have h3' : z 3 = 0 := by simpa [m] using congr_fun h0 3
        have h4' : z 4 = 0 := by simpa [m] using congr_fun h0 4
        have h0' : z 0 = 0 := by
          have := congr_fun h0 0
          simp only [m, h1', h2', h3', h4', Pi.zero_apply, add_zero] at this
          omega
        ext i
        fin_cases i
        · exact h0'
        · exact h1'
        · exact h2'
        · exact h3'
        · exact h4'
        · exact hz5
      have hm_even : ∃ q : ℤ, ∑ i : Fin 5, m i = 2 * q := by
        refine ⟨z 0 + z 1 + z 2 + z 3 + z 4, ?_⟩
        rw [Fin.sum_univ_five]
        simp only [m, add_zero]
        ring
      have hm2 := int_even_sum_sq_ge_two m hm_ne hm_even
      rw [Fin.sum_univ_five] at hm2
      linarith
    · have hk1 : (1 : ℤ) ≤ k ^ 2 := int_one_le_sq hk0
      have hnn : 0 ≤ m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2 + m 4 ^ 2 := by positivity
      linarith
  · -- z 5 = 2 * k + 1 (odd)
    have hsq_ge_one : ∀ a : ℤ, Odd a → (1 : ℤ) ≤ a ^ 2 := fun a ha =>
      int_one_le_sq (by rintro rfl; exact (by decide : ¬ Odd (0 : ℤ)) ha)
    have h0 : Odd u0 := ⟨2 * z 0 + z 1 + z 2 + z 3 + z 4 + k, by simp only [u0, hk]; ring⟩
    have h1 : Odd u1 := ⟨z 1 + k, by simp only [u1, hk]; ring⟩
    have h2 : Odd u2 := ⟨z 2 + k, by simp only [u2, hk]; ring⟩
    have h3 : Odd u3 := ⟨z 3 + k, by simp only [u3, hk]; ring⟩
    have h4 : Odd u4 := ⟨z 4 + k, by simp only [u4, hk]; ring⟩
    have h5 : Odd u5 := ⟨k, by dsimp [u5]; exact hk⟩
    linarith [hsq_ge_one u0 h0, hsq_ge_one u1 h1, hsq_ge_one u2 h2,
      hsq_ge_one u3 h3, hsq_ge_one u4 h4, hsq_ge_one u5 h5]

/-- Matrix for scaled E_7 in R^7. -/
noncomputable def matE7 : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j =>
    if i = 0 then
      if j = 0 then 2 * Real.sqrt 2
      else if j = 6 then -Real.sqrt 2 / 2
      else Real.sqrt 2
    else if i = 6 then
      if j = 6 then 1 else 0
    else
      if j = i then Real.sqrt 2
      else if j = 6 then Real.sqrt 2 / 2
      else 0

lemma matE7_upper : matE7.IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [matE7]

lemma matE7_det : matE7.det = 16 := by
  rw [Matrix.det_of_isUpperTriangular matE7_upper, Fin.prod_univ_seven]
  have d0 : matE7 0 0 = 2 * Real.sqrt 2 := by simp [matE7]
  have d1 : matE7 1 1 = Real.sqrt 2 := by simp [matE7]
  have d2 : matE7 2 2 = Real.sqrt 2 := by simp [matE7]
  have d3 : matE7 3 3 = Real.sqrt 2 := by simp [matE7]
  have d4 : matE7 4 4 = Real.sqrt 2 := by simp [matE7]
  have d5 : matE7 5 5 = Real.sqrt 2 := by simp [matE7]
  have d6 : matE7 6 6 = 1 := by simp [matE7]
  rw [d0, d1, d2, d3, d4, d5, d6]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc 2 * Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 * 1
      = 2 * (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt 2) *
          (Real.sqrt 2 * Real.sqrt 2) := by ring
    _ = 16 := by rw [h2]; norm_num

lemma matE7_pack (z : Fin 7 → ℤ) (hz : z ≠ 0) :
    4 ≤ ∑ i : Fin 7, (∑ j : Fin 7, matE7 i j * (z j : ℝ)) ^ 2 := by
  let u0 : ℤ := 4 * z 0 + 2 * (z 1 + z 2 + z 3 + z 4 + z 5) - z 6
  let u1 : ℤ := 2 * z 1 + z 6
  let u2 : ℤ := 2 * z 2 + z 6
  let u3 : ℤ := 2 * z 3 + z 6
  let u4 : ℤ := 2 * z 4 + z 6
  let u5 : ℤ := 2 * z 5 + z 6
  let u6 : ℤ := z 6
  have r0 : ∑ j : Fin 7, matE7 0 j * (z j : ℝ) = Real.sqrt 2 / 2 * (u0 : ℝ) := by
    rw [Fin.sum_univ_seven]
    simp only [matE7, Matrix.of_apply]
    norm_num [Fin.ext_iff]
    push_cast [u0]; ring
  have r1 : ∑ j : Fin 7, matE7 1 j * (z j : ℝ) = Real.sqrt 2 / 2 * (u1 : ℝ) := by
    rw [Fin.sum_univ_seven]
    simp only [matE7, Matrix.of_apply]
    norm_num [Fin.ext_iff]
    push_cast [u1]; ring
  have r2 : ∑ j : Fin 7, matE7 2 j * (z j : ℝ) = Real.sqrt 2 / 2 * (u2 : ℝ) := by
    rw [Fin.sum_univ_seven]
    simp only [matE7, Matrix.of_apply]
    norm_num [Fin.ext_iff]
    push_cast [u2]; ring
  have r3 : ∑ j : Fin 7, matE7 3 j * (z j : ℝ) = Real.sqrt 2 / 2 * (u3 : ℝ) := by
    rw [Fin.sum_univ_seven]
    simp only [matE7, Matrix.of_apply]
    norm_num [Fin.ext_iff]
    push_cast [u3]; ring
  have r4 : ∑ j : Fin 7, matE7 4 j * (z j : ℝ) = Real.sqrt 2 / 2 * (u4 : ℝ) := by
    rw [Fin.sum_univ_seven]
    simp only [matE7, Matrix.of_apply]
    norm_num [Fin.ext_iff]
    push_cast [u4]; ring
  have r5 : ∑ j : Fin 7, matE7 5 j * (z j : ℝ) = Real.sqrt 2 / 2 * (u5 : ℝ) := by
    rw [Fin.sum_univ_seven]
    simp only [matE7, Matrix.of_apply]
    norm_num [Fin.ext_iff]
    push_cast [u5]; ring
  have r6 : ∑ j : Fin 7, matE7 6 j * (z j : ℝ) = (u6 : ℝ) := by
    rw [Fin.sum_univ_seven]
    simp only [matE7, Matrix.of_apply]
    norm_num [Fin.ext_iff]
    push_cast [u6]; ring
  have hsum_sq : ∑ i : Fin 7, (∑ j : Fin 7, matE7 i j * (z j : ℝ)) ^ 2 =
      ((u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 + u5 ^ 2 + 2 * u6 ^ 2 : ℤ) : ℝ) / 2 := by
    rw [Fin.sum_univ_seven, r0, r1, r2, r3, r4, r5, r6]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    push_cast
    ring_nf
    rw [h2]
    ring
  rw [hsum_sq]
  suffices hint : (8 : ℤ) ≤
      u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 + u5 ^ 2 + 2 * u6 ^ 2 by
    have : (8 : ℝ) ≤
        ((u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 + u5 ^ 2 + 2 * u6 ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast hint
    linarith
  rcases Int.even_or_odd (z 6) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hz6 : z 6 = 2 * k := by omega
    let m : Fin 6 → ℤ := fun i => match i with
      | 0 => 2 * z 0 + z 1 + z 2 + z 3 + z 4 + z 5 - k
      | 1 => z 1 + k
      | 2 => z 2 + k
      | 3 => z 3 + k
      | 4 => z 4 + k
      | 5 => z 5 + k
    have hfactor : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 + u5 ^ 2 + 2 * u6 ^ 2 =
        4 * (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2 + m 4 ^ 2 + m 5 ^ 2 + 2 * k ^ 2) := by
      simp only [u0, u1, u2, u3, u4, u5, u6, hz6, m]
      ring
    rw [hfactor]
    by_cases hk0 : k = 0
    · subst hk0
      have hm_ne : m ≠ 0 := by
        intro h0
        apply hz
        have h1' : z 1 = 0 := by simpa [m] using congr_fun h0 1
        have h2' : z 2 = 0 := by simpa [m] using congr_fun h0 2
        have h3' : z 3 = 0 := by simpa [m] using congr_fun h0 3
        have h4' : z 4 = 0 := by simpa [m] using congr_fun h0 4
        have h5' : z 5 = 0 := by simpa [m] using congr_fun h0 5
        have h0' : z 0 = 0 := by
          have := congr_fun h0 0
          simp only [m, h1', h2', h3', h4', h5', Pi.zero_apply, sub_zero, add_zero] at this
          omega
        ext i
        fin_cases i
        · exact h0'
        · exact h1'
        · exact h2'
        · exact h3'
        · exact h4'
        · exact h5'
        · exact hz6
      have hm_even : ∃ q : ℤ, ∑ i : Fin 6, m i = 2 * q := by
        refine ⟨z 0 + z 1 + z 2 + z 3 + z 4 + z 5, ?_⟩
        rw [Fin.sum_univ_six]
        simp only [m, sub_zero, add_zero]
        ring
      have hm2 := int_even_sum_sq_ge_two m hm_ne hm_even
      rw [Fin.sum_univ_six] at hm2
      linarith
    · have hk1 : (1 : ℤ) ≤ k ^ 2 := int_one_le_sq hk0
      have hnn : 0 ≤ m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2 + m 4 ^ 2 + m 5 ^ 2 := by positivity
      linarith
  · have hsq_ge_one : ∀ a : ℤ, Odd a → (1 : ℤ) ≤ a ^ 2 := fun a ha =>
      int_one_le_sq (by rintro rfl; exact (by decide : ¬ Odd (0 : ℤ)) ha)
    have h0 : Odd u0 := ⟨2 * z 0 + z 1 + z 2 + z 3 + z 4 + z 5 - k - 1,
      by simp only [u0, hk]; ring⟩
    have h1 : Odd u1 := ⟨z 1 + k, by simp only [u1, hk]; ring⟩
    have h2 : Odd u2 := ⟨z 2 + k, by simp only [u2, hk]; ring⟩
    have h3 : Odd u3 := ⟨z 3 + k, by simp only [u3, hk]; ring⟩
    have h4 : Odd u4 := ⟨z 4 + k, by simp only [u4, hk]; ring⟩
    have h5 : Odd u5 := ⟨z 5 + k, by simp only [u5, hk]; ring⟩
    have h6 : Odd u6 := ⟨k, by dsimp [u6]; exact hk⟩
    linarith [hsq_ge_one u0 h0, hsq_ge_one u1 h1, hsq_ge_one u2 h2,
      hsq_ge_one u3 h3, hsq_ge_one u4 h4, hsq_ge_one u5 h5, hsq_ge_one u6 h6]

/-- Unit ball volumes in dimensions 4, 5, 6, 7. -/
lemma vol_ball_4 :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)).toReal = Real.pi ^ 2 / 2 := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat]
  have hgamma : Real.Gamma ((4 : ℝ) / 2 + 1) = 2 := by
    have : (4 : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]
    norm_num
  have hpi : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
    calc Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 := by ring
      _ = Real.pi ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le]
  rw [hgamma, hpi, ENNReal.toReal_ofReal (by positivity)]

lemma vol_ball_5 :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 1)).toReal = 8 * Real.pi ^ 2 / 15 := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat]
  have hgamma : Real.Gamma ((5 : ℝ) / 2 + 1) = 15 * Real.sqrt Real.pi / 8 := by
    have : (5 : ℝ) / 2 + 1 = ((3 : ℕ) : ℝ) + 1 / 2 := by norm_num
    rw [this, Real.Gamma_nat_add_half]
    norm_num [Nat.doubleFactorial]
  have hpi : Real.sqrt Real.pi ^ 5 = Real.pi ^ 2 * Real.sqrt Real.pi := by
    calc Real.sqrt Real.pi ^ 5 = (Real.sqrt Real.pi ^ 2) ^ 2 * Real.sqrt Real.pi := by ring
      _ = Real.pi ^ 2 * Real.sqrt Real.pi := by rw [Real.sq_sqrt Real.pi_pos.le]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [hgamma, hpi, ENNReal.toReal_ofReal (by positivity)]
  field_simp [hsqrt_ne]

lemma vol_ball_6 :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 1)).toReal = Real.pi ^ 3 / 6 := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat]
  have hgamma : Real.Gamma ((6 : ℝ) / 2 + 1) = 6 := by
    have : (6 : ℝ) / 2 + 1 = ((3 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]
    norm_num
  have hpi : Real.sqrt Real.pi ^ 6 = Real.pi ^ 3 := by
    calc Real.sqrt Real.pi ^ 6 = (Real.sqrt Real.pi ^ 2) ^ 3 := by ring
      _ = Real.pi ^ 3 := by rw [Real.sq_sqrt Real.pi_pos.le]
  rw [hgamma, hpi, ENNReal.toReal_ofReal (by positivity)]

lemma vol_ball_7 :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 7)) 1)).toReal = 16 * Real.pi ^ 3 / 105 := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat]
  have hgamma : Real.Gamma ((7 : ℝ) / 2 + 1) = 105 * Real.sqrt Real.pi / 16 := by
    have : (7 : ℝ) / 2 + 1 = ((4 : ℕ) : ℝ) + 1 / 2 := by norm_num
    rw [this, Real.Gamma_nat_add_half]
    norm_num [Nat.doubleFactorial]
  have hpi : Real.sqrt Real.pi ^ 7 = Real.pi ^ 3 * Real.sqrt Real.pi := by
    calc Real.sqrt Real.pi ^ 7 = (Real.sqrt Real.pi ^ 2) ^ 3 * Real.sqrt Real.pi := by ring
      _ = Real.pi ^ 3 * Real.sqrt Real.pi := by rw [Real.sq_sqrt Real.pi_pos.le]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [hgamma, hpi, ENNReal.toReal_ofReal (by positivity)]
  field_simp [hsqrt_ne]

end OMA.W_wp_sphere_packing_H1

theorem OMA.solution : OMA.R_wp_sphere_packing_R2.H1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- n = 4 (D₄)
    have hdet : (OMA.W_wp_sphere_packing_H1.matD 4).det = 8 := by
      rw [OMA.W_wp_sphere_packing_H1.matD_det 4 (by norm_num)]
      have h2 : Real.sqrt 2 ^ 4 = 4 := by
        calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
          _ = 4 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      rw [h2]; norm_num
    have hlb := OMA.W_wp_sphere_packing_H1.lattice_packing_lower_bound 4 (by norm_num)
      (OMA.W_wp_sphere_packing_H1.matD 4) (by rw [hdet]; norm_num)
      (OMA.W_wp_sphere_packing_H1.matD_pack 4 (by norm_num))
    rw [OMA.W_wp_sphere_packing_H1.vol_ball_4, hdet, abs_of_pos (by norm_num)] at hlb
    linarith
  · -- n = 5 (D₅)
    have hdet : (OMA.W_wp_sphere_packing_H1.matD 5).det = 8 * Real.sqrt 2 := by
      rw [OMA.W_wp_sphere_packing_H1.matD_det 5 (by norm_num)]
      have h2 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
        calc Real.sqrt 2 ^ 5 = (Real.sqrt 2 ^ 2) ^ 2 * Real.sqrt 2 := by ring
          _ = 4 * Real.sqrt 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      rw [h2]; ring
    have hdet_pos : 0 < 8 * Real.sqrt 2 := by positivity
    have hlb := OMA.W_wp_sphere_packing_H1.lattice_packing_lower_bound 5 (by norm_num)
      (OMA.W_wp_sphere_packing_H1.matD 5) (by rw [hdet]; exact hdet_pos.ne')
      (OMA.W_wp_sphere_packing_H1.matD_pack 5 (by norm_num))
    rw [OMA.W_wp_sphere_packing_H1.vol_ball_5, hdet, abs_of_pos hdet_pos] at hlb
    have hsqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have heq : (8 * Real.pi ^ 2 / 15) / (8 * Real.sqrt 2) = Real.pi ^ 2 * Real.sqrt 2 / 30 := by
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      field_simp [hs]
      nlinarith [hsqrt2]
    rwa [heq] at hlb
  · -- n = 6 (E₆)
    have hdet : OMA.W_wp_sphere_packing_H1.matE6.det = 8 * Real.sqrt 3 :=
      OMA.W_wp_sphere_packing_H1.matE6_det
    have hdet_pos : 0 < 8 * Real.sqrt 3 := by positivity
    have hlb := OMA.W_wp_sphere_packing_H1.lattice_packing_lower_bound 6 (by norm_num)
      OMA.W_wp_sphere_packing_H1.matE6 (by rw [hdet]; exact hdet_pos.ne')
      OMA.W_wp_sphere_packing_H1.matE6_pack
    rw [OMA.W_wp_sphere_packing_H1.vol_ball_6, hdet, abs_of_pos hdet_pos] at hlb
    have heq : (Real.pi ^ 3 / 6) / (8 * Real.sqrt 3) = Real.pi ^ 3 / (48 * Real.sqrt 3) := by
      ring
    rwa [heq] at hlb
  · -- n = 7 (E₇)
    have hdet : OMA.W_wp_sphere_packing_H1.matE7.det = 16 :=
      OMA.W_wp_sphere_packing_H1.matE7_det
    have hlb := OMA.W_wp_sphere_packing_H1.lattice_packing_lower_bound 7 (by norm_num)
      OMA.W_wp_sphere_packing_H1.matE7 (by rw [hdet]; norm_num)
      OMA.W_wp_sphere_packing_H1.matE7_pack
    rw [OMA.W_wp_sphere_packing_H1.vol_ball_7, hdet, abs_of_pos (by norm_num)] at hlb
    have heq : (16 * Real.pi ^ 3 / 105) / 16 = Real.pi ^ 3 / 105 := by ring
    rwa [heq] at hlb
