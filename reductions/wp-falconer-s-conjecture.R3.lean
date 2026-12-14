import OMAStatements.S_wp_falconer_s_conjecture

-- Reduction wp-falconer-s-conjecture.R3 of Falconer's conjecture
-- Credit: @bigdegenenergy
-- Besicovitch–Federer 1-rectifiability reduction of Falconer's distance conjecture:
-- H1 handles compact sets meeting a globally regular C¹ curve in positive parameter measure;
-- H2 isolates the purely 1-unrectifiable compact fractal case (zero 1D Hausdorff measure on every
-- C¹ curve image). The combination theorem proves 1D Sard's theorem for μH[1], removes critical
-- points, isolates a regular open arc, and reparametrizes via arctan to a global C¹ immersion.

namespace OMA.R_wp_falconer_s_conjecture_R3

open MeasureTheory
open scoped ENNReal NNReal Real

/-- Special case of Falconer's conjecture for compact sets intersecting a globally regular `C¹`
curve in a parameter set of positive 1-dimensional Lebesgue measure (strictly generalizing positive
`d`-dimensional measure sets via Fubini, line slices, and positive-measure subsets of spheres and
`C¹` submanifolds, including totally disconnected fat-Cantor subsets). -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ S : Set (EuclideanSpace ℝ (Fin d)), IsCompact S →
    ∀ γ : ℝ → EuclideanSpace ℝ (Fin d), ContDiff ℝ 1 γ → (∀ t : ℝ, deriv γ t ≠ 0) →
      volume {t : ℝ | γ t ∈ S} ≠ 0 →
      volume (OMA.S_wp_falconer_s_conjecture.distanceSet S) ≠ 0

/-- Complementary open core: Falconer's conjecture for purely 1-unrectifiable compact sets (compact
sets of Hausdorff dimension strictly above `d / 2` whose intersection with the image of every `C¹`
curve has zero 1-dimensional Hausdorff measure). -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ S : Set (EuclideanSpace ℝ (Fin d)), IsCompact S →
    (∀ γ : ℝ → EuclideanSpace ℝ (Fin d), ContDiff ℝ 1 γ → μH[1] (S ∩ Set.range γ) = 0) →
    (d : ℝ≥0∞) / 2 < dimH S →
    volume (OMA.S_wp_falconer_s_conjecture.distanceSet S) ≠ 0

/-- A `C¹` map out of `ℝ` sends sets of 1-dimensional Lebesgue measure zero to sets of
1-dimensional Hausdorff measure zero. -/
lemma hausdorffMeasure_one_image_eq_zero_of_volume_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) {A : Set ℝ} (hA : volume A = 0) :
    μH[1] (γ '' A) = 0 := by
  have hcover : γ '' A ⊆ ⋃ N : ℕ, γ '' (A ∩ Set.Icc (-(N : ℝ)) N) := by
    rintro y ⟨t, ht, rfl⟩
    obtain ⟨N, hN⟩ := exists_nat_ge |t|
    refine Set.mem_iUnion.mpr ⟨N, t, ⟨ht, ?_⟩, rfl⟩
    exact abs_le.mp hN
  refine measure_mono_null hcover (measure_iUnion_null fun N => ?_)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-(N : ℝ)) N) hγ.continuous_deriv_one.continuousOn
  let K : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hlip : LipschitzOnWith K γ (Set.Icc (-(N : ℝ)) N) := by
    refine Convex.lipschitzOnWith_of_nnnorm_deriv_le
      (fun x _ => hγ.differentiable_one x) (fun x hx => ?_) (convex_Icc _ _)
    exact NNReal.coe_le_coe.mp (le_trans (hC x hx) (le_max_left C 0))
  have hlipA : LipschitzOnWith K γ (A ∩ Set.Icc (-(N : ℝ)) N) :=
    hlip.mono Set.inter_subset_right
  have hvol0 : volume (A ∩ Set.Icc (-(N : ℝ)) N) = 0 :=
    measure_mono_null Set.inter_subset_left hA
  have himg := hlipA.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real, hvol0, mul_zero, nonpos_iff_eq_zero] at himg
  exact himg

/-- 1-dimensional Sard theorem for Hausdorff measure: for any `C¹` map `γ : ℝ → E`, the image of
its critical set `{t | deriv γ t = 0}` has zero 1-dimensional Hausdorff measure. -/
lemma hausdorffMeasure_one_image_deriv_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) :
    μH[1] (γ '' {t : ℝ | deriv γ t = 0}) = 0 := by
  set Z : Set ℝ := {t : ℝ | deriv γ t = 0}
  have hcover : γ '' Z ⊆ ⋃ N : ℕ, γ '' (Z ∩ Set.Icc (-(N + 1 : ℝ)) (N + 1)) := by
    rintro y ⟨t, ht, rfl⟩
    obtain ⟨N, hN⟩ := exists_nat_ge |t|
    refine Set.mem_iUnion.mpr ⟨N, t, ⟨ht, ?_⟩, rfl⟩
    have h1 := (abs_le.mp hN).1
    have h2 := (abs_le.mp hN).2
    exact ⟨by linarith, by linarith⟩
  refine measure_mono_null hcover (measure_iUnion_null fun N => ?_)
  set a : ℝ := -((N : ℝ) + 1)
  set b : ℝ := (N : ℝ) + 1
  have hab : 0 < b - a := by
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hbound : ∀ ε : ℝ, 0 < ε →
      μH[1] (γ '' (Z ∩ Set.Icc a b)) ≤ ENNReal.ofReal ((b - a) * ε) := by
    intro ε hε
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Set.Icc a b) hγ.continuous_deriv_one.continuousOn
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    obtain ⟨m0, hm0⟩ := exists_nat_gt ((b - a) / δ)
    set m : ℕ := m0 + 1
    have hm_pos : (0 : ℝ) < m := by positivity
    set step : ℝ := (b - a) / m
    have hstep_pos : 0 < step := div_pos hab hm_pos
    have hstep_lt : step < δ := by
      rw [div_lt_iff₀ hm_pos]
      have hm_gt : (b - a) / δ < m := lt_trans hm0 (by exact_mod_cast Nat.lt_succ_self m0)
      linarith [(div_lt_iff₀ hδ).mp hm_gt]
    let J : Fin m → Set ℝ := fun k =>
      Set.Icc (a + (k : ℝ) * step) (a + ((k : ℝ) + 1) * step)
    have hJ_sub : ∀ k : Fin m, J k ⊆ Set.Icc a b := by
      intro k x hx
      have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
      have hk1 : ((k : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast k.2
      have hmul : (m : ℝ) * step = b - a := mul_div_cancel₀ (b - a) hm_pos.ne'
      constructor
      · nlinarith [hx.1]
      · nlinarith [hx.2, mul_le_mul_of_nonneg_right hk1 hstep_pos.le]
    have hIcc_cov : Z ∩ Set.Icc a b ⊆ ⋃ k : Fin m, Z ∩ J k := by
      rintro x ⟨hxZ, hxa, hxb⟩
      set u : ℝ := (x - a) / step
      have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hxa) hstep_pos.le
      have hum : u ≤ m := by
        rw [div_le_iff₀ hstep_pos]
        have hmul : (m : ℝ) * step = b - a := mul_div_cancel₀ (b - a) hm_pos.ne'
        linarith
      by_cases hlt : ⌊u⌋₊ < m
      · refine Set.mem_iUnion.mpr ⟨⟨⌊u⌋₊, hlt⟩, hxZ, ?_, ?_⟩
        · have hfl : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0
          have := (le_div_iff₀ hstep_pos).mp hfl
          linarith
        · have hfl : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
          have := (div_lt_iff₀ hstep_pos).mp hfl
          linarith
      · push Not at hlt
        have hum_eq : u = m := le_antisymm hum (le_trans (by exact_mod_cast hlt) (Nat.floor_le hu0))
        have hxb_eq : x - a = (m : ℝ) * step := (div_eq_iff hstep_pos.ne').mp hum_eq
        refine Set.mem_iUnion.mpr ⟨⟨m - 1, Nat.sub_lt (Nat.succ_pos m0) zero_lt_one⟩, hxZ, ?_, ?_⟩
        · have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = m := by
            have : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le m0)
            exact_mod_cast Nat.sub_add_cancel this
          nlinarith
        · have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = m := by
            have : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le m0)
            exact_mod_cast Nat.sub_add_cancel this
          nlinarith
    have himg_cov : γ '' (Z ∩ Set.Icc a b) ⊆ ⋃ k : Fin m, γ '' (Z ∩ J k) := by
      rintro y ⟨x, hx, rfl⟩
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hIcc_cov hx)
      exact Set.mem_iUnion.mpr ⟨k, x, hk, rfl⟩
    have hk_le : ∀ k : Fin m, μH[1] (γ '' (Z ∩ J k)) ≤ ENNReal.ofReal (ε * step) := by
      intro k
      rcases (Z ∩ J k).eq_empty_or_nonempty with hemp | ⟨z, hzZ, hzJ⟩
      · simp [hemp]
      · let ε_nn : ℝ≥0 := ⟨ε, hε.le⟩
        have hlip : LipschitzOnWith ε_nn γ (J k) := by
          refine Convex.lipschitzOnWith_of_nnnorm_deriv_le
            (fun x _ => hγ.differentiable_one x) (fun x hxJ => ?_) (convex_Icc _ _)
          have hdist : dist x z < δ := by
            rw [Real.dist_eq]
            have hx1 : a + (k : ℝ) * step ≤ x := hxJ.1
            have hx2 : x ≤ a + ((k : ℝ) + 1) * step := hxJ.2
            have hz1 : a + (k : ℝ) * step ≤ z := hzJ.1
            have hz2 : z ≤ a + ((k : ℝ) + 1) * step := hzJ.2
            have habs : |x - z| ≤ step := abs_le.mpr ⟨by linarith, by linarith⟩
            exact lt_of_le_of_lt habs hstep_lt
          have hd_lt : dist (deriv γ x) (deriv γ z) < ε :=
            hδ_uc x (hJ_sub k hxJ) z (hJ_sub k hzJ) hdist
          have hz0 : deriv γ z = 0 := hzZ
          rw [hz0, dist_zero_right] at hd_lt
          exact NNReal.coe_le_coe.mp hd_lt.le
        calc
          μH[1] (γ '' (Z ∩ J k)) ≤ μH[1] (γ '' J k) :=
            measure_mono (Set.image_mono Set.inter_subset_right)
          _ ≤ (ε_nn : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (J k) :=
            hlip.hausdorffMeasure_image_le zero_le_one
          _ = ENNReal.ofReal (ε * step) := by
            rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc]
            have hlen : a + ((k : ℝ) + 1) * step - (a + (k : ℝ) * step) = step := by ring
            rw [hlen, ← ENNReal.ofReal_coe_nnreal]
            change ENNReal.ofReal ε * ENNReal.ofReal step = ENNReal.ofReal (ε * step)
            rw [← ENNReal.ofReal_mul hε.le]
    calc
      μH[1] (γ '' (Z ∩ Set.Icc a b))
        ≤ μH[1] (⋃ k : Fin m, γ '' (Z ∩ J k)) := measure_mono himg_cov
      _ ≤ ∑ k : Fin m, μH[1] (γ '' (Z ∩ J k)) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _k : Fin m, ENNReal.ofReal (ε * step) := Finset.sum_le_sum fun k _ => hk_le k
      _ = ENNReal.ofReal ((b - a) * ε) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul]
        congr 1
        have hmul : (m : ℝ) * step = b - a := mul_div_cancel₀ (b - a) hm_pos.ne'
        rw [nsmul_eq_mul]
        calc (m : ℝ) * (ε * step) = ((m : ℝ) * step) * ε := by ring
          _ = (b - a) * ε := by rw [hmul]
  set μ0 : ℝ≥0∞ := μH[1] (γ '' (Z ∩ Set.Icc a b))
  have hfin : μ0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound 1 zero_lt_one)
  by_contra hne
  have hpos : 0 < μ0.toReal := ENNReal.toReal_pos hne hfin
  have hle := hbound (μ0.toReal / (2 * (b - a))) (div_pos hpos (by linarith))
  have heq : (b - a) * (μ0.toReal / (2 * (b - a))) = μ0.toReal / 2 := by
    field_simp [hab.ne']
  rw [heq] at hle
  have hlt := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr hle
  rw [ENNReal.toReal_ofReal (by linarith)] at hlt
  linarith

/-- If a set `A ⊆ ℝ` meets an open set `U ⊆ ℝ` in positive Lebesgue measure, then it meets some
open interval `Ioo a b ⊆ U` in positive Lebesgue measure. -/
lemma exists_Ioo_subset_volume_ne_zero {A U : Set ℝ} (hU : IsOpen U)
    (hvol : volume (A ∩ U) ≠ 0) :
    ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ U ∧ volume (A ∩ Set.Ioo a b) ≠ 0 := by
  let P := {pq : ℚ × ℚ // (pq.1 : ℝ) < pq.2 ∧ Set.Ioo (pq.1 : ℝ) pq.2 ⊆ U}
  have hcov : A ∩ U ⊆ ⋃ r : P, A ∩ Set.Ioo (r.1.1 : ℝ) r.1.2 := by
    rintro x ⟨hxA, hxU⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (sub_lt_self x hε)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
    have hpq : (p : ℝ) < q := lt_trans hp2 hq1
    have hsub : Set.Ioo (p : ℝ) q ⊆ U := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact Set.mem_iUnion.mpr ⟨⟨(p, q), hpq, hsub⟩, hxA, hp2, hq1⟩
  by_contra! hall
  refine hvol (measure_mono_null hcov (measure_iUnion_null fun r => ?_))
  exact hall r.1.1 r.1.2 r.2.1 r.2.2

theorem main : H1 → H2 → type_of% @OMA.S_wp_falconer_s_conjecture.main := by
  intro h1 h2 d hd S hS hdim
  by_cases hpure : ∀ γ : ℝ → EuclideanSpace ℝ (Fin d), ContDiff ℝ 1 γ →
      μH[1] (S ∩ Set.range γ) = 0
  · exact h2 d hd S hS hpure hdim
  · push Not at hpure
    obtain ⟨γ, hγ, hmeas⟩ := hpure
    set A : Set ℝ := {t : ℝ | γ t ∈ S}
    set Z : Set ℝ := {t : ℝ | deriv γ t = 0}
    have hrange : S ∩ Set.range γ = γ '' A := by
      ext y
      constructor
      · rintro ⟨hyS, t, rfl⟩
        exact ⟨t, hyS, rfl⟩
      · rintro ⟨t, htS, rfl⟩
        exact ⟨htS, t, rfl⟩
    have hAZ_pos : μH[1] (γ '' (A \ Z)) ≠ 0 := by
      intro hzero
      have hsub : S ∩ Set.range γ ⊆ γ '' (A \ Z) ∪ γ '' Z := by
        rw [hrange]
        rintro y ⟨t, htA, rfl⟩
        by_cases htZ : t ∈ Z
        · exact Or.inr ⟨t, htZ, rfl⟩
        · exact Or.inl ⟨t, ⟨htA, htZ⟩, rfl⟩
      have hle : μH[1] (S ∩ Set.range γ) ≤ μH[1] (γ '' (A \ Z)) + μH[1] (γ '' Z) :=
        le_trans (measure_mono hsub) (measure_union_le _ _)
      rw [hzero, hausdorffMeasure_one_image_deriv_eq_zero hγ, zero_add, nonpos_iff_eq_zero] at hle
      exact hmeas hle
    have hvol_AZ : volume (A \ Z) ≠ 0 := by
      intro hv0
      exact hAZ_pos (hausdorffMeasure_one_image_eq_zero_of_volume_eq_zero hγ hv0)
    set U : Set ℝ := {t : ℝ | deriv γ t ≠ 0}
    have hU_open : IsOpen U := isOpen_compl_iff.mpr (isClosed_eq hγ.continuous_deriv_one continuous_const)
    have hAU_eq : A ∩ U = A \ Z := rfl
    obtain ⟨a, b, hab, hIoo_U, hvol_Ioo⟩ :=
      exists_Ioo_subset_volume_ne_zero hU_open (hAU_eq ▸ hvol_AZ)
    have hba : 0 < b - a := sub_pos.mpr hab
    let m : ℝ := (a + b) / 2
    let sc : ℝ := (b - a) / π
    have hsc_pos : 0 < sc := div_pos hba Real.pi_pos
    let φ : ℝ → ℝ := fun s => m + sc * Real.arctan s
    have hφ_cd : ContDiff ℝ 1 φ :=
      contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)
    have hφ_mem : ∀ s : ℝ, φ s ∈ Set.Ioo a b := by
      intro s
      have h1 := Real.neg_pi_div_two_lt_arctan s
      have h2 := Real.arctan_lt_pi_div_two s
      have hmul1 : sc * (-(π / 2)) < sc * Real.arctan s := mul_lt_mul_of_pos_left h1 hsc_pos
      have hmul2 : sc * Real.arctan s < sc * (π / 2) := mul_lt_mul_of_pos_left h2 hsc_pos
      have heq1 : m + sc * (-(π / 2)) = a := by
        dsimp [m, sc]
        field_simp [Real.pi_ne_zero]
        ring
      have heq2 : m + sc * (π / 2) = b := by
        dsimp [m, sc]
        field_simp [Real.pi_ne_zero]
        ring
      exact ⟨by linarith, by linarith⟩
    have hφ_deriv_pos : ∀ s : ℝ, 0 < deriv φ s := by
      intro s
      have hdφ : HasDerivAt φ (0 + sc * (1 / (1 + s ^ 2))) s :=
        (hasDerivAt_const s m).add ((Real.hasDerivAt_arctan s).const_mul sc)
      rw [hdφ.deriv, zero_add]
      positivity
    let γ₁ : ℝ → EuclideanSpace ℝ (Fin d) := γ ∘ φ
    have hγ₁_cd : ContDiff ℝ 1 γ₁ := hγ.comp hφ_cd
    have hγ₁_reg : ∀ s : ℝ, deriv γ₁ s ≠ 0 := by
      intro s
      have hdiff_γ : DifferentiableAt ℝ γ (φ s) := hγ.differentiable_one (φ s)
      have hdiff_φ : DifferentiableAt ℝ φ s := hφ_cd.differentiable_one s
      rw [deriv.scomp s hdiff_γ hdiff_φ]
      exact smul_ne_zero (hφ_deriv_pos s).ne' (hIoo_U (hφ_mem s))
    have hvol_γ₁ : volume {s : ℝ | γ₁ s ∈ S} ≠ 0 := by
      intro hv0
      have himg0 := hausdorffMeasure_one_image_eq_zero_of_volume_eq_zero hφ_cd hv0
      rw [hausdorffMeasure_real] at himg0
      have hsub : A ∩ Set.Ioo a b ⊆ φ '' {s : ℝ | γ₁ s ∈ S} := by
        rintro t ⟨htA, hta, htb⟩
        let u : ℝ := π * (t - m) / (b - a)
        have hu1 : -(π / 2) < u := by
          dsimp [u, m]
          rw [lt_div_iff₀ hba]
          nlinarith [Real.pi_pos]
        have hu2 : u < π / 2 := by
          dsimp [u, m]
          rw [div_lt_iff₀ hba]
          nlinarith [Real.pi_pos]
        have hφ_tan : φ (Real.tan u) = t := by
          change m + sc * Real.arctan (Real.tan u) = t
          rw [Real.arctan_tan hu1 hu2]
          dsimp [sc, u, m]
          field_simp [Real.pi_ne_zero, hba.ne']
          ring
        refine ⟨Real.tan u, ?_, hφ_tan⟩
        change γ (φ (Real.tan u)) ∈ S
        rw [hφ_tan]
        exact htA
      exact hvol_Ioo (measure_mono_null hsub himg0)
    exact h1 d hd S hS γ₁ hγ₁_cd hγ₁_reg hvol_γ₁

end OMA.R_wp_falconer_s_conjecture_R3
