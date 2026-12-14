import OMAStatements.S_mo_363084

/-
Crux: For every measure P on the product measurable space ℝ≥0 → ℝ, if the
coordinate process X t ω = ω t is pre-Brownian under P, there exists
B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ such that
(∀ t : ℝ≥0, ∀ᵐ ω ∂P, X t ω = B t ω) and
(∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ B t ω)).
The dyadic construction uses the eventual bound (7/8)^n for all neighboring
grid increments on each bounded time interval.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Set Filter
open scoped ENNReal NNReal Topology
open OMA.S_mo_363084

private theorem compactCylinderInter {ι : Type*}
    {I : ℕ → Finset ι} {K : ∀ n, Set (I n → ℝ)}
    (hK : ∀ n, IsCompact (K n))
    (hF : ∀ N : ℕ, (⋂ n ≤ N, cylinder (α := fun _ ↦ ℝ) (I n) (K n)).Nonempty) :
    (⋂ n, cylinder (α := fun _ ↦ ℝ) (I n) (K n)).Nonempty := by
  let lift (n : ℕ) (u : I n → ℝ) : I n → OnePoint ℝ := fun i ↦ u i
  let C (n : ℕ) : Set (ι → OnePoint ℝ) :=
    cylinder (α := fun _ ↦ OnePoint ℝ) (I n) (lift n '' K n)
  have hC (n : ℕ) : IsClosed (C n) := by
    apply IsClosed.preimage
    · exact continuous_pi fun i ↦ continuous_apply (i : ι)
    · exact ((hK n).image (continuous_pi fun i ↦
        OnePoint.continuous_coe.comp (continuous_apply i))).isClosed
  have hFin (F : Finset ℕ) : (⋂ n ∈ F, C n).Nonempty := by
    obtain ⟨x, hx⟩ := hF (F.sup id)
    refine ⟨fun i ↦ (x i : OnePoint ℝ), mem_iInter.2 fun n ↦ mem_iInter.2 fun hn ↦ ?_⟩
    have hx' := mem_iInter.1 (mem_iInter.1 hx n) (Finset.le_sup (f := id) hn)
    exact ⟨(I n).restrict x, hx', rfl⟩
  obtain ⟨z, hz⟩ := CompactSpace.iInter_nonempty hC hFin
  refine ⟨fun i ↦ (z i).elim 0 id, mem_iInter.2 fun n ↦ ?_⟩
  obtain ⟨u, hu, huz⟩ := mem_iInter.1 hz n
  rw [mem_cylinder]
  convert hu using 1
  funext i
  have hi : (u i : OnePoint ℝ) = z i := congrFun huz i
  change (z i).elim 0 id = u i
  rw [← hi]
  rfl

private theorem realProjectiveLimit {ι : Type*}
    (P : ∀ I : Finset ι, Measure (I → ℝ))
    [∀ I, IsFiniteMeasure (P I)] [∀ I, (P I).InnerRegularCompactLTTop]
    (hP : IsProjectiveMeasureFamily (α := fun _ ↦ ℝ) P) :
    ∃ μ : Measure (ι → ℝ), IsProjectiveLimit (α := fun _ ↦ ℝ) μ P := by
  classical
  let m := projectiveFamilyContent hP
  let C := measurableCylinders (fun _ : ι ↦ ℝ)
  have hRing : IsSetRing C := isSetRing_measurableCylinders
  have hm : m.IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum hRing (fun f hf hu hd ↦ ?_)
    refine addContent_iUnion_eq_sum_of_tendsto_zero hRing m
      (fun _ _ ↦ projectiveFamilyContent_ne_top hP) ?_ hf hu hd
    intro s hs ha he
    have hAnti : Antitone (fun n ↦ m (s n)) := fun i j hij ↦
      projectiveFamilyContent_mono hP (hs j) (hs i) (ha hij)
    suffices hZero : (⨅ n, m (s n)) = 0 by
      rw [← hZero]
      exact tendsto_atTop_iInf hAnti
    by_contra hn
    obtain ⟨ε, hε, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hn ℕ
    choose I S hS hEq using fun n ↦ (mem_measurableCylinders (s n)).1 (hs n)
    choose K hKS hK hErr using fun n ↦ (hS n).exists_isCompact_sdiff_lt
      (measure_ne_top (P (I n)) (S n)) (hε n).ne'
    let D (n : ℕ) := cylinder (α := fun _ ↦ ℝ) (I n) (K n)
    have hD (n : ℕ) : D n ∈ C :=
      cylinder_mem_measurableCylinders _ _ (hK n).isClosed.measurableSet
    have hDiff (n : ℕ) : m (s n \ D n) < ε n := by
      show projectiveFamilyContent hP (s n \ D n) < ε n
      rw [hEq n, show D n = cylinder (α := fun _ ↦ ℝ) (I n) (K n) from rfl,
        sdiff_cylinder_same, projectiveFamilyContent_cylinder hP
        ((hS n).diff (hK n).isClosed.measurableSet)]
      exact hErr n
    have hFinite (N : ℕ) : (⋂ n ≤ N, D n).Nonempty := by
      by_contra hEmpty
      have hSub : s N ⊆ ⋃ n ≤ N, s n \ D n := by
        intro x hx
        have : x ∉ ⋂ n ≤ N, D n := fun h ↦ hEmpty ⟨x, h⟩
        simp only [mem_iInter, not_forall] at this
        obtain ⟨n, hn, hxD⟩ := this
        exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨hn, ha hn hx, hxD⟩⟩
      have hUnion : (⋃ n ≤ N, s n \ D n) ∈ C := by
        rw [show (⋃ n ≤ N, s n \ D n) = ⋃ n ∈ Finset.range (N + 1), s n \ D n by
          simp only [Finset.mem_range_succ_iff]]
        exact hRing.biUnion_mem _ fun n _ ↦ hRing.sdiff_mem (hs n) (hD n)
      exact (not_lt_of_ge (iInf_le (fun n ↦ m (s n)) N)) <| calc
        m (s N) ≤ m (⋃ n ≤ N, s n \ D n) :=
          projectiveFamilyContent_mono hP (hs N) hUnion hSub
        _ ≤ ∑ n ∈ Finset.range (N + 1), m (s n \ D n) :=
          projectiveFamilyContent_iUnion_le hP (fun n ↦ hRing.sdiff_mem (hs n) (hD n)) N
        _ ≤ ∑ n ∈ Finset.range (N + 1), ε n :=
          Finset.sum_le_sum fun n _ ↦ (hDiff n).le
        _ ≤ ∑' n, ε n := ENNReal.sum_le_tsum _
        _ < ⨅ n, m (s n) := hsum
    obtain ⟨x, hx⟩ := compactCylinderInter hK hFinite
    have hx' : x ∈ ⋂ n, s n := mem_iInter.2 fun n ↦ by
      rw [hEq n, mem_cylinder]
      exact hKS n (mem_iInter.1 hx n)
    simp [he] at hx'
  let μ := m.measure isSetSemiring_measurableCylinders generateFrom_measurableCylinders.ge hm
  refine ⟨μ, fun I ↦ ?_⟩
  ext S hS
  have hI : Measurable (I.restrict : (ι → ℝ) → (I → ℝ)) :=
    measurable_pi_lambda _ fun i ↦ measurable_pi_apply i.1
  rw [Measure.map_apply hI hS]
  change μ (cylinder (α := fun _ ↦ ℝ) I S) = P I S
  dsimp only [μ]
  rw [m.measure_eq isSetSemiring_measurableCylinders
    generateFrom_measurableCylinders.symm hm (cylinder_mem_measurableCylinders I S hS)]
  exact projectiveFamilyContent_cylinder hP hS

private theorem coordinatePreBrownian :
    ∃ P : Measure (ℝ≥0 → ℝ), IsPreBrownianReal (fun t ω ↦ ω t) P := by
  obtain ⟨P, hP⟩ := realProjectiveLimit projectiveFamily isProjectiveMeasureFamily_projectiveFamily
  exact ⟨P, ⟨fun I ↦ ⟨(measurable_pi_lambda _ fun i ↦
    measurable_pi_apply i.1).aemeasurable, hP I⟩⟩⟩

private noncomputable def dyad (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2 ^ n

private noncomputable def gridIndex (n : ℕ) (t : ℝ≥0) : ℕ :=
  ⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊

private theorem coe_dyad (n k : ℕ) : (dyad n k : ℝ) = (k : ℝ) / 2 ^ n := by
  simp [dyad]

private theorem dyad_dist (n k : ℕ) : dist (dyad n k) (dyad n (k + 1)) = (1 / 2 : ℝ) ^ n := by
  change |(dyad n k : ℝ) - (dyad n (k + 1) : ℝ)| = _
  rw [coe_dyad, coe_dyad, Nat.cast_add, Nat.cast_one, ← sub_div]
  have h : (k : ℝ) - (k + 1) = -1 := by ring
  rw [h, abs_div, abs_neg, abs_one, abs_of_pos (by positivity), div_pow, one_pow]

private theorem gridIndex_bounds (n : ℕ) (t : ℝ≥0) :
    (gridIndex n t : ℝ) ≤ (2 : ℝ) ^ n * t ∧
      (2 : ℝ) ^ n * t < (gridIndex n t : ℝ) + 1 :=
  ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

private theorem grid_dist (n : ℕ) (t : ℝ≥0) :
    dist t (dyad n (gridIndex n t)) ≤ (1 / 2 : ℝ) ^ n := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨h₁, h₂⟩ := gridIndex_bounds n t
  change |(t : ℝ) - (dyad n (gridIndex n t) : ℝ)| ≤ _
  rw [coe_dyad, abs_of_nonneg (sub_nonneg.2 ((div_le_iff₀ hp).2 (by linarith))),
    div_pow, one_pow, sub_div' hp.ne']
  exact (div_le_div_iff_of_pos_right hp).2 (by linarith)

private theorem gridIndex_refine (n : ℕ) (t : ℝ≥0) :
    gridIndex (n + 1) t = 2 * gridIndex n t ∨
      gridIndex (n + 1) t = 2 * gridIndex n t + 1 := by
  obtain ⟨h₁, h₂⟩ := gridIndex_bounds n t
  obtain ⟨h₃, h₄⟩ := gridIndex_bounds (n + 1) t
  rw [pow_succ] at h₃ h₄
  have hlo : (2 * gridIndex n t : ℕ) ≤ gridIndex (n + 1) t := by
    apply Nat.lt_succ_iff.mp
    exact_mod_cast (show 2 * (gridIndex n t : ℝ) < (gridIndex (n + 1) t : ℝ) + 1 by
      linarith)
  have hhi : gridIndex (n + 1) t < 2 * gridIndex n t + 2 := by
    exact_mod_cast (show (gridIndex (n + 1) t : ℝ) < 2 * (gridIndex n t : ℝ) + 2 by
      linarith)
  omega

private theorem dyad_refine (n k : ℕ) : dyad (n + 1) (2 * k) = dyad n k := by
  apply NNReal.coe_injective
  rw [coe_dyad, coe_dyad, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  ring

private theorem gridIndex_lt (n m : ℕ) {t : ℝ≥0} (ht : t < m) :
    gridIndex n t < m * 2 ^ n := by
  apply (Nat.floor_lt (by positivity)).2
  push_cast
  exact (mul_comm (m : ℝ) _ ▸ mul_lt_mul_of_pos_left (show (t : ℝ) < m by exact_mod_cast ht)
    (by positivity))

private theorem gridIndex_close (n : ℕ) {s t : ℝ≥0} (hst : s ≤ t)
    (hd : dist s t < (1 / 2 : ℝ) ^ n) :
    gridIndex n t = gridIndex n s ∨ gridIndex n t = gridIndex n s + 1 := by
  have hc : (s : ℝ) ≤ (t : ℝ) := hst
  change |(s : ℝ) - (t : ℝ)| < _ at hd
  rw [abs_of_nonpos (sub_nonpos.2 hc), div_pow, one_pow] at hd
  have hd' := (lt_div_iff₀ (show (0 : ℝ) < 2 ^ n by positivity)).1 hd
  have hlo : gridIndex n s ≤ gridIndex n t :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hc (by positivity))
  have hhi : gridIndex n t < gridIndex n s + 2 := by
    apply (Nat.floor_lt (by positivity)).2
    push_cast
    linarith [(gridIndex_bounds n s).2]
  omega

private noncomputable def momentFour : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (|z| ^ 4) ∂gaussianReal 0 1

private theorem momentFour_lt_top : momentFour < ⊤ := by
  have hi : Integrable (fun z : ℝ ↦ |z| ^ 4) (gaussianReal 0 1) := by
    simpa only [Real.norm_eq_abs, id_eq] using
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by norm_num)).integrable_norm_pow' (p := 4)
  rw [momentFour, ← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ ↦ by positivity)]
  exact ENNReal.ofReal_lt_top

private theorem gaussianMomentFour (v : ℝ≥0) :
    (∫⁻ z, ENNReal.ofReal (|z| ^ 4) ∂gaussianReal 0 v) =
      ENNReal.ofReal ((v : ℝ) ^ 2) * momentFour := by
  let c := Real.sqrt (v : ℝ)
  have hc : c ^ 2 = (v : ℝ) := Real.sq_sqrt v.coe_nonneg
  have hv : NNReal.mk (c ^ 2) (sq_nonneg c) = v := NNReal.coe_injective hc
  have hLaw : HasLaw (fun z : ℝ ↦ c * z) (gaussianReal 0 v) (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [mul_zero, mul_one, hv] using gaussianReal_map_const_mul (μ := 0) (v := 1) c
  have hMeas : Measurable (fun z : ℝ ↦ ENNReal.ofReal (|z| ^ 4)) := by fun_prop
  rw [← hLaw.lintegral_comp hMeas.aemeasurable]
  have hc₀ : 0 ≤ c := Real.sqrt_nonneg _
  simp only [abs_mul, abs_of_nonneg hc₀, mul_pow,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ c ^ 4), lintegral_const_mul'' _ hMeas.aemeasurable,
    momentFour]
  rw [← hc, ← pow_mul]

private theorem brownianIncrementTail {P : Measure (ℝ≥0 → ℝ)}
    (hP : IsPreBrownianReal (fun t ω ↦ ω t) P) {s t : ℝ≥0} {n : ℕ}
    (hd : dist s t ≤ (1 / 2 : ℝ) ^ n) :
    P {ω | (7 / 8 : ℝ) ^ n < dist (ω s) (ω t)} ≤
      momentFour * ENNReal.ofReal ((1024 / 2401 : ℝ) ^ n) := by
  let a := (7 / 8 : ℝ) ^ n
  have ha : 0 < a := by dsimp [a]; positivity
  let F (ω : ℝ≥0 → ℝ) := ENNReal.ofReal (|ω s - ω t| ^ 4)
  have hMeas : Measurable (fun z : ℝ ↦ ENNReal.ofReal (|z| ^ 4)) := by fun_prop
  have hF : Measurable F := hMeas.comp ((measurable_pi_apply s).sub (measurable_pi_apply t))
  have hInt : (∫⁻ ω, F ω ∂P) = ENNReal.ofReal ((dist s t) ^ 2) * momentFour := by
    calc
      _ = ∫⁻ z, ENNReal.ofReal (|z| ^ 4) ∂gaussianReal 0 (nndist s.1 t.1) :=
        (hP.hasLaw_sub s t).lintegral_comp hMeas.aemeasurable
      _ = _ := gaussianMomentFour _
  calc
    _ ≤ P {ω | ENNReal.ofReal (a ^ 4) ≤ F ω} := by
      apply measure_mono
      intro ω hω
      change a < |ω s - ω t| at hω
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha.le hω.le _)
    _ ≤ (∫⁻ ω, F ω ∂P) / ENNReal.ofReal (a ^ 4) :=
      meas_ge_le_lintegral_div hF.aemeasurable (by positivity) ENNReal.ofReal_ne_top
    _ ≤ (ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ 2) * momentFour) /
        ENNReal.ofReal (a ^ 4) := by
      rw [hInt]
      exact ENNReal.div_le_div_right
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg hd _)) le_rfl) _
    _ = _ := by
      rw [mul_comm _ momentFour, mul_div_assoc,
        ← ENNReal.ofReal_div_of_pos (by positivity : 0 < a ^ 4)]
      dsimp [a]
      rw [pow_right_comm (1 / 2 : ℝ), pow_right_comm (7 / 8 : ℝ), ← div_pow]
      norm_num

private theorem ae_geometricBound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → Set Ω} {C q : ℝ≥0∞}
    (hC : C < ⊤) (hq : q < 1) (hE : ∀ n, P (E n) ≤ C * q ^ n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n := by
  apply ae_eventually_notMem
  apply ne_of_lt
  refine (ENNReal.tsum_le_tsum hE).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top hC (tsum_geometric_lt_top.2 hq)

private theorem ae_gridBounds {P : Measure (ℝ≥0 → ℝ)}
    (hP : IsPreBrownianReal (fun t ω ↦ ω t) P) :
    ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ n in atTop, ∀ k < m * 2 ^ n,
      dist (ω (dyad n k)) (ω (dyad n (k + 1))) ≤ (7 / 8 : ℝ) ^ n := by
  apply ae_all_iff.2
  intro m
  let D (n k : ℕ) := {ω : ℝ≥0 → ℝ | (7 / 8 : ℝ) ^ n <
    dist (ω (dyad n k)) (ω (dyad n (k + 1)))}
  let E (n : ℕ) := ⋃ k ∈ Finset.range (m * 2 ^ n), D n k
  have hE (n : ℕ) : P (E n) ≤
      ((m : ℝ≥0∞) * momentFour) * ENNReal.ofReal (2048 / 2401 : ℝ) ^ n := by
    calc
      _ ≤ ∑ k ∈ Finset.range (m * 2 ^ n), P (D n k) :=
        measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range (m * 2 ^ n),
          momentFour * ENNReal.ofReal ((1024 / 2401 : ℝ) ^ n) :=
        Finset.sum_le_sum fun k _ ↦ brownianIncrementTail hP (dyad_dist n k).le
      _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_ofNat, ENNReal.ofReal_pow (by norm_num : 0 ≤ (1024 / 2401 : ℝ))]
        have hq : (2 : ℝ≥0∞) * ENNReal.ofReal (1024 / 2401 : ℝ) =
            ENNReal.ofReal (2048 / 2401 : ℝ) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
        rw [← hq, mul_pow]
        ac_rfl
  filter_upwards [ae_geometricBound (ENNReal.mul_lt_top (by simp) momentFour_lt_top)
    (ENNReal.ofReal_lt_one.2 (by norm_num)) hE] with ω hω
  filter_upwards [hω] with n hn
  intro k hk
  exact le_of_not_gt fun h ↦ hn (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨Finset.mem_range.2 hk, h⟩⟩)

private noncomputable def dyadEval (ω : ℝ≥0 → ℝ) (n : ℕ) (t : ℝ≥0) : ℝ :=
  ω (dyad n (gridIndex n t))

private theorem ae_dyadTendsto {P : Measure (ℝ≥0 → ℝ)}
    (hP : IsPreBrownianReal (fun t ω ↦ ω t) P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ dyadEval ω n t) atTop (𝓝 (ω t)) := by
  let E (n : ℕ) := {ω : ℝ≥0 → ℝ | (7 / 8 : ℝ) ^ n < dist (dyadEval ω n t) (ω t)}
  have hE (n : ℕ) : P (E n) ≤
      momentFour * ENNReal.ofReal (1024 / 2401 : ℝ) ^ n := by
    rw [← ENNReal.ofReal_pow (by norm_num : 0 ≤ (1024 / 2401 : ℝ))]
    apply brownianIncrementTail hP
    simpa only [dist_comm] using grid_dist n t
  have hPow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 7 / 8) (by norm_num : (7 / 8 : ℝ) < 1)
  filter_upwards [ae_geometricBound momentFour_lt_top
    (ENNReal.ofReal_lt_one.2 (by norm_num)) hE] with ω hω
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hPow ε hε
  refine ⟨max N M, fun n hn ↦ ?_⟩
  have h₁ : dist (dyadEval ω n t) (ω t) ≤ (7 / 8 : ℝ) ^ n :=
    le_of_not_gt (hN n (le_trans (le_max_left _ _) hn))
  have h₂ := hM n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h₂
  exact h₁.trans_lt h₂

private theorem dyadEval_step (ω : ℝ≥0 → ℝ) {m n : ℕ} {t : ℝ≥0} (ht : t < m)
    (h : ∀ k < m * 2 ^ (n + 1),
      dist (ω (dyad (n + 1) k)) (ω (dyad (n + 1) (k + 1))) ≤ (7 / 8 : ℝ) ^ (n + 1)) :
    dist (dyadEval ω n t) (dyadEval ω (n + 1) t) ≤ (7 / 8 : ℝ) ^ n := by
  unfold dyadEval
  rcases gridIndex_refine n t with hEq | hEq
  · rw [hEq, dyad_refine, dist_self]
    positivity
  · have hi := gridIndex_lt (n + 1) m ht
    rw [hEq] at hi
    have hb := h (2 * gridIndex n t) (by omega)
    rw [dyad_refine] at hb
    rw [hEq]
    refine hb.trans ?_
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)

private theorem dyadEval_close (ω : ℝ≥0 → ℝ) {m n : ℕ} {s t : ℝ≥0}
    (hs : s < m) (ht : t < m) (hd : dist s t < (1 / 2 : ℝ) ^ n)
    (h : ∀ k < m * 2 ^ n,
      dist (ω (dyad n k)) (ω (dyad n (k + 1))) ≤ (7 / 8 : ℝ) ^ n) :
    dist (dyadEval ω n s) (dyadEval ω n t) ≤ (7 / 8 : ℝ) ^ n := by
  have hOrdered (a b : ℝ≥0) (ha : a < m) (hab : a ≤ b)
      (hab' : dist a b < (1 / 2 : ℝ) ^ n) :
      dist (dyadEval ω n a) (dyadEval ω n b) ≤ (7 / 8 : ℝ) ^ n := by
    unfold dyadEval
    rcases gridIndex_close n hab hab' with he | he
    · rw [he, dist_self]
      positivity
    · rw [he]
      exact h _ (gridIndex_lt n m ha)
  rcases le_total s t with hst | hts
  · exact hOrdered s t hs hst hd
  · rw [dist_comm] at hd ⊢
    exact hOrdered t s ht hts hd

private theorem dyadEval_limit_dist (F : ℕ → ℝ) (N : ℕ)
    (hF : ∀ n ≥ N, dist (F n) (F (n + 1)) ≤ (7 / 8 : ℝ) ^ n) :
    ∀ n ≥ N, dist (F n) (limUnder atTop F) ≤ 8 * (7 / 8 : ℝ) ^ n := by
  intro n hn
  have hShift (k : ℕ) : dist (F (k + n)) (F (k.succ + n)) ≤ (7 / 8 : ℝ) ^ (k + n) := by
    rw [Nat.succ_add]
    exact hF (k + n) (by omega)
  have hSum : Summable (fun k : ℕ ↦ (7 / 8 : ℝ) ^ (k + n)) :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (7 / 8 : ℝ))
      (by norm_num : (7 / 8 : ℝ) < 1)).comp_injective (add_left_injective n)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable _ hShift hSum)
  have hLim := ((tendsto_add_atTop_iff_nat n).1 ha).limUnder_eq
  have hDist := dist_le_tsum_of_dist_le_of_tendsto₀ _ hShift hSum ha
  rw [Nat.zero_add] at hDist
  rw [hLim]
  refine hDist.trans_eq ?_
  simp_rw [pow_add]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private theorem continuous_dyadLimit (ω : ℝ≥0 → ℝ)
    (hω : ∀ m : ℕ, ∀ᶠ n in atTop, ∀ k < m * 2 ^ n,
      dist (ω (dyad n k)) (ω (dyad n (k + 1))) ≤ (7 / 8 : ℝ) ^ n) :
    Continuous (fun t : ℝ≥0 ↦ limUnder atTop (fun n ↦ dyadEval ω n t)) := by
  let F (t : ℝ≥0) := limUnder atTop (fun n ↦ dyadEval ω n t)
  change Continuous F
  apply continuous_iff_continuousAt.2
  intro t
  apply Metric.continuousAt_iff.2
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (t : ℝ)
  have ht : t < (m : ℝ≥0) := by exact_mod_cast hm
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω m)
  have hApprox (s : ℝ≥0) (hs : s < m) (n : ℕ) (hn : N ≤ n) :
      dist (dyadEval ω n s) (F s) ≤ 8 * (7 / 8 : ℝ) ^ n :=
    dyadEval_limit_dist _ N (fun k hk ↦ dyadEval_step ω hs (hN (k + 1) (by omega))) n hn
  have hPow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 7 / 8) (by norm_num : (7 / 8 : ℝ) < 1)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hPow (ε / 17) (by positivity)
  let n := max N M
  have hn : N ≤ n := le_max_left _ _
  have hSmall := hM n (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hSmall
  refine ⟨min ((m : ℝ) - (t : ℝ)) ((1 / 2 : ℝ) ^ n),
    lt_min (sub_pos.2 hm) (by positivity), ?_⟩
  intro s hs
  have hs' : s < (m : ℝ≥0) := by
    have hlt := hs.trans_le (min_le_left _ _)
    change |(s : ℝ) - (t : ℝ)| < _ at hlt
    exact_mod_cast (show (s : ℝ) < (m : ℝ) by linarith [(abs_lt.1 hlt).2])
  have hClose := dyadEval_close ω hs' ht (hs.trans_le (min_le_right _ _)) (hN n hn)
  have hA := hApprox s hs' n hn
  have hB := hApprox t ht n hn
  calc
    dist (F s) (F t) ≤ dist (F s) (dyadEval ω n s) +
        (dist (dyadEval ω n s) (dyadEval ω n t) + dist (dyadEval ω n t) (F t)) :=
      (dist_triangle _ (dyadEval ω n s) _).trans
        (add_le_add le_rfl (dist_triangle _ (dyadEval ω n t) _))
    _ < ε := by
      rw [dist_comm (F s)]
      linarith

private theorem continuousBrownian {P : Measure (ℝ≥0 → ℝ)}
    (hP : IsPreBrownianReal (fun t ω ↦ ω t) P) :
    ∃ B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ,
      (∀ t, (fun ω ↦ ω t) =ᵐ[P] B t) ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) := by
  refine ⟨fun t ω ↦ limUnder atTop (fun n ↦ dyadEval ω n t), ?_, ?_⟩
  · intro t
    filter_upwards [ae_dyadTendsto hP t] with ω hω using hω.limUnder_eq.symm
  · filter_upwards [ae_gridBounds hP] with ω hω using continuous_dyadLimit ω hω

universe u

private theorem liftedBrownian :
    ∃ (P : Measure (ULift.{u} (ℝ≥0 → ℝ))) (B : ℝ≥0 → ULift.{u} (ℝ≥0 → ℝ) → ℝ),
      IsBrownianReal B P := by
  obtain ⟨P, hP⟩ := coordinatePreBrownian
  obtain ⟨B, hMod, hCont⟩ := continuousBrownian hP
  have hPre := hP.congr hMod
  let e : ULift.{u} (ℝ≥0 → ℝ) ≃ᵐ (ℝ≥0 → ℝ) := MeasurableEquiv.ulift
  let Q := P.map e.symm
  have hLaw : HasLaw e P Q := ⟨e.measurable.aemeasurable, MeasurableEquiv.map_map_symm e⟩
  refine ⟨Q, fun t ω ↦ B t (e ω), ⟨⟨fun I ↦ (hPre.hasLaw I).comp hLaw⟩, ?_⟩⟩
  have hT := Measure.tendsto_ae_map (μ := Q) e.measurable.aemeasurable
  rw [hLaw.map_eq] at hT
  exact hT.eventually hCont

private theorem translatedTube {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) (T : ℝ≥0) (v : ℝ → ℝ) (x ε : ℝ) :
    tubeMass P (integratedDrift B f x) T (centerPath x v) ε =
      tubeMass P (integratedDrift B f 0) T (centerPath 0 v) ε := by
  unfold tubeMass
  congr 2
  ext ω
  simp only [mem_ofPred_eq]
  have h (t : ℝ≥0) : integratedDrift B f x t ω - centerPath x v (t : ℝ) =
      integratedDrift B f 0 t ω - centerPath 0 v (t : ℝ) := by
    unfold integratedDrift centerPath
    ring
  simp only [h]

private theorem linearL {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (x c t : ℝ) (ht : 0 ≤ t) :
    proposedL P B id t (centerPath x (fun _ ↦ c) t) c =
      ENNReal.ofReal (((c - (x + t * c)) ^ 2 + t) / 2) := by
  let u := t.toNNReal
  let d := c - (x + t * c)
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hm := (hB.hasLaw_eval u).hasGaussianLaw.memLp_two
  have hsq := hm.integrable_sq
  have hmean := hB.integral_eval u
  have hvar : (∫ ω, (B u ω) ^ 2 ∂P) = t := by
    have h := hB.covariance_eval u u
    rw [covariance_self (hB.aemeasurable u), variance_eq_integral (hB.aemeasurable u),
      hmean, min_self] at h
    simpa [u, ht] using h
  have hres : Integrable (fun ω ↦ (d - B u ω) ^ 2) P :=
    (memLp_const d |>.sub hm).integrable_sq
  have hexp : (∫ ω, (d - B u ω) ^ 2 ∂P) = d ^ 2 + t := by
    simp_rw [show ∀ b : ℝ, (d - b) ^ 2 = (d ^ 2 - (2 * d) * b) + b ^ 2 by
      intro b; ring]
    have hlin : Integrable (fun ω ↦ (2 * d) * B u ω) P :=
      (hB.integrable_eval u).const_mul _
    have haff : Integrable (fun ω ↦ d ^ 2 - (2 * d) * B u ω) P :=
      (integrable_const _).sub hlin
    rw [integral_add haff hsq,
      integral_sub (integrable_const (d ^ 2)) hlin,
      integral_const_mul, hmean, integral_const, hvar]
    simp
  unfold proposedL centerPath
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, id_eq]
  have hrearrange (ω : Ω) : (c - (B u ω + (x + t * c))) ^ 2 = (d - B u ω) ^ 2 := by
    dsimp [d]
    ring
  change (2 : ℝ≥0∞)⁻¹ * (∫⁻ ω, ENNReal.ofReal ((c - (B u ω + (x + t * c))) ^ 2) ∂P) = _
  simp_rw [hrearrange]
  rw [← ofReal_integral_eq_lintegral_ofReal hres (Eventually.of_forall fun ω ↦ sq_nonneg _),
    hexp, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp [div_eq_mul_inv, mul_comm, d]

private theorem linearAction {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (x c : ℝ) :
    proposedAction P B id 1 x (fun _ ↦ c) =
      ENNReal.ofReal (((c - x) ^ 2 - (c - x) * c + c ^ 2 / 3 + 1 / 2) / 2) := by
  let g (t : ℝ) := ((c - (x + t * c)) ^ 2 + t) / 2
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hInt : IntegrableOn g (Icc (0 : ℝ) 1) := hg.continuousOn.integrableOn_compact isCompact_Icc
  have hNonneg : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] g := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
      with t ht
    exact div_nonneg (add_nonneg (sq_nonneg _) ht.1) (by norm_num)
  unfold proposedAction
  simp only [NNReal.coe_one]
  rw [lintegral_congr_ae (show (fun t ↦ proposedL P B id t (centerPath x (fun _ ↦ c) t) c)
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ ENNReal.ofReal (g t) by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
      with t ht using linearL hB x c t ht.1),
    ← ofReal_integral_eq_lintegral_ofReal hInt hNonneg, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  congr 1
  have hg' : g = fun t ↦ (((c - x) ^ 2 + (1 - 2 * (c - x) * c) * t) +
      (c ^ 2) * t ^ 2) / 2 := by
    funext t
    dsimp [g]
    ring
  rw [hg']
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_id, integral_pow]
  · norm_num [smul_eq_mul]
    ring
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363084.main) := by
  intro h
  obtain ⟨P, B, hB⟩ := liftedBrownian
  have hPre := hB.toIsPreBrownianReal
  have hInt : ∀ᵐ ω ∂P, IntervalIntegrable (fun s : ℝ ↦ id (B s.toNNReal ω)) volume 0 1 := by
    filter_upwards [hB.cont] with ω hω
    exact (hω.comp continuous_real_toNNReal).intervalIntegrable _ _
  have h₁ (x : ℝ) : proposedAction P B id 1 x (fun _ ↦ (1 : ℝ)) < ⊤ := by
    rw [linearAction hPre]
    exact ENNReal.ofReal_lt_top
  have h₂ (x : ℝ) : proposedAction P B id 1 x (fun _ ↦ (-1 : ℝ)) < ⊤ := by
    rw [linearAction hPre]
    exact ENNReal.ofReal_lt_top
  have hLim (x : ℝ) := h P B hB id measurable_id 1 zero_lt_one x hInt
    (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ)) (memLp_const 1) (memLp_const (-1)) (h₁ x) (h₂ x)
  have hLim₀ := hLim 0
  have hLim₁ := hLim 1
  simp only [translatedTube P B id 1 _ 1] at hLim₁
  have hEq := Real.exp_injective (tendsto_nhds_unique hLim₀ hLim₁)
  norm_num [linearAction hPre, ENNReal.toReal_ofReal] at hEq
