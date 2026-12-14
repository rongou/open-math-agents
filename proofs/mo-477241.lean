import OMAStatements.S_mo_477241

/- Crux. For every type Ω with a measurable space, every probability measure P on Ω,
every measurable X : Ω → ℝ with P-law volume restricted to [0,1], every
W : ℝ≥0 → Ω → ℝ with measurable coordinates and IsBrownianReal W P, and all
A σ δ : ℝ with 0 < A, 0 < σ and 0 < δ < 1, there exists G : Ω → ℝ measurable
for ⨆ t : ℝ≥0, natFilt (Ysol X W A σ δ) t such that G = X P-almost everywhere.
For each rational 0 ≤ a ≤ b ≤ 1, the average of the first n observed increments
on [k+a,k+b] converges almost surely to A times the integral of the pulse on [a,b].
The drift increment is identical in each block, and these rational integrals
separate phases in (0,1). -/

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped NNReal BigOperators
open OMA.S_mo_477241

private noncomputable def pulse (δ x s : ℝ) : ℝ :=
  (Icc (0 : ℝ) δ).indicator (fun _ => (1 : ℝ)) (Int.fract (s - x))

private noncomputable def mass (δ a b x : ℝ) : ℝ :=
  ∫ s in a..b, pulse δ x s

private theorem measurable_mass (δ a b : ℝ) : Measurable (mass δ a b) := by
  have hm : Measurable (fun z : ℝ × ℝ => pulse δ z.1 z.2) := by
    exact (measurable_const.indicator measurableSet_Icc).comp
      (measurable_fract.comp (measurable_snd.sub measurable_fst))
  unfold mass intervalIntegral
  exact hm.stronglyMeasurable.integral_prod_right'.measurable.sub
    hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem intervalIntegrable_pulse (δ x a b : ℝ) :
    IntervalIntegrable (pulse δ x) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_ ?_
  · exact ((measurable_const.indicator measurableSet_Icc).comp
      (measurable_fract.comp (measurable_id.sub measurable_const))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro s
    by_cases hs : Int.fract (s - x) ∈ Icc (0 : ℝ) δ <;> simp [pulse, hs]

private theorem mass_shift (δ a b x : ℝ) (k : ℕ) :
    mass δ (k + a) (k + b) x = mass δ a b x := by
  unfold mass
  rw [← intervalIntegral.integral_comp_add_left]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [pulse, show (k : ℝ) + s - x = (s - x) + k by ring, Int.fract_add_natCast]

private def Window :=
  {q : ℚ × ℚ // 0 ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ 1}

private def Window.left (q : Window) : ℝ≥0 :=
  ⟨q.val.1, q.property.1⟩

private def Window.right (q : Window) : ℝ≥0 :=
  ⟨q.val.2, q.property.1.trans q.property.2.1⟩

private theorem Window.ordered (q : Window) : q.left ≤ q.right :=
  q.property.2.1

private theorem Window.length_le (q : Window) : q.right ≤ q.left + 1 := by
  change (q.val.2 : ℝ) ≤ (q.val.1 : ℝ) + 1
  linarith [q.property.1, q.property.2.2]

private theorem mass_separates {δ x y : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hxy : x < y) :
    ∃ q : Window, mass δ q.left q.right x ≠ mass δ q.left q.right y := by
  have getWindow : ∀ {l r : ℝ}, 0 ≤ l → r ≤ 1 → l < r →
      ∃ (q : Window), l < (q.left : ℝ) ∧ q.left < q.right ∧ (q.right : ℝ) < r := by
    intro l r hl hr hlr
    obtain ⟨a, ha, har⟩ := exists_rat_btwn hlr
    obtain ⟨b, hab, hb⟩ := exists_rat_btwn har
    exact ⟨⟨(a, b), hl.trans ha.le, hab.le, hb.le.trans hr⟩, ha, hab, hb⟩
  have negFract {s z : ℝ} (hs : 0 < s) (hz : z < 1) (hsz : s < z) :
      Int.fract (s - z) = s - z + 1 := by
    rw [← Int.fract_add_one (s - z)]
    exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
  by_cases hwrap : y + δ ≤ x + 1
  · obtain ⟨q, ha, hab, hb⟩ := getWindow hx.1.le (min_le_left y (x + δ) |>.trans hy.2.le)
      (lt_min hxy (by linarith))
    have hab' : (q.left : ℝ) < (q.right : ℝ) := hab
    have hmassx : mass δ q.left q.right x = (q.right : ℝ) - q.left := by
      unfold mass
      rw [intervalIntegral.integral_congr_Ioo_of_le hab'.le (g := fun _ => (1 : ℝ))]
      · simp
      · intro s hs
        have hsx : x < s := ha.trans hs.1
        have hsd : s < x + δ := hs.2.trans (hb.trans_le (min_le_right _ _))
        have hf : Int.fract (s - x) = s - x :=
          Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
        exact indicator_of_mem (show Int.fract (s - x) ∈ Icc 0 δ by rw [hf]; constructor <;> linarith) _
    have hmassy : mass δ q.left q.right y = 0 := by
      unfold mass
      rw [intervalIntegral.integral_congr_Ioo_of_le hab'.le (g := fun _ => (0 : ℝ))]
      · simp
      · intro s hs
        have hsx : x < s := ha.trans hs.1
        have hsy : s < y := hs.2.trans (hb.trans_le (min_le_left _ _))
        rw [pulse, indicator_of_notMem]
        rw [negFract (hx.1.trans hsx) hy.2 hsy]
        exact fun h => (show ¬ s - y + 1 ≤ δ by linarith) h.2
    exact ⟨q, by rw [hmassx, hmassy]; linarith⟩
  · obtain ⟨q, ha, hab, hb⟩ := getWindow (le_max_left 0 (x + δ - 1)) hx.2.le
      (max_lt hx.1 (by linarith))
    have hab' : (q.left : ℝ) < (q.right : ℝ) := hab
    have hmassx : mass δ q.left q.right x = 0 := by
      unfold mass
      rw [intervalIntegral.integral_congr_Ioo_of_le hab'.le (g := fun _ => (0 : ℝ))]
      · simp
      · intro s hs
        have hsl := ha.trans hs.1
        have hsx : s < x := hs.2.trans hb
        rw [pulse, indicator_of_notMem]
        rw [negFract ((le_max_left _ _).trans_lt hsl) hx.2 hsx]
        exact fun h => (show ¬ s - x + 1 ≤ δ by
          have := (le_max_right 0 (x + δ - 1)).trans_lt hsl
          linarith) h.2
    have hmassy : mass δ q.left q.right y = (q.right : ℝ) - q.left := by
      unfold mass
      rw [intervalIntegral.integral_congr_Ioo_of_le hab'.le (g := fun _ => (1 : ℝ))]
      · simp
      · intro s hs
        have hs0 : 0 < s := (le_max_left _ _).trans_lt (ha.trans hs.1)
        have hsx : s < x := hs.2.trans hb
        rw [pulse, indicator_of_mem]
        rw [negFract hs0 hy.2 (hsx.trans hxy)]
        constructor <;> linarith [hy.2]
    exact ⟨q, by rw [hmassx, hmassy]; linarith⟩

private theorem brownian_average {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {a b : ℝ≥0} (hab : a ≤ b) (hba : b ≤ a + 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n, (W (k + b) ω - W (k + a) ω)) / n) atTop (𝓝 0) := by
  let times (n : ℕ) : ℝ≥0 := (↑(n / 2) : ℝ≥0) + if n % 2 = 0 then a else b
  have hEven (k : ℕ) : times (2 * k) = k + a := by
    simp [times, show 2 * k / 2 = k by omega, show 2 * k % 2 = 0 by omega]
  have hOdd (k : ℕ) : times (2 * k + 1) = k + b := by
    simp [times, show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega]
  have hm : Monotone times := by
    apply monotone_nat_of_le_succ
    intro n
    by_cases hn : n % 2 = 0
    · rw [show n = 2 * (n / 2) by omega, hEven, hOdd]
      exact add_le_add_right hab _
    · rw [show n = 2 * (n / 2) + 1 by omega, hOdd,
        show 2 * (n / 2) + 1 + 1 = 2 * (n / 2 + 1) by omega, hEven]
      push_cast
      simpa only [add_assoc, add_comm (1 : ℝ≥0) a] using
        (add_le_add_right hba ((n / 2 : ℕ) : ℝ≥0))
  let Z (k : ℕ) (ω : Ω) := W (k + b) ω - W (k + a) ω
  have hInd : iIndepFun Z P := by
    have hi := (hW.toIsPreBrownianReal.hasIndepIncrements.nat hm).precomp
      (g := fun k : ℕ => 2 * k) (by intro i j h; change 2 * i = 2 * j at h; omega)
    simpa only [Z, hEven, hOdd] using hi
  have hlaw (k : ℕ) : HasLaw (Z k) (gaussianReal 0 (nndist b.val a.val)) P := by
    have hdist : nndist ((k : ℝ≥0) + b).val ((k : ℝ≥0) + a).val = nndist b.val a.val := by
      change nndist (((k : ℝ≥0) + b : ℝ≥0) : ℝ) (((k : ℝ≥0) + a : ℝ≥0) : ℝ) = _
      simp only [NNReal.coe_add, Real.nndist_eq, add_sub_add_left_eq_sub]
      rfl
    simpa only [Z, Pi.sub_def, hdist] using
      hW.toIsPreBrownianReal.hasLaw_sub (k + b) (k + a)
  have hi : Integrable (Z 0) P := by
    have hi' : Integrable id (gaussianReal 0 (nndist b.val a.val)) :=
      (memLp_id_gaussianReal 1).integrable (by simp)
    rw [← (hlaw 0).map_eq] at hi'
    exact hi'.comp_aemeasurable (hlaw 0).aemeasurable
  have hmean : P[Z 0] = 0 := by
    rw [(hlaw 0).integral_eq, integral_id_gaussianReal]
  simpa only [Z, hmean] using strong_law_ae_real Z hi
    (fun _ _ h => hInd.indepFun h) (fun k => (hlaw k).identDistrib (hlaw 0))

private theorem observation_average {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : Ω → ℝ) {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (A σ δ : ℝ) (q : Window) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n,
        (Ysol X W A σ δ (k + q.right) ω - Ysol X W A σ δ (k + q.left) ω)) / n)
      atTop (𝓝 (A * mass δ q.left q.right (X ω))) := by
  filter_upwards [brownian_average hW q.ordered q.length_le] with ω hω
  have hstep (k : ℕ) :
      Ysol X W A σ δ (k + q.right) ω - Ysol X W A σ δ (k + q.left) ω =
        A * mass δ q.left q.right (X ω) +
          σ * (W (k + q.right) ω - W (k + q.left) ω) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_pulse δ (X ω) 0 ((k : ℝ≥0) + q.left))
      (intervalIntegrable_pulse δ (X ω) ((k : ℝ≥0) + q.left) ((k : ℝ≥0) + q.right))
    change mass δ 0 ((k : ℝ≥0) + q.left) (X ω) +
      mass δ ((k : ℝ≥0) + q.left) ((k : ℝ≥0) + q.right) (X ω) =
      mass δ 0 ((k : ℝ≥0) + q.right) (X ω) at hadj
    simp only [NNReal.coe_add, NNReal.coe_natCast, mass_shift] at hadj
    change A * mass δ 0 ((k : ℝ≥0) + q.right) (X ω) + σ * W (k + q.right) ω -
      (A * mass δ 0 ((k : ℝ≥0) + q.left) (X ω) + σ * W (k + q.left) ω) = _
    simp only [NNReal.coe_add, NNReal.coe_natCast]
    rw [← hadj]
    ring
  have ht := tendsto_const_nhds.add (tendsto_const_nhds.mul hω :
    Tendsto (fun n : ℕ => σ * ((∑ k ∈ Finset.range n,
      (W (k + q.right) ω - W (k + q.left) ω)) / n)) atTop (𝓝 (σ * 0)))
    (f := fun _ : ℕ => A * mass δ q.left q.right (X ω))
  simp only [mul_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  field_simp
  <;> ring

private theorem recover {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : Ω → ℝ) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) {A σ δ : ℝ} (hA : 0 < A) (hd : 0 < δ) (hd' : δ < 1)
    (hX : ∀ᵐ ω ∂P, X ω ∈ Ioo (0 : ℝ) 1) :
    ∃ G : Ω → ℝ, Measurable[⨆ t, natFilt (Ysol X W A σ δ) t] G ∧ G =ᵐ[P] X := by
  let Y := Ysol X W A σ δ
  let m := ⨆ t, natFilt Y t
  let Z (n : ℕ) (ω : Ω) (q : Window) :=
    (∑ k ∈ Finset.range n, (Y (k + q.right) ω - Y (k + q.left) ω)) / (n : ℝ)
  have hmY (t : ℝ≥0) : Measurable[m] (Y t) := by
    apply Measurable.of_comap_le
    change MeasurableSpace.comap (Y t) (borel ℝ) ≤ ⨆ s, natFilt Y s
    exact le_trans (le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl) :
      MeasurableSpace.comap (Y t) (borel ℝ) ≤ natFilt Y t) (le_iSup (natFilt Y) t)
  have hmZ (n : ℕ) (q : Window) : Measurable[m] (fun ω => Z n ω q) := by
    exact ((Finset.range n).measurable_fun_sum fun k _ =>
      (hmY (k + q.right)).sub (hmY (k + q.left))).div_const _
  let L (ω : Ω) (q : Window) := liminf (fun n => Z n ω q) atTop
  have hmL : Measurable[m] L := measurable_pi_lambda _ fun q =>
    Measurable.liminf (fun n => hmZ n q)
  let F (x : Ioo (0 : ℝ) 1) (q : Window) := A * mass δ q.left q.right x
  have hmF : Measurable F := measurable_pi_lambda _ fun q =>
    measurable_const.mul ((measurable_mass δ q.left q.right).comp measurable_subtype_coe)
  have hFi : Injective F := by
    have sep : ∀ x y : Ioo (0 : ℝ) 1, (x : ℝ) < y → F x ≠ F y := by
      intro x y hxy he
      obtain ⟨q, hq⟩ := mass_separates hd hd' x.property y.property hxy
      exact hq (mul_left_cancel₀ hA.ne' (congrFun he q))
    intro x y h
    apply Subtype.ext
    exact (lt_trichotomy (x : ℝ) (y : ℝ)).resolve_left (fun hlt => sep x y hlt h)
      |>.resolve_right (fun hlt => sep y x hlt h.symm)
  letI : Countable Window := by unfold Window; infer_instance
  letI : StandardBorelSpace (Ioo (0 : ℝ) 1) := measurableSet_Ioo.standardBorel
  letI : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by constructor <;> norm_num⟩⟩
  have hEmb := hmF.measurableEmbedding hFi
  refine ⟨fun ω => (hEmb.invFun (L ω) : ℝ),
    measurable_subtype_coe.comp (hEmb.measurable_invFun.comp hmL), ?_⟩
  have hlim : ∀ᵐ ω ∂P, ∀ q : Window,
      Tendsto (fun n => Z n ω q) atTop (𝓝 (A * mass δ q.left q.right (X ω))) :=
    (ae_all_iff (μ := P)).2 fun q => @observation_average Ω mΩ P _ X W hW A σ δ q
  filter_upwards [hX, hlim] with ω hx hω
  have heq : L ω = F ⟨X ω, hx⟩ := funext fun q => (hω q).liminf_eq
  change (hEmb.invFun (L ω) : ℝ) = X ω
  rw [heq, hEmb.leftInverse_invFun ⟨X ω, hx⟩]

theorem OMA.solution : type_of% @OMA.S_mo_477241.main := by
  intro Ω mΩ P hP X W A σ δ hd hd' hA hσ hmX hX hmW hW hInd τ hτ hτ'
  have hXI : ∀ᵐ ω ∂P, X ω ∈ Ioo (0 : ℝ) 1 := by
    apply (hX.ae_iff (measurableSet_setOfPred.1 (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)))).2
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  obtain ⟨G, hmG, hGX⟩ := recover X hW hA hd hd' hXI
  let Y := Ysol X W A σ δ
  have hmY (t : ℝ≥0) : Measurable (Y t) := by
    exact (measurable_const.mul ((measurable_mass δ 0 t).comp hmX)).add
      (measurable_const.mul (hmW t))
  let ℱ : Filtration ℕ mΩ :=
    ⟨fun n => natFilt Y (τ n),
      fun i j hij => iSup_le fun s => iSup_le fun hs =>
        le_iSup_of_le s (le_iSup_of_le (hs.trans (hτ hij)) le_rfl),
      fun n => iSup_le fun s => iSup_le fun _ => (hmY s).comap_le⟩
  have hinfty : (⨆ t, natFilt Y t) ≤ ⨆ n, ℱ n := by
    refine iSup_le fun t => ?_
    obtain ⟨n, hn⟩ := (eventually_atTop.1 (hτ'.eventually_ge_atTop t))
    refine le_trans ?_ (le_iSup ℱ n)
    exact iSup_le fun s => iSup_le fun hs =>
      le_iSup_of_le s (le_iSup_of_le (hs.trans (hn n le_rfl)) le_rfl)
  have hiX : Integrable X P := by
    refine (integrable_const (1 : ℝ)).mono' hmX.aestronglyMeasurable ?_
    filter_upwards [hXI] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos hω.1]
    exact hω.2.le
  have hiG : Integrable G P := hiX.congr hGX.symm
  have hsmG : StronglyMeasurable[⨆ n, ℱ n] G :=
    (hmG.mono hinfty le_rfl).stronglyMeasurable
  have heq (n : ℕ) : P[G | ℱ n] =ᵐ[P] P[X | ℱ n] := condExp_congr_ae hGX
  constructor
  · filter_upwards [hiG.tendsto_ae_condExp hsmG, ae_all_iff.2 heq, hGX] with ω hω he h
    rw [← h]
    exact hω.congr he
  · have ht := hiG.tendsto_eLpNorm_condExp hsmG
    have ht' : Tendsto (fun n => eLpNorm (P[X | ℱ n] - X) 1 P) atTop (𝓝 0) :=
      ht.congr fun n => eLpNorm_congr_ae ((heq n).sub hGX)
    have hr := ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht')
    simp only [Function.comp_apply, ENNReal.toReal_zero] at hr
    refine hr.congr fun n => ?_
    change (eLpNorm (P[X | ℱ n] - X) 1 P).toReal = _
    rw [eLpNorm_one_eq_lintegral_enorm, ←
      integral_norm_eq_lintegral_enorm (integrable_condExp.sub hiX).aestronglyMeasurable]
    rfl
