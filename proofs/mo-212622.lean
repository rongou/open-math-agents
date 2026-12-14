import OMAStatements.S_mo_212622

open MeasureTheory Filter Set

namespace OMA

lemma moShift {X : Type*} {T : X → X} (g : X → ℝ) (n : ℕ) (x : X) :
    birkhoffSum T g (n + 1) x = g x + birkhoffSum T g n (T x) := by
  first | exact congrFun (birkhoffSum_succ' T g n) x | exact birkhoffSum_succ_apply' T g n x | exact birkhoffSum_succ' T g n x

section
variable {X : Type*} [m : MeasurableSpace X] {T : X → X} {μ : Measure X}

lemma moMeasSum (hT : Measurable T) {g : X → ℝ} (hg : Measurable g) (n : ℕ) :
    Measurable (birkhoffSum T g n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    rw [show birkhoffSum T g (n + 1) = (fun x => g x + birkhoffSum T g n (T x)) from funext (moShift g n)]
    exact hg.add (ih.comp hT)

lemma moMaximal (hT : MeasurePreserving T μ μ) {g : X → ℝ}
    (hgm : Measurable g) (hg : Integrable g μ) :
    0 ≤ ∫ x in {x | ∃ n : ℕ, 0 < birkhoffSum T g n x}, g x ∂μ := by
  classical
  let M : ℕ → X → ℝ := Nat.rec (fun _ => 0) (fun _ u x => max 0 (g x + u (T x)))
  have hs (n : ℕ) (x : X) : M (n + 1) x = max 0 (g x + M n (T x)) := rfl
  have hn (n : ℕ) (x : X) : 0 ≤ M n x := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _
  have hm : Monotone M := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact fun x => hn 1 x
    | succ n ih =>
      intro x
      change M (n + 1) x ≤ M (n + 1 + 1) x
      rw [hs n x, hs (n + 1) x]
      exact max_le_max le_rfl (add_le_add_right (ih (T x)) _)
  have hbound (n k : ℕ) (hk : k ≤ n) (x : X) : birkhoffSum T g k x ≤ M n x := by
    induction k generalizing n x with
    | zero => simpa [birkhoffSum] using hn n x
    | succ k ih =>
      cases n with
      | zero => omega
      | succ n =>
        rw [moShift, hs]
        exact (add_le_add_right (ih n (by omega) (T x)) _).trans (le_max_right _ _)
  have hatt (n : ℕ) (x : X) : ∃ k : ℕ, M n x = birkhoffSum T g k x := by
    induction n generalizing x with
    | zero => exact ⟨0, by simp [M, birkhoffSum]⟩
    | succ n ih =>
      rw [hs]
      by_cases hp : 0 ≤ g x + M n (T x)
      · obtain ⟨k, hk⟩ := ih (T x)
        exact ⟨k + 1, by rw [max_eq_right hp, hk, moShift]⟩
      · exact ⟨0, by rw [max_eq_left (le_of_not_ge hp)]; simp [birkhoffSum]⟩
  have hMeas (n : ℕ) : Measurable (M n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact measurable_const.max (hgm.add (ih.comp hT.measurable))
  have hInt (n : ℕ) : Integrable (M n) μ := by
    induction n with
    | zero => exact integrable_zero _ _ _
    | succ n ih => exact (integrable_zero X ℝ μ).sup (hg.add (hT.integrable_comp_of_integrable ih))
  let A : ℕ → Set X := fun n => {x | 0 < M n x}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_lt measurable_const (hMeas n)
  have hAm : Monotone A := fun i j hij x hx => lt_of_lt_of_le hx (hm hij x)
  have hu : (⋃ n, A n) = {x | ∃ n : ℕ, 0 < birkhoffSum T g n x} := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, hx⟩
      obtain ⟨k, hk⟩ := hatt n x
      exact ⟨k, hk ▸ hx⟩
    · rintro ⟨n, hx⟩
      exact ⟨n, lt_of_lt_of_le hx (hbound n n le_rfl x)⟩
  have hPos (n : ℕ) : 0 ≤ ∫ x in A n, g x ∂μ := by
    have hp (x : X) : M n x ≤ (A n).indicator g x + M n (T x) := by
      rcases em (x ∈ A n) with hx | hx
      · rw [Set.indicator_of_mem hx g]
        have hle := hm (Nat.le_succ n) x
        rw [hs] at hle
        have hp : 0 < M n x := hx
        by_cases hh : 0 ≤ g x + M n (T x)
        · simpa only [max_eq_right hh] using hle
        · rw [max_eq_left (le_of_not_ge hh)] at hle
          exact False.elim (not_lt_of_ge hle hp)
      · rw [Set.indicator_of_notMem hx g, zero_add]
        exact (le_of_not_gt hx).trans (hn n (T x))
    have hind := hg.indicator (hA n)
    have hcomp := hT.integrable_comp_of_integrable (hInt n)
    have hmono : (∫ x, M n x ∂μ) ≤ ∫ x, (A n).indicator g x + (M n ∘ T) x ∂μ :=
      integral_mono (hInt n) (hind.add hcomp) hp
    have heq : (∫ x, (M n ∘ T) x ∂μ) = ∫ x, M n x ∂μ := by
      change (∫ x, M n (T x) ∂μ) = ∫ x, M n x ∂μ
      rw [← integral_map hT.aemeasurable (hT.map_eq.symm ▸ (hInt n).aestronglyMeasurable), hT.map_eq]
    rw [integral_add hind hcomp, integral_indicator (hA n), heq] at hmono
    linarith
  rw [← hu]
  exact ge_of_tendsto' (tendsto_setIntegral_of_monotone hA hAm hg.integrableOn) hPos

abbrev moBad (T : X → X) (g : X → ℝ) : Set X :=
  {x | ∀ a : ℝ, ∃ n : ℕ, a < birkhoffSum T g n x}

lemma moBadNull [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) {g : X → ℝ}
    (hgm : Measurable g) (hgi : Integrable g μ)
    (hzero : ∀ s : Set X, MeasurableSet s → T ⁻¹' s = s → ∫ x in s, g x ∂μ = 0)
    {δ : ℝ} (hδ : 0 < δ) : μ (moBad T (fun x => g x - δ)) = 0 := by
  classical
  let h : X → ℝ := fun x => g x - δ
  let B := moBad T h
  have hBm : MeasurableSet B := by
    have he : B = ⋂ k : ℕ, ⋃ n : ℕ, {x | (k : ℝ) < birkhoffSum T h n x} := by
      ext x
      simp only [B, moBad, mem_ofPred_eq, mem_iInter, mem_iUnion]
      refine ⟨fun H k => H k, fun H a => ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_gt a
      obtain ⟨n, hn⟩ := H k
      exact ⟨n, hk.trans hn⟩
    rw [he]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const (moMeasSum hT.measurable (hgm.sub measurable_const) n)
  have hBx (x : X) : T x ∈ B ↔ x ∈ B := by
    change (∀ a : ℝ, ∃ n, a < birkhoffSum T h n (T x)) ↔ (∀ a : ℝ, ∃ n, a < birkhoffSum T h n x)
    constructor
    · intro H a
      obtain ⟨n, hn⟩ := H (a - h x)
      refine ⟨n + 1, ?_⟩
      rw [moShift]
      linarith
    · intro H a
      obtain ⟨n, hn⟩ := H (max 0 (a + h x))
      cases n with
      | zero =>
        simp only [birkhoffSum, Finset.range_zero, Finset.sum_empty] at hn
        exact False.elim ((not_lt_of_ge (le_max_left _ _)) hn)
      | succ n =>
        rw [moShift] at hn
        have hh := (le_max_right (0 : ℝ) (a + h x)).trans_lt hn
        exact ⟨n, by linarith⟩
  have hBinv : T ⁻¹' B = B := Set.ext hBx
  have hi : Integrable h μ := hgi.sub (integrable_const δ)
  have hsum (x : X) (n : ℕ) :
      birkhoffSum T (B.indicator h) n x = B.indicator (birkhoffSum T h n) x := by
    induction n generalizing x with
    | zero => by_cases hx : x ∈ B <;> simp [birkhoffSum, hx]
    | succ n ih =>
      rw [moShift, ih]
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem ((hBx x).2 hx), moShift]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx,
          Set.indicator_of_notMem (mt (hBx x).1 hx), add_zero]
  have he : {x | ∃ n : ℕ, 0 < birkhoffSum T (B.indicator h) n x} = B := by
    ext x
    simp only [mem_ofPred_eq, hsum]
    by_cases hx : x ∈ B
    · exact iff_of_true (by simpa [hx] using (hx : ∀ a : ℝ, ∃ n, a < birkhoffSum T h n x) 0) hx
    · simp [hx]
  have hp := moMaximal hT ((hgm.sub measurable_const).indicator hBm) (hi.indicator hBm)
  change 0 ≤ ∫ x in {x | ∃ n : ℕ, 0 < birkhoffSum T (B.indicator h) n x}, B.indicator h x ∂μ at hp
  rw [he] at hp
  have hEq : (∫ x in B, B.indicator h x ∂μ) = ∫ x in B, h x ∂μ := by
    apply setIntegral_congr_fun hBm
    intro x hx
    exact Set.indicator_of_mem hx _
  rw [hEq] at hp
  change 0 ≤ ∫ x in B, g x - δ ∂μ at hp
  rw [integral_sub hgi.integrableOn (integrable_const δ), hzero B hBm hBinv, integral_const] at hp
  have hh : 0 ≤ 0 - μ.real B * δ := by
    simpa [smul_eq_mul, Measure.real, Measure.restrict_apply_univ] using hp
  have hz : μ.real B = 0 := by
    by_contra hne
    have hpos : 0 < μ.real B := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    linarith [mul_pos hpos hδ]
  exact (measureReal_eq_zero_iff (measure_ne_top μ B)).mp hz

lemma moUpper [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) {g : X → ℝ}
    (hgm : Measurable g) (hgi : Integrable g μ)
    (hzero : ∀ s : Set X, MeasurableSet s → T ⁻¹' s = s → ∫ x in s, g x ∂μ = 0) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, birkhoffAverage ℝ T g n x < ε := by
  classical
  have hq : ∀ᵐ x ∂μ, ∀ q : ℚ, 0 < (q : ℝ) → x ∉ moBad T (fun x => g x - (q : ℝ)) := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : 0 < (q : ℝ)
    · have hh : ∀ᵐ x ∂μ, x ∉ moBad T (fun x => g x - (q : ℝ)) := by
        rw [ae_iff]
        simpa only [not_not, ofPred_mem_eq] using moBadNull hT hgm hgi hzero hq
      exact hh.mono fun x hx _ => hx
    · exact Eventually.of_forall fun _ h => (hq h).elim
  filter_upwards [hq] with x hx ε hε
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  have hb := hx q hq0
  change ¬ (∀ a : ℝ, ∃ n : ℕ, a < birkhoffSum T (fun y => g y - (q : ℝ)) n x) at hb
  push Not at hb
  obtain ⟨b, hb⟩ := hb
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (b / (ε - (q : ℝ))))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := (le_max_left _ _).trans_lt (hN.trans_le hNn)
  have hmul : b < (n : ℝ) * (ε - (q : ℝ)) :=
    (div_lt_iff₀ (sub_pos.mpr hqε)).mp ((le_max_right _ _).trans_lt (hN.trans_le hNn))
  have hs : birkhoffSum T g n x - (n : ℝ) * (q : ℝ) ≤ b := by
    simpa [birkhoffSum, Finset.sum_sub_distrib, nsmul_eq_mul] using hb n
  rw [birkhoffAverage, smul_eq_mul, mul_comm, ← div_eq_mul_inv, div_lt_iff₀ hnpos]
  linarith

lemma moSigma : S_mo_212622.invariantSigma T = MeasurableSpace.invariants T := by
  apply le_antisymm
  · exact MeasurableSpace.generateFrom_le fun s hs => MeasurableSpace.measurableSet_invariants.mpr hs
  · exact fun s hs => MeasurableSpace.measurableSet_generateFrom (MeasurableSpace.measurableSet_invariants.mp hs)

lemma moPointwise [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) {f : X → ℝ}
    (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop
      (nhds (condExp (S_mo_212622.invariantSigma T) μ f x)) := by
  rw [moSigma]
  let c := condExp (MeasurableSpace.invariants T) μ f
  have hcm : @Measurable X ℝ (MeasurableSpace.invariants T) _ c := stronglyMeasurable_condExp.measurable
  have hci : Integrable c μ := integrable_condExp
  have hcle : MeasurableSpace.invariants T ≤ m := MeasurableSpace.invariants_le _
  have hcf : c ∘ T = c := MeasurableSpace.comp_eq_of_measurable_invariants hcm
  let f' := hf.aestronglyMeasurable.mk f
  have hfm : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hff : f =ᵐ[μ] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hfi : Integrable f' μ := hf.congr hff
  let g := f' - c
  have hgm : Measurable g := hfm.sub (hcm.mono hcle le_rfl)
  have hgi : Integrable g μ := hfi.sub hci
  have hzero (s : Set X) (hs : MeasurableSet s) (hi : T ⁻¹' s = s) : ∫ x in s, g x ∂μ = 0 := by
    have he : (∫ x in s, c x ∂μ) = ∫ x in s, f x ∂μ :=
      setIntegral_condExp hcle hf (MeasurableSpace.measurableSet_invariants.mpr ⟨hs, hi⟩)
    change (∫ x in s, f' x - c x ∂μ) = 0
    rw [integral_sub hfi.integrableOn hci.integrableOn, he]
    exact sub_eq_zero.mpr (integral_congr_ae (ae_restrict_of_ae hff.symm))
  have hneg (s : Set X) (hs : MeasurableSet s) (hi : T ⁻¹' s = s) : ∫ x in s, (-g) x ∂μ = 0 := by
    change (∫ x in s, -g x ∂μ) = 0
    rw [integral_neg, hzero s hs hi, neg_zero]
  have horb : ∀ᵐ x ∂μ, ∀ k : ℕ, f (T^[k] x) = f' (T^[k] x) := by
    exact ae_all_iff.mpr fun k => (hT.iterate k).quasiMeasurePreserving.ae hff
  filter_upwards [moUpper hT hgm hgi hzero, moUpper hT hgm.neg hgi.neg hneg, horb] with x hx hnx hfx
  have hciter (k : ℕ) : c (T^[k] x) = c x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (congrFun hcf _).trans ih
  have he (n : ℕ) (hn : 0 < n) :
      birkhoffAverage ℝ T g n x = birkhoffAverage ℝ T f n x - c x := by
    have hcast : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    simp [birkhoffAverage, birkhoffSum, g, Pi.sub_apply, hciter, ← hfx, Finset.sum_sub_distrib, nsmul_eq_mul, smul_eq_mul]
    field_simp
  have hen (n : ℕ) : birkhoffAverage ℝ T (-g) n x = -birkhoffAverage ℝ T g n x := by
    simp [birkhoffAverage, birkhoffSum, smul_eq_mul]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hx ε hε, hnx ε hε, eventually_gt_atTop (0 : ℕ)] with n h1 h2 hn
  rw [hen, he n hn] at h2
  rw [he n hn] at h1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
end
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_212622.main := by
  intro X m T F E hnull hE hdisj huniv μ hT f hf hfi
  filter_upwards [OMA.moPointwise hT hfi] with x hx
  exact ⟨fun ν => (hE ν f hf).2 x, fun _ => hx⟩
