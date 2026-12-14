import OMAStatements.S_mo_499646
import Mathlib

namespace OMA.Aux499646
open Filter MeasureTheory ProbabilityTheory Set OMA.S_mo_499646
open scoped BigOperators Topology

section A
variable {Ω : Type*} [MeasurableSpace Ω] (P : Charge Ω)

theorem mass_mono {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (h : A ⊆ B) :
    P.mass A ≤ P.mass B := by
  have e : B = A ∪ (B \ A) := (Set.union_sdiff_cancel h).symm
  have := P.additive A (B \ A) hA (hB.diff hA) Set.disjoint_sdiff_right
  rw [← e] at this
  have := P.nonnegative (B \ A) (hB.diff hA)
  linarith

theorem mass_compl {A : Set Ω} (hA : MeasurableSet A) : P.mass Aᶜ = 1 - P.mass A := by
  have := P.additive A Aᶜ hA hA.compl disjoint_compl_right
  rw [Set.union_compl_self, P.univ_mass] at this
  linarith

theorem mass_le_one {A : Set Ω} (hA : MeasurableSet A) : P.mass A ≤ 1 := by
  have := mass_compl P hA
  have := P.nonnegative Aᶜ hA.compl
  linarith

theorem mass_union_le {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P.mass (A ∪ B) ≤ P.mass A + P.mass B := by
  have e : A ∪ B = A ∪ (B \ A) := (Set.union_sdiff_self).symm
  rw [e, P.additive A (B \ A) hA (hB.diff hA) Set.disjoint_sdiff_right]
  have := mass_mono P (hB.diff hA) hB Set.sdiff_subset
  linarith

theorem mass_iUnion_finset {ι : Type*} (s : Finset ι) (A : ι → Set Ω)
    (hA : ∀ i ∈ s, MeasurableSet (A i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j)) :
    P.mass (⋃ i ∈ s, A i) = ∑ i ∈ s, P.mass (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P.empty_mass]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hs : ∀ i ∈ s, MeasurableSet (A i) := fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have hm : MeasurableSet (⋃ i ∈ s, A i) := Finset.measurableSet_biUnion s hs
    rw [P.additive _ _ (hA a (Finset.mem_insert_self a s)) hm, ih hs]
    · intro i hi j hj hij
      exact hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    · rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hd a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))

theorem mass_iUnion_finset_le {ι : Type*} (s : Finset ι) (A : ι → Set Ω)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    P.mass (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, P.mass (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P.empty_mass]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hs : ∀ i ∈ s, MeasurableSet (A i) := fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have hm : MeasurableSet (⋃ i ∈ s, A i) := Finset.measurableSet_biUnion s hs
    have := mass_union_le P (hA a (Finset.mem_insert_self a s)) hm
    have := ih hs
    linarith

end A

section B
variable {Ω : Type*} [MeasurableSpace Ω] (P : Charge Ω)

def G (Y : Ω → ℝ) (x : ℝ) : ℝ := P.mass {ω | Y ω ≤ x}

theorem G_mono {Y : Ω → ℝ} (hY : Measurable Y) : Monotone (G P Y) := by
  intro x y hxy
  exact mass_mono P (measurableSet_le hY measurable_const) (measurableSet_le hY measurable_const)
    (fun ω (h : Y ω ≤ x) => (show Y ω ≤ y from h.trans hxy))

theorem G_nonneg {Y : Ω → ℝ} (hY : Measurable Y) (x : ℝ) : 0 ≤ G P Y x :=
  P.nonnegative _ (measurableSet_le hY measurable_const)

theorem tail_tendsto {Y : Ω → ℝ} (hY : Measurable Y)
    (hint : IntegrableOn (secondTail P Y) (Ioi (0 : ℝ)) volume) :
    Tendsto (fun t => P.mass {ω | t < |Y ω|}) atTop (𝓝 0) := by
  set h : ℝ → ℝ := fun t => P.mass {ω | t < |Y ω|} with hh
  have hms : ∀ t : ℝ, MeasurableSet {ω | t < |Y ω|} := fun t =>
    measurableSet_lt measurable_const hY.abs
  have hanti : Antitone h := by
    intro x y hxy
    exact mass_mono P (hms y) (hms x) (fun ω (hω : y < |Y ω|) => (show x < |Y ω| from
      lt_of_le_of_lt hxy hω))
  have hnn : ∀ t, 0 ≤ h t := fun t => P.nonnegative _ (hms t)
  have hbdd : BddBelow (range h) := ⟨0, by rintro _ ⟨t, rfl⟩; exact hnn t⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  have hc0 : 0 ≤ ⨅ t, h t := le_ciInf hnn
  suffices hc : ⨅ t, h t = 0 by rw [hc] at hlim; exact hlim
  by_contra hne
  have hcpos : 0 < ⨅ t, h t := lt_of_le_of_ne hc0 (Ne.symm hne)
  set c := ⨅ t, h t
  have hint1 : IntegrableOn (secondTail P Y) (Ioi (1 : ℝ)) volume :=
    hint.mono_set (Ioi_subset_Ioi zero_le_one)
  have hconst : IntegrableOn (fun _ : ℝ => c) (Ioi (1 : ℝ)) volume := by
    refine Integrable.mono' hint1 aestronglyMeasurable_const ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall ?_)
    intro t (ht : 1 < t)
    have hct : c ≤ h t := ciInf_le hbdd t
    rw [Real.norm_eq_abs, abs_of_pos hcpos]
    show c ≤ 2 * t * h t
    nlinarith [hnn t]
  rw [integrableOn_const_iff] at hconst
  rcases hconst with h0 | hfin
  · exact hne (by simpa using h0)
  · simp [Real.volume_Ioi] at hfin

theorem G_atBot {Y : Ω → ℝ} (hY : Measurable Y)
    (hint : IntegrableOn (secondTail P Y) (Ioi (0 : ℝ)) volume) :
    Tendsto (G P Y) atBot (𝓝 0) := by
  have ht := (tail_tendsto P hY hint).comp
    (show Tendsto (fun x : ℝ => -x / 2) atBot atTop by
      have : Tendsto (fun x : ℝ => -x) atBot atTop := tendsto_neg_atBot_atTop
      exact this.atTop_div_const (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Filter.Eventually.of_forall (G_nonneg P hY)) ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  refine mass_mono P (measurableSet_le hY measurable_const)
    (measurableSet_lt measurable_const hY.abs) ?_
  intro ω (hω : Y ω ≤ x)
  show -x / 2 < |Y ω|
  have : -x ≤ |Y ω| := by rw [abs_eq_max_neg]; exact le_max_of_le_right (by linarith)
  linarith

theorem G_atTop {Y : Ω → ℝ} (hY : Measurable Y)
    (hint : IntegrableOn (secondTail P Y) (Ioi (0 : ℝ)) volume) :
    Tendsto (G P Y) atTop (𝓝 1) := by
  have hms : ∀ x : ℝ, MeasurableSet {ω | x < Y ω} := fun x => measurableSet_lt measurable_const hY
  have hG : ∀ x, G P Y x = 1 - P.mass {ω | x < Y ω} := by
    intro x
    have := mass_compl P (hms x)
    have hc : {ω | x < Y ω}ᶜ = {ω | Y ω ≤ x} := by ext ω; simp
    rw [hc] at this
    simp only [G]; rw [this]
  have hsq : Tendsto (fun x => P.mass {ω | x < Y ω}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tail_tendsto P hY hint)
      (fun x => P.nonnegative _ (hms x)) ?_
    intro x
    exact mass_mono P (hms x) (measurableSet_lt measurable_const hY.abs)
      (fun ω (hω : x < Y ω) => (show x < |Y ω| from lt_of_lt_of_le hω (le_abs_self _)))
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub hsq
  rw [sub_zero] at this
  exact this.congr (fun x => (hG x).symm)

noncomputable def law {Y : Ω → ℝ} (hY : Measurable Y) : Measure ℝ :=
  (G_mono P hY).stieltjesFunction.measure

theorem stieltjes_bounds {Y : Ω → ℝ} (hY : Measurable Y) (x : ℝ) :
    G P Y x ≤ (G_mono P hY).stieltjesFunction x ∧
      (G_mono P hY).stieltjesFunction x ≤ G P Y (x + 1) := by
  rw [Monotone.stieltjesFunction_eq]
  exact ⟨(G_mono P hY).le_rightLim le_rfl, (G_mono P hY).rightLim_le (by linarith)⟩

theorem stieltjes_atBot {Y : Ω → ℝ} (hY : Measurable Y)
    (hint : IntegrableOn (secondTail P Y) (Ioi (0 : ℝ)) volume) :
    Tendsto (G_mono P hY).stieltjesFunction atBot (𝓝 0) := by
  have h2 : Tendsto (fun x => G P Y (x + 1)) atBot (𝓝 0) :=
    (G_atBot P hY hint).comp (tendsto_atBot_add_const_right _ 1 tendsto_id)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (G_atBot P hY hint) h2
    (fun x => (stieltjes_bounds P hY x).1) (fun x => (stieltjes_bounds P hY x).2)

theorem stieltjes_atTop {Y : Ω → ℝ} (hY : Measurable Y)
    (hint : IntegrableOn (secondTail P Y) (Ioi (0 : ℝ)) volume) :
    Tendsto (G_mono P hY).stieltjesFunction atTop (𝓝 1) := by
  have h2 : Tendsto (fun x => G P Y (x + 1)) atTop (𝓝 1) :=
    (G_atTop P hY hint).comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (G_atTop P hY hint) h2
    (fun x => (stieltjes_bounds P hY x).1) (fun x => (stieltjes_bounds P hY x).2)

theorem law_isProb {Y : Ω → ℝ} (hY : Measurable Y)
    (hint : IntegrableOn (secondTail P Y) (Ioi (0 : ℝ)) volume) :
    IsProbabilityMeasure (law P hY) :=
  StieltjesFunction.isProbabilityMeasure _ (stieltjes_atBot P hY hint) (stieltjes_atTop P hY hint)

theorem stieltjes_eq_of_cont {Y : Ω → ℝ} (hY : Measurable Y) {x : ℝ}
    (hx : ContinuousAt (G P Y) x) : (G_mono P hY).stieltjesFunction x = G P Y x := by
  rw [Monotone.stieltjesFunction_eq]
  exact hx.continuousWithinAt.rightLim_eq

theorem leftLim_stieltjes_eq_of_cont {Y : Ω → ℝ} (hY : Measurable Y) {x : ℝ}
    (hx : ContinuousAt (G P Y) x) :
    Function.leftLim (G_mono P hY).stieltjesFunction x = G P Y x := by
  set F := (G_mono P hY).stieltjesFunction
  apply le_antisymm
  · rw [← stieltjes_eq_of_cont P hY hx]
    exact F.mono.leftLim_le le_rfl
  · have hlim : Tendsto (G P Y) (𝓝[<] x) (𝓝 (G P Y x)) := hx.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
    exact ((stieltjes_bounds P hY y).1).trans (F.mono.le_leftLim hy)

theorem law_Iic {Y : Ω → ℝ} (hY : Measurable Y)
    (hint : IntegrableOn (secondTail P Y) (Ioi (0 : ℝ)) volume) {x : ℝ}
    (hx : ContinuousAt (G P Y) x) : (law P hY (Iic x)).toReal = G P Y x := by
  unfold law
  rw [StieltjesFunction.measure_Iic _ (stieltjes_atBot P hY hint), sub_zero,
    stieltjes_eq_of_cont P hY hx, ENNReal.toReal_ofReal (G_nonneg P hY x)]

theorem law_Iio {Y : Ω → ℝ} (hY : Measurable Y)
    (hint : IntegrableOn (secondTail P Y) (Ioi (0 : ℝ)) volume) {x : ℝ}
    (hx : ContinuousAt (G P Y) x) : (law P hY (Iio x)).toReal = G P Y x := by
  unfold law
  rw [StieltjesFunction.measure_Iio _ (stieltjes_atBot P hY hint), sub_zero,
    leftLim_stieltjes_eq_of_cont P hY hx, ENNReal.toReal_ofReal (G_nonneg P hY x)]

theorem mass_lt {Y : Ω → ℝ} (hY : Measurable Y) {x : ℝ}
    (hx : ContinuousAt (G P Y) x) : P.mass {ω | Y ω < x} = G P Y x := by
  have hm : MeasurableSet {ω | Y ω < x} := measurableSet_lt hY measurable_const
  apply le_antisymm
  · exact mass_mono P hm (measurableSet_le hY measurable_const)
      (fun ω (h : Y ω < x) => (show Y ω ≤ x from h.le))
  · have hlim : Tendsto (G P Y) (𝓝[<] x) (𝓝 (G P Y x)) := hx.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
    exact mass_mono P (measurableSet_le hY measurable_const) hm
      (fun ω (h : Y ω ≤ y) => (show Y ω < x from lt_of_le_of_lt h hy))

end B

section C
variable {Ω : Type*} [MeasurableSpace Ω] (P : Charge Ω)

theorem ae_cont {Y : Ω → ℝ} (hY : Measurable Y) :
    ∀ᵐ t ∂(volume : Measure ℝ), ContinuousAt (G P Y) t ∧ ContinuousAt (G P Y) (-t) := by
  have hS := (G_mono P hY).countable_not_continuousAt
  have hS' : {t : ℝ | ¬ ContinuousAt (G P Y) (-t)}.Countable := by
    have : {t : ℝ | ¬ ContinuousAt (G P Y) (-t)} =
        Neg.neg ⁻¹' {x | ¬ ContinuousAt (G P Y) x} := rfl
    rw [this]
    exact hS.preimage neg_injective
  have h0 := (hS.union hS').measure_zero (volume : Measure ℝ)
  rw [ae_iff]
  refine measure_mono_null (fun t ht => ?_) h0
  simp only [mem_ofPred_eq, not_and_or] at ht
  rcases ht with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem law_Ioi_eq {Y : Ω → ℝ} (hY : Measurable Y)
    (hint : IntegrableOn (secondTail P Y) (Ioi (0 : ℝ)) volume) {t : ℝ}
    (ht : ContinuousAt (G P Y) t) :
    (law P hY (Ioi t)).toReal = P.mass {ω | t < Y ω} := by
  have := law_isProb P hY hint
  have h1 : (law P hY (Ioi t)).toReal = 1 - (law P hY (Iic t)).toReal := by
    rw [← compl_Iic]
    exact probReal_compl_eq_one_sub measurableSet_Iic
  have h2 : {ω | t < Y ω} = {ω | Y ω ≤ t}ᶜ := by
    ext ω; simp
  rw [h1, law_Iic P hY hint ht, h2, mass_compl P (measurableSet_le hY measurable_const)]
  rfl

theorem law_tail_eq {Y : Ω → ℝ} (hY : Measurable Y)
    (hint : IntegrableOn (secondTail P Y) (Ioi (0 : ℝ)) volume) {t : ℝ} (htp : 0 < t)
    (ht : ContinuousAt (G P Y) t) (ht' : ContinuousAt (G P Y) (-t)) :
    (law P hY {x | t < |x|}).toReal = P.mass {ω | t < |Y ω|} := by
  have := law_isProb P hY hint
  have hs : {x : ℝ | t < |x|} = Ioi t ∪ Iio (-t) := by
    ext x; simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  have hd : Disjoint (Ioi t) (Iio (-t)) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [mem_Ioi, mem_Iio] at h1 h2
    linarith
  have hP : {ω | t < |Y ω|} = {ω | t < Y ω} ∪ {ω | Y ω < -t} := by
    ext ω; simp only [mem_ofPred_eq, mem_union, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  have hPd : Disjoint {ω | t < Y ω} {ω | Y ω < -t} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [mem_ofPred_eq] at h1 h2
    linarith
  rw [hs, measure_union hd measurableSet_Iio, ENNReal.toReal_add (measure_ne_top _ _)
    (measure_ne_top _ _), law_Ioi_eq P hY hint ht, law_Iio P hY hint ht', hP,
    P.additive _ _ (measurableSet_lt measurable_const hY) (measurableSet_lt hY measurable_const) hPd,
    mass_lt P hY ht']

theorem law_sq {Y : Ω → ℝ} (hY : Measurable Y)
    (hint : IntegrableOn (secondTail P Y) (Ioi (0 : ℝ)) volume)
    (h1 : (∫ t in Ioi (0 : ℝ), secondTail P Y t) = 1) :
    ∫ x, x ^ 2 ∂(law P hY) = 1 := by
  have := law_isProb P hY hint
  have hL := lintegral_rpow_eq_lintegral_meas_lt_mul (law P hY) (f := fun x : ℝ => |x|)
    (Eventually.of_forall fun x => abs_nonneg x) (measurable_abs.aemeasurable)
    (p := 2) two_pos
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ secondTail P Y t := by
    intro t ht
    unfold secondTail
    have hmt : MeasurableSet {ω | t < |Y ω|} := measurableSet_lt measurable_const (by fun_prop)
    have := P.nonnegative _ hmt
    have ht' : (0 : ℝ) < t := ht
    positivity
  have hR : ENNReal.ofReal 2 * ∫⁻ t in Ioi (0 : ℝ), (law P hY) {a | t < |a|} *
      ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (secondTail P Y t) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [ae_cont P hY] with t ht htp
    have htp' : (0 : ℝ) < t := htp
    have e := law_tail_eq P hY hint htp' ht.1 ht.2
    have hm : (law P hY) {a | t < |a|} = ENNReal.ofReal (P.mass {ω | t < |Y ω|}) := by
      rw [← e, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hm]
    have hmt : MeasurableSet {ω | t < |Y ω|} := measurableSet_lt measurable_const (by fun_prop)
    have hpos := P.nonnegative _ hmt
    unfold secondTail
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, ← ENNReal.ofReal_mul hpos,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hI : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (secondTail P Y t) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hnn)), h1, ENNReal.ofReal_one]
  have hsq : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(law P hY) = 1 := by
    have : (fun x : ℝ => ENNReal.ofReal (x ^ 2)) = fun x => ENNReal.ofReal (|x| ^ (2 : ℝ)) := by
      funext x
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [this, hL, hR, hI]
  have hmeas : AEStronglyMeasurable (fun x : ℝ => x ^ 2) (law P hY) := by
    fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg x) hmeas, hsq]
  simp

theorem law_sq_integrable {Y : Ω → ℝ} (hY : Measurable Y)
    (hint : IntegrableOn (secondTail P Y) (Ioi (0 : ℝ)) volume)
    (h1 : (∫ t in Ioi (0 : ℝ), secondTail P Y t) = 1) :
    Integrable (fun x : ℝ => x ^ 2) (law P hY) := by
  by_contra h
  have := law_sq P hY hint h1
  rw [integral_undef h] at this
  norm_num at this

theorem law_mean {Y : Ω → ℝ} (hY : Measurable Y)
    (hint : IntegrableOn (secondTail P Y) (Ioi (0 : ℝ)) volume)
    (h1 : (∫ t in Ioi (0 : ℝ), secondTail P Y t) = 1) (h0 : mean P Y = 0) :
    ∫ x, x ∂(law P hY) = 0 := by
  have := law_isProb P hY hint
  have hsq := law_sq_integrable P hY hint h1
  have hx : Integrable (fun x : ℝ => x) (law P hY) := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hsq) (by fun_prop) ?_
    refine Eventually.of_forall fun x => ?_
    simp only [Real.norm_eq_abs, Pi.add_apply]
    nlinarith [abs_nonneg x, sq_abs x]
  have hsplit : ∫ x, x ∂(law P hY) =
      (∫ x, max x 0 ∂(law P hY)) - ∫ x, max (-x) 0 ∂(law P hY) := by
    rw [← integral_sub hx.pos_part hx.neg_part]
    congr 1
    funext x
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hpos : ∫ x, max x 0 ∂(law P hY) = ∫ t in Ioi (0 : ℝ), P.mass {ω | t < Y ω} := by
    rw [hx.pos_part.integral_eq_integral_meas_lt
      (Eventually.of_forall fun x => le_max_right x 0)]
    apply integral_congr_ae
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [ae_cont P hY] with t ht htp
    have htp' : (0 : ℝ) < t := htp
    have hs : {a : ℝ | t < max a 0} = Ioi t := by
      ext a; simp only [mem_ofPred_eq, mem_Ioi, lt_max_iff]
      constructor
      · rintro (h | h)
        · exact h
        · linarith
      · exact fun h => Or.inl h
    rw [hs, measureReal_def, law_Ioi_eq P hY hint ht.1]
  have hneg : ∫ x, max (-x) 0 ∂(law P hY) = ∫ t in Ioi (0 : ℝ), P.mass {ω | Y ω < -t} := by
    rw [hx.neg_part.integral_eq_integral_meas_lt
      (Eventually.of_forall fun x => le_max_right (-x) 0)]
    apply integral_congr_ae
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [ae_cont P hY] with t ht htp
    have htp' : (0 : ℝ) < t := htp
    have hs : {a : ℝ | t < max (-a) 0} = Iio (-t) := by
      ext a; simp only [mem_ofPred_eq, mem_Iio, lt_max_iff]
      constructor
      · rintro (h | h)
        · linarith
        · linarith
      · exact fun h => Or.inl (by linarith)
    rw [hs, measureReal_def, law_Iio P hY hint ht.2, mass_lt P hY ht.2]
  rw [hsplit, hpos, hneg]
  exact h0

end C


section D
variable {Ω : Type*} [MeasurableSpace Ω] (P : Charge Ω)

theorem cells_box_eq {α : Type*} (f : ℕ → α → ℝ) {N n : ℕ} (A : Fin N → Set ℝ)
    (y : Fin n → Fin N) :
    (⋂ k : Fin n, f k ⁻¹' A (y k)) =
      ⋂ i ∈ Finset.range n, f i ⁻¹' (if h : i < n then A (y ⟨i, h⟩) else Set.univ) := by
  ext ω
  simp only [Set.mem_iInter, Set.mem_preimage, Finset.mem_range]
  constructor
  · intro h i hi
    rw [dif_pos hi]
    exact h ⟨i, hi⟩
  · intro h k
    have := h k k.2
    rwa [dif_pos k.2] at this

theorem cells_box_disj {α : Type*} (f : ℕ → α → ℝ) {N n : ℕ} (A : Fin N → Set ℝ)
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (y y' : Fin n → Fin N) (hy : y ≠ y') :
    Disjoint (⋂ k : Fin n, f k ⁻¹' A (y k)) (⋂ k : Fin n, f k ⁻¹' A (y' k)) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hy
  rw [Set.disjoint_left]
  intro ω h1 h2
  rw [Set.mem_iInter] at h1 h2
  exact Set.disjoint_left.1 (hdisj hk) (h1 k) (h2 k)

theorem cells_eq (X : ℕ → Ω → ℝ) (hX : IsIID P X) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {N : ℕ} (A : Fin N → Set ℝ) (hA : ∀ j, MeasurableSet (A j))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcell : ∀ j, P.mass (X 0 ⁻¹' A j) = (μ (A j)).toReal)
    (n : ℕ) (p : (Fin n → Fin N) → Prop) [DecidablePred p] :
    P.mass (⋃ y ∈ Finset.univ.filter p, ⋂ k : Fin n, X k ⁻¹' A (y k)) =
      (Measure.infinitePi (fun _ : ℕ => μ)
        (⋃ y ∈ Finset.univ.filter p, ⋂ k : Fin n, (fun z : ℕ → ℝ => z k) ⁻¹' A (y k))).toReal := by
  classical
  set B : (Fin n → Fin N) → ℕ → Set ℝ :=
    fun y i => if h : i < n then A (y ⟨i, h⟩) else Set.univ with hBdef
  have hBm : ∀ y i, MeasurableSet (B y i) := by
    intro y i
    simp only [hBdef]
    split_ifs
    · exact hA _
    · exact MeasurableSet.univ
  have hB0 : ∀ y i, P.mass (X 0 ⁻¹' B y i) = (μ (B y i)).toReal := by
    intro y i
    simp only [hBdef]
    split_ifs
    · exact hcell _
    · simp [P.univ_mass]
  -- P side
  have hPbox : ∀ y : Fin n → Fin N, P.mass (⋂ k : Fin n, X k ⁻¹' A (y k)) =
      ∏ i ∈ Finset.range n, (μ (B y i)).toReal := by
    intro y
    rw [cells_box_eq X A y, hX.2.2 (Finset.range n) (B y) (fun i _ => hBm y i)]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [hX.2.1 i (B y i) (hBm y i), hB0]
  have hPm : ∀ y : Fin n → Fin N, MeasurableSet (⋂ k : Fin n, X k ⁻¹' A (y k)) :=
    fun y => MeasurableSet.iInter (fun k => (hX.1 k) (hA _))
  rw [mass_iUnion_finset P _ _ (fun y _ => hPm y)
    (fun y _ y' _ hy => cells_box_disj X A hdisj y y' hy)]
  -- measure side
  have hQm : ∀ y : Fin n → Fin N,
      MeasurableSet (⋂ k : Fin n, (fun z : ℕ → ℝ => z k) ⁻¹' A (y k)) :=
    fun y => MeasurableSet.iInter (fun k => (measurable_pi_apply (k : ℕ)) (hA _))
  rw [measure_biUnion_finset (fun y _ y' _ hy => cells_box_disj (fun i (z : ℕ → ℝ) => z i) A
    hdisj y y' hy) (fun y _ => hQm y)]
  rw [ENNReal.toReal_sum (fun y _ => measure_ne_top _ _)]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [hPbox y, cells_box_eq (fun i (z : ℕ → ℝ) => z i) A y]
  have hpi : (⋂ i ∈ Finset.range n, (fun z : ℕ → ℝ => z i) ⁻¹'
      (if h : i < n then A (y ⟨i, h⟩) else Set.univ)) =
      Set.pi (↑(Finset.range n)) (B y) := by
    ext z
    simp [Set.mem_pi, hBdef]
  rw [hpi, Measure.infinitePi_pi (fun _ : ℕ => μ) (fun i _ => hBm y i), ENNReal.toReal_prod]

end D

section E
variable {Ω : Type*} [MeasurableSpace Ω] (P : Charge Ω)

def cell (c : ℕ → ℝ) (M : ℕ) (j : Fin (M + 1)) : Set ℝ :=
  if j.val = 0 then Iic (c 0) ∪ Ioi (c M) else Ioc (c (j.val - 1)) (c j.val)

theorem cell_meas (c : ℕ → ℝ) (M : ℕ) (j : Fin (M + 1)) : MeasurableSet (cell c M j) := by
  unfold cell
  split_ifs
  · exact measurableSet_Iic.union measurableSet_Ioi
  · exact measurableSet_Ioc

theorem cell_disj_lt {c : ℕ → ℝ} {M : ℕ} (hc : Monotone c) (i j : Fin (M + 1))
    (h : i.val < j.val) : Disjoint (cell c M i) (cell c M j) := by
  rw [Set.disjoint_left]
  intro x hi hj
  have hj0 : j.val ≠ 0 := by omega
  have hjM : j.val ≤ M := by have := j.isLt; omega
  simp only [cell, if_neg hj0, Set.mem_Ioc] at hj
  obtain ⟨hj1, hj2⟩ := hj
  simp only [cell] at hi
  split_ifs at hi with hi0
  · rcases hi with h' | h'
    · have : c 0 ≤ c (j.val - 1) := hc (Nat.zero_le _)
      simp only [Set.mem_Iic] at h'
      linarith
    · have : c j.val ≤ c M := hc hjM
      simp only [Set.mem_Ioi] at h'
      linarith
  · obtain ⟨_, hi2⟩ := hi
    have : c i.val ≤ c (j.val - 1) := hc (by omega)
    linarith

theorem cell_disj {c : ℕ → ℝ} {M : ℕ} (hc : Monotone c) :
    Pairwise fun i j : Fin (M + 1) => Disjoint (cell c M i) (cell c M j) := by
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact cell_disj_lt hc i j h
  · exact (cell_disj_lt hc j i h).symm

theorem cell_cover {c : ℕ → ℝ} {M : ℕ} (hc : Monotone c) (x : ℝ) :
    ∃ j : Fin (M + 1), x ∈ cell c M j := by
  classical
  by_cases h : x ≤ c 0 ∨ c M < x
  · refine ⟨0, ?_⟩
    simp only [cell, Fin.val_zero, if_pos]
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr h
  · push Not at h
    obtain ⟨h1, h2⟩ := h
    have hex : ∃ i, x ≤ c i := ⟨M, h2⟩
    have hiM : Nat.find hex ≤ M := Nat.find_min' hex h2
    have hi0 : Nat.find hex ≠ 0 := by
      intro h0
      have := Nat.find_spec hex
      rw [h0] at this
      linarith
    have hprev : ¬ x ≤ c (Nat.find hex - 1) := Nat.find_min hex (by omega)
    refine ⟨⟨Nat.find hex, by omega⟩, ?_⟩
    simp only [cell, if_neg hi0, Set.mem_Ioc]
    exact ⟨lt_of_not_ge hprev, Nat.find_spec hex⟩

theorem cell_val {c : ℕ → ℝ} {M : ℕ} {g : ℝ} (hgap : ∀ i, c (i + 1) ≤ c i + g)
    {j : Fin (M + 1)} (hj : j.val ≠ 0) {x : ℝ} (hx : x ∈ cell c M j) :
    x ≤ c j.val ∧ c j.val ≤ x + g := by
  simp only [cell, if_neg hj, Set.mem_Ioc] at hx
  obtain ⟨m, hm⟩ : ∃ m, j.val = m + 1 := ⟨j.val - 1, by omega⟩
  rw [hm] at hx ⊢
  simp only [Nat.add_sub_cancel] at hx
  have := hgap m
  constructor <;> linarith [hx.1, hx.2]

theorem out_mass (X0 : Ω → ℝ) (hX0 : Measurable X0) {c : ℕ → ℝ} {M : ℕ} (hc : Monotone c) :
    P.mass (X0 ⁻¹' cell c M 0) =
      P.mass {ω | X0 ω ≤ c 0} + (1 - P.mass {ω | X0 ω ≤ c M}) := by
  have hset : X0 ⁻¹' cell c M 0 = {ω | X0 ω ≤ c 0} ∪ {ω | X0 ω ≤ c M}ᶜ := by
    ext ω
    simp [cell]
  have hA : MeasurableSet {ω | X0 ω ≤ c 0} := measurableSet_le hX0 measurable_const
  have hB : MeasurableSet {ω | X0 ω ≤ c M} := measurableSet_le hX0 measurable_const
  rw [hset, P.additive _ _ hA hB.compl, mass_compl P hB]
  rw [Set.disjoint_left]
  intro ω h1 h2
  simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le] at h1 h2
  have := hc (Nat.zero_le M)
  linarith

theorem cell_mass (X0 : Ω → ℝ) (hX0 : Measurable X0) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {c : ℕ → ℝ} {M : ℕ} (hc : Monotone c)
    (hIic : ∀ i, P.mass {ω | X0 ω ≤ c i} = (μ (Iic (c i))).toReal) (j : Fin (M + 1)) :
    P.mass (X0 ⁻¹' cell c M j) = (μ (cell c M j)).toReal := by
  by_cases hj : j.val = 0
  · have hj' : j = 0 := Fin.ext (by simpa using hj)
    subst hj'
    rw [out_mass P X0 hX0 hc, hIic, hIic]
    have hset : cell c M 0 = Iic (c 0) ∪ (Iic (c M))ᶜ := by
      simp [cell, compl_Iic]
    simp only [← measureReal_def]
    rw [hset, measureReal_union _ measurableSet_Iic.compl,
      measureReal_compl measurableSet_Iic, probReal_univ]
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [Set.mem_Iic, Set.mem_compl_iff, not_le] at h1 h2
    have := hc (Nat.zero_le M)
    linarith
  · obtain ⟨m, hm⟩ : ∃ m, j.val = m + 1 := ⟨j.val - 1, by omega⟩
    have hset : cell c M j = Ioc (c m) (c (m + 1)) := by
      simp [cell, hm]
    have hle : c m ≤ c (m + 1) := hc (Nat.le_succ m)
    rw [hset]
    have hP : P.mass {ω | X0 ω ≤ c (m + 1)} =
        P.mass {ω | X0 ω ≤ c m} + P.mass (X0 ⁻¹' Ioc (c m) (c (m + 1))) := by
      have : {ω | X0 ω ≤ c (m + 1)} = {ω | X0 ω ≤ c m} ∪ X0 ⁻¹' Ioc (c m) (c (m + 1)) := by
        change X0 ⁻¹' Iic _ = X0 ⁻¹' Iic _ ∪ _
        rw [← Iic_union_Ioc_eq_Iic hle, Set.preimage_union]
      rw [this]
      refine P.additive _ _ (measurableSet_le hX0 measurable_const)
        (hX0 measurableSet_Ioc) ?_
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioc] at h1 h2
      linarith [h2.1]
    have hμ : μ.real (Iic (c (m + 1))) = μ.real (Iic (c m)) + μ.real (Ioc (c m) (c (m + 1))) := by
      rw [← Iic_union_Ioc_eq_Iic hle]
      rw [measureReal_union _ measurableSet_Ioc]
      rw [Set.disjoint_left]
      intro x h1 h2
      simp only [Set.mem_Iic, Set.mem_Ioc] at h1 h2
      linarith [h2.1]
    have h1 := hIic m
    have h2 := hIic (m + 1)
    rw [← measureReal_def] at h1 h2 ⊢
    linarith

theorem exists_cont_pt {f : ℝ → ℝ} (hf : Monotone f) {u v : ℝ} (huv : u < v) :
    ∃ x, u < x ∧ x < v ∧ ContinuousAt f x := by
  by_contra hcon
  push Not at hcon
  have hsub : Ioo u v ⊆ {x | ¬ ContinuousAt f x} := fun x hx => hcon x hx.1 hx.2
  have h0 : volume {x | ¬ ContinuousAt f x} = 0 :=
    Set.Countable.measure_zero hf.countable_not_continuousAt volume
  have h1 := measure_mono (μ := volume) hsub
  rw [h0, Real.volume_Ioo] at h1
  have : (0 : ENNReal) < ENNReal.ofReal (v - u) := ENNReal.ofReal_pos.2 (by linarith)
  exact absurd h1 (not_le.2 this)

theorem core_upper (X : ℕ → Ω → ℝ) (hX : IsIID P X) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {c : ℕ → ℝ} {M : ℕ} (hc : Monotone c) {g : ℝ} (hgap : ∀ i, c (i + 1) ≤ c i + g)
    (hIic : ∀ i, P.mass {ω | X 0 ω ≤ c i} = (μ (Iic (c i))).toReal) (n : ℕ) (a : ℝ) :
    P.mass {ω | partialSum X n ω ≤ a} ≤
      (Measure.infinitePi (fun _ : ℕ => μ) {z | ∑ k ∈ Finset.range n, z k ≤ a + n * g}).toReal
        + n * P.mass (X 0 ⁻¹' cell c M 0) := by
  classical
  have hmX := hX.1
  let p : (Fin n → Fin (M + 1)) → Prop := fun y => (∀ k, y k ≠ 0) ∧ ∑ k, c (y k).val ≤ a + n * g
  let U := ⋃ y ∈ Finset.univ.filter p, ⋂ k : Fin n, X k ⁻¹' cell c M (y k)
  let V := ⋃ k ∈ (Finset.univ : Finset (Fin n)), X k ⁻¹' cell c M 0
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun y _ =>
    MeasurableSet.iInter fun k => hmX k (cell_meas c M (y k))
  have hVm : MeasurableSet V :=
    Finset.measurableSet_biUnion _ fun k _ => hmX k (cell_meas c M 0)
  have hSm : MeasurableSet {ω | partialSum X n ω ≤ a} := by
    refine measurableSet_le ?_ measurable_const
    unfold partialSum
    fun_prop
  have hsub : {ω | partialSum X n ω ≤ a} ⊆ U ∪ V := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    choose y hy using fun k : Fin n => cell_cover (M := M) hc (X k ω)
    by_cases h0 : ∃ k, y k = 0
    · obtain ⟨k, hk⟩ := h0
      right
      simp only [V, Set.mem_iUnion, Set.mem_preimage]
      exact ⟨k, Finset.mem_univ _, hk ▸ hy k⟩
    · push Not at h0
      left
      simp only [U, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨y, ⟨h0, ?_⟩, hy⟩
      have h1 : ∀ k, c (y k).val ≤ X k ω + g := fun k =>
        (cell_val hgap (fun h => h0 k (Fin.ext (by simpa using h))) (hy k)).2
      calc ∑ k, c (y k).val ≤ ∑ k : Fin n, (X k ω + g) := Finset.sum_le_sum fun k _ => h1 k
        _ = partialSum X n ω + n * g := by
          rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun k => X k ω) n]
          simp [partialSum]
        _ ≤ a + n * g := by linarith
  have hV : P.mass V ≤ ∑ k ∈ (Finset.univ : Finset (Fin n)), P.mass (X k ⁻¹' cell c M 0) :=
    mass_iUnion_finset_le P _ _ fun k _ => hmX k (cell_meas c M 0)
  have hVsum : ∑ k ∈ (Finset.univ : Finset (Fin n)), P.mass (X k ⁻¹' cell c M 0) =
      n * P.mass (X 0 ⁻¹' cell c M 0) := by
    rw [Finset.sum_congr rfl fun (k : Fin n) _ => hX.2.1 (k : ℕ) _ (cell_meas c M 0)]
    simp
  have hU : P.mass U = (Measure.infinitePi (fun _ : ℕ => μ) (⋃ y ∈ Finset.univ.filter p,
      ⋂ k : Fin n, (fun z : ℕ → ℝ => z k) ⁻¹' cell c M (y k))).toReal :=
    cells_eq P X hX μ (cell c M) (cell_meas c M) (cell_disj hc)
      (cell_mass P (X 0) (hmX 0) μ hc hIic) n p
  have hU' : (⋃ y ∈ Finset.univ.filter p, ⋂ k : Fin n, (fun z : ℕ → ℝ => z k) ⁻¹' cell c M (y k))
      ⊆ {z | ∑ k ∈ Finset.range n, z k ≤ a + n * g} := by
    intro z hz
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Finset.mem_filter,
      Finset.mem_univ, true_and] at hz
    obtain ⟨y, ⟨hy0, hys⟩, hyz⟩ := hz
    simp only [Set.mem_setOf_eq]
    rw [← Fin.sum_univ_eq_sum_range (fun k => z k) n]
    calc ∑ k : Fin n, z k ≤ ∑ k, c (y k).val := Finset.sum_le_sum fun k _ =>
          (cell_val hgap (fun h => hy0 k (Fin.ext (by simpa using h))) (hyz k)).1
      _ ≤ a + n * g := hys
  have hmono := ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (μ := Measure.infinitePi (fun _ : ℕ => μ)) hU')
  calc P.mass {ω | partialSum X n ω ≤ a} ≤ P.mass (U ∪ V) := mass_mono P hSm (hUm.union hVm) hsub
    _ ≤ P.mass U + P.mass V := mass_union_le P hUm hVm
    _ ≤ _ := by rw [hU]; linarith [hV, hVsum]

theorem core_lower (X : ℕ → Ω → ℝ) (hX : IsIID P X) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {c : ℕ → ℝ} {M : ℕ} (hc : Monotone c) {g : ℝ} (hgap : ∀ i, c (i + 1) ≤ c i + g)
    (hIic : ∀ i, P.mass {ω | X 0 ω ≤ c i} = (μ (Iic (c i))).toReal) (n : ℕ) (a : ℝ) :
    (Measure.infinitePi (fun _ : ℕ => μ) {z | ∑ k ∈ Finset.range n, z k ≤ a - n * g}).toReal
        - n * P.mass (X 0 ⁻¹' cell c M 0) ≤ P.mass {ω | partialSum X n ω ≤ a} := by
  classical
  have hmX := hX.1
  let Q := Measure.infinitePi (fun _ : ℕ => μ)
  let p : (Fin n → Fin (M + 1)) → Prop := fun y => (∀ k, y k ≠ 0) ∧ ∑ k, c (y k).val ≤ a
  let L := ⋃ y ∈ Finset.univ.filter p, ⋂ k : Fin n, X k ⁻¹' cell c M (y k)
  let L' := ⋃ y ∈ Finset.univ.filter p, ⋂ k : Fin n, (fun z : ℕ → ℝ => z k) ⁻¹' cell c M (y k)
  let V' := ⋃ k ∈ (Finset.univ : Finset (Fin n)), (fun z : ℕ → ℝ => z k) ⁻¹' cell c M 0
  have hLm : MeasurableSet L := Finset.measurableSet_biUnion _ fun y _ =>
    MeasurableSet.iInter fun k => hmX k (cell_meas c M (y k))
  have hSm : MeasurableSet {ω | partialSum X n ω ≤ a} := by
    refine measurableSet_le ?_ measurable_const
    unfold partialSum
    fun_prop
  have hLsub : L ⊆ {ω | partialSum X n ω ≤ a} := by
    intro ω hω
    simp only [L, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Finset.mem_filter,
      Finset.mem_univ, true_and] at hω
    obtain ⟨y, ⟨hy0, hys⟩, hyω⟩ := hω
    simp only [Set.mem_setOf_eq, partialSum]
    rw [← Fin.sum_univ_eq_sum_range (fun k => X k ω) n]
    calc ∑ k : Fin n, X k ω ≤ ∑ k, c (y k).val := Finset.sum_le_sum fun k _ =>
          (cell_val hgap (fun h => hy0 k (Fin.ext (by simpa using h))) (hyω k)).1
      _ ≤ a := hys
  have hL : P.mass L = (Q L').toReal :=
    cells_eq P X hX μ (cell c M) (cell_meas c M) (cell_disj hc)
      (cell_mass P (X 0) (hmX 0) μ hc hIic) n p
  have hsub' : {z : ℕ → ℝ | ∑ k ∈ Finset.range n, z k ≤ a - n * g} ⊆ L' ∪ V' := by
    intro z hz
    simp only [Set.mem_setOf_eq] at hz
    choose y hy using fun k : Fin n => cell_cover (M := M) hc (z k)
    by_cases h0 : ∃ k, y k = 0
    · obtain ⟨k, hk⟩ := h0
      right
      simp only [V', Set.mem_iUnion, Set.mem_preimage]
      exact ⟨k, Finset.mem_univ _, hk ▸ hy k⟩
    · push Not at h0
      left
      simp only [L', Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨y, ⟨h0, ?_⟩, hy⟩
      have h1 : ∀ k, c (y k).val ≤ z k + g := fun k =>
        (cell_val hgap (fun h => h0 k (Fin.ext (by simpa using h))) (hy k)).2
      calc ∑ k, c (y k).val ≤ ∑ k : Fin n, (z k + g) := Finset.sum_le_sum fun k _ => h1 k
        _ = ∑ k ∈ Finset.range n, z k + n * g := by
          rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun k => z k) n]
          simp
        _ ≤ a := by linarith
  have hV' : Q.real V' ≤ n * P.mass (X 0 ⁻¹' cell c M 0) := by
    refine (measureReal_biUnion_finset_le _ _).trans (le_of_eq ?_)
    have hk : ∀ k : Fin n, Q.real ((fun z : ℕ → ℝ => z k) ⁻¹' cell c M 0) =
        P.mass (X 0 ⁻¹' cell c M 0) := by
      intro k
      rw [cell_mass P (X 0) (hmX 0) μ hc hIic, measureReal_def]
      congr 1
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) (k : ℕ)).measure_preimage
        (cell_meas c M 0).nullMeasurableSet
    rw [Finset.sum_congr rfl fun k _ => hk k]
    simp
  have h1 : Q.real {z : ℕ → ℝ | ∑ k ∈ Finset.range n, z k ≤ a - n * g} ≤ Q.real L' + Q.real V' :=
    (measureReal_mono hsub').trans (measureReal_union_le _ _)
  have h2 : P.mass L ≤ P.mass {ω | partialSum X n ω ≤ a} := mass_mono P hLm hSm hLsub
  have h3 : Q.real L' = (Q L').toReal := rfl
  change Q.real _ - _ ≤ _
  linarith

theorem sandwich (X : ℕ → Ω → ℝ) (hX : IsIID P X) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hIic : ∀ c, ContinuousAt (G P (X 0)) c → P.mass {ω | X 0 ω ≤ c} = (μ (Iic c)).toReal)
    (hG0 : Tendsto (G P (X 0)) atBot (𝓝 0)) (hG1 : Tendsto (G P (X 0)) atTop (𝓝 1))
    (n : ℕ) (a δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    P.mass {ω | partialSum X n ω ≤ a} ≤
        (Measure.infinitePi (fun _ : ℕ => μ) {z | ∑ k ∈ Finset.range n, z k ≤ a + δ}).toReal + ε ∧
      (Measure.infinitePi (fun _ : ℕ => μ) {z | ∑ k ∈ Finset.range n, z k ≤ a - δ}).toReal - ε ≤
        P.mass {ω | partialSum X n ω ≤ a} := by
  have hmono := G_mono P (hX.1 0)
  obtain ⟨g, hg0, hng⟩ : ∃ g : ℝ, 0 < g ∧ n * g ≤ δ := by
    refine ⟨δ / (n + 1), by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨η, hη0, hnη⟩ : ∃ η : ℝ, 0 < η ∧ n * η ≤ ε := by
    refine ⟨ε / (n + 1), by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨B1, hB1⟩ := Filter.eventually_atBot.1
    (hG0.eventually (gt_mem_nhds (show (0 : ℝ) < η / 2 by positivity)))
  obtain ⟨B2, hB2⟩ := Filter.eventually_atTop.1
    (hG1.eventually (lt_mem_nhds (show 1 - η / 2 < (1 : ℝ) by linarith)))
  have hex : ∀ i : ℕ, ∃ x, (B1 - g / 2) + i * (g / 2) < x ∧ x < (B1 - g / 2) + (i + 1) * (g / 2)
      ∧ ContinuousAt (G P (X 0)) x :=
    fun i => exists_cont_pt hmono (by nlinarith)
  choose c hc1 hc2 hc3 using hex
  have hcmono : Monotone c := monotone_nat_of_le_succ fun i => by
    have := hc2 i
    have := hc1 (i + 1)
    push_cast at *
    linarith
  have hgap : ∀ i, c (i + 1) ≤ c i + g := fun i => by
    have := hc2 (i + 1)
    have := hc1 i
    push_cast at *
    linarith
  have hcM : B2 ≤ c ⌈(B2 - (B1 - g / 2)) / (g / 2)⌉₊ := by
    have h1 := hc1 ⌈(B2 - (B1 - g / 2)) / (g / 2)⌉₊
    have h2 : (B2 - (B1 - g / 2)) / (g / 2) ≤ (⌈(B2 - (B1 - g / 2)) / (g / 2)⌉₊ : ℝ) :=
      Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  have hc0 : c 0 ≤ B1 := by
    have := hc2 0
    push_cast at this
    linarith
  set M := ⌈(B2 - (B1 - g / 2)) / (g / 2)⌉₊ with hM
  have hIic' : ∀ i, P.mass {ω | X 0 ω ≤ c i} = (μ (Iic (c i))).toReal := fun i => hIic _ (hc3 i)
  have hout : P.mass (X 0 ⁻¹' cell c M 0) ≤ η := by
    rw [out_mass P (X 0) (hX.1 0) hcmono]
    have e1 : P.mass {ω | X 0 ω ≤ c 0} < η / 2 := hB1 _ hc0
    have e2 : 1 - η / 2 < P.mass {ω | X 0 ω ≤ c M} := hB2 _ hcM
    linarith
  have hu := core_upper P X hX μ (M := M) hcmono hgap hIic' n a
  have hl := core_lower P X hX μ (M := M) hcmono hgap hIic' n a
  have hnn : 0 ≤ P.mass (X 0 ⁻¹' cell c M 0) := P.nonnegative _ (hX.1 0 (cell_meas c M 0))
  have hm1 : (Measure.infinitePi (fun _ : ℕ => μ) {z | ∑ k ∈ Finset.range n, z k ≤ a + n * g}).toReal
      ≤ (Measure.infinitePi (fun _ : ℕ => μ) {z | ∑ k ∈ Finset.range n, z k ≤ a + δ}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun z hz => by
      simp only [Set.mem_setOf_eq] at hz ⊢; linarith)
  have hm2 : (Measure.infinitePi (fun _ : ℕ => μ) {z | ∑ k ∈ Finset.range n, z k ≤ a - δ}).toReal
      ≤ (Measure.infinitePi (fun _ : ℕ => μ) {z | ∑ k ∈ Finset.range n, z k ≤ a - n * g}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun z hz => by
      simp only [Set.mem_setOf_eq] at hz ⊢; linarith)
  have hm3 : (n : ℝ) * P.mass (X 0 ⁻¹' cell c M 0) ≤ ε :=
    (mul_le_mul_of_nonneg_left hout (Nat.cast_nonneg n)).trans hnη
  constructor <;> linarith
end E

section F

theorem gaussianDensity_eq (x : ℝ) : gaussianDensity x = gaussianPDFReal 0 1 x := by
  simp [gaussianDensity, gaussianPDFReal, div_eq_inv_mul]

theorem gaussianDensity_integrable : Integrable gaussianDensity := by
  have : gaussianDensity = gaussianPDFReal 0 1 := funext gaussianDensity_eq
  rw [this]; exact integrable_gaussianPDFReal 0 1

theorem gaussianCDF_eq (r : ℝ) : gaussianCDF r = (gaussianReal 0 1 (Iic r)).toReal := by
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal]
  · unfold gaussianCDF
    simp_rw [gaussianDensity_eq]
  · exact setIntegral_nonneg measurableSet_Iic (fun x _ => gaussianPDFReal_nonneg 0 1 x)

theorem gaussianCDF_continuous : Continuous gaussianCDF := by
  have hI : ∀ a, IntegrableOn gaussianDensity (Iic a) := fun a => gaussianDensity_integrable.integrableOn
  have key : gaussianCDF = fun x => gaussianCDF 0 + ∫ t in (0:ℝ)..x, gaussianDensity t := by
    funext x
    unfold gaussianCDF
    rw [← intervalIntegral.integral_Iic_sub_Iic (hI 0) (hI x)]
    ring
  rw [key]
  refine continuous_const.add ?_
  exact intervalIntegral.continuous_primitive
    (fun a b => gaussianDensity_integrable.intervalIntegrable) 0

theorem gaussianCDF_zero : gaussianCDF 0 = 1 / 2 := by
  have hns := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hsym : gaussianReal 0 1 (Iic 0) = gaussianReal 0 1 (Ici 0) := by
    have h := gaussianReal_map_neg (μ := (0:ℝ)) (v := 1)
    rw [neg_zero] at h
    conv_rhs => rw [← h]
    rw [Measure.map_apply (by fun_prop) measurableSet_Ici]
    congr 1
    ext x; simp
  have hsum : gaussianReal 0 1 (Iic 0) + gaussianReal 0 1 (Ici 0) = 1 := by
    have h1 : gaussianReal 0 1 (Iic 0) + gaussianReal 0 1 (Ioi 0) = 1 := by
      rw [← measure_union (Set.disjoint_left.2 (fun x hx hy => by simp at hx hy; linarith))
        measurableSet_Ioi, Iic_union_Ioi, measure_univ]
    rw [← h1, measure_congr Ioi_ae_eq_Ici.symm]
  rw [gaussianCDF_eq, hsym]
  rw [hsym] at hsum
  have hfin : gaussianReal 0 1 (Ici 0) ≠ ⊤ := measure_ne_top _ _
  have : (gaussianReal 0 1 (Ici 0)).toReal + (gaussianReal 0 1 (Ici 0)).toReal = 1 := by
    rw [← ENNReal.toReal_add hfin hfin, hsum]; simp
  linarith

theorem gaussianDensity_zero_ne : gaussianDensity 0 ≠ 1 / 2 := by
  intro h
  unfold gaussianDensity at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero] at h
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have h2 : Real.sqrt (2 * Real.pi) = 2 := by
    field_simp at h; linarith
  have h3 : (2 * Real.pi) = 4 := by
    have := Real.sq_sqrt (show (0:ℝ) ≤ 2 * Real.pi by positivity)
    rw [h2] at this; linarith
  have := Real.pi_gt_three
  linarith

theorem clt_Q (μ : Measure ℝ) [IsProbabilityMeasure μ] (h0 : ∫ x, x ∂μ = 0)
    (h1 : ∫ x, x ^ 2 ∂μ = 1) (r : ℝ) :
    Tendsto (fun n : ℕ => (Measure.infinitePi (fun _ : ℕ => μ)
      {z | (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, z k ≤ r}).toReal) atTop (𝓝 (gaussianCDF r)) := by
  set Q := Measure.infinitePi (fun _ : ℕ => μ) with hQ
  have hmp : ∀ i, MeasurePreserving (fun z : ℕ → ℝ => z i) Q μ :=
    fun i => measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i
  have hindep : iIndepFun (fun (i : ℕ) (z : ℕ → ℝ) => z i) Q :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => id) (fun _ => measurable_id)
  have hident : ∀ i, IdentDistrib (fun z : ℕ → ℝ => z i) (fun z : ℕ → ℝ => z 0) Q Q := fun i =>
    ⟨(hmp i).measurable.aemeasurable, (hmp 0).measurable.aemeasurable,
      by rw [(hmp i).map_eq, (hmp 0).map_eq]⟩
  have h0' : Q[fun z : ℕ → ℝ => z 0] = 0 := by
    rw [← h0, ← (hmp 0).map_eq, integral_map (hmp 0).measurable.aemeasurable
      (by fun_prop)]
  have h1' : Q[(fun z : ℕ → ℝ => z 0) ^ 2] = 1 := by
    rw [← h1, ← (hmp 0).map_eq, integral_map (hmp 0).measurable.aemeasurable
      (by fun_prop)]
    rfl
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := HasLaw.id
  have hT := (tendstoInDistribution_inv_sqrt_mul_sum hY h0' h1' hindep hident).tendsto
  have hfr : (gaussianReal 0 1).map id (frontier (Iic r)) = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [frontier_Iic, Measure.map_id]
    exact measure_singleton r
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hT hfr
  simp only [Measure.map_id] at hlim
  rw [gaussianCDF_eq]
  refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ?_
  refine hlim.congr fun n => ?_
  show Measure.map (fun ω : ℕ → ℝ => (√(n:ℝ))⁻¹ * ∑ k ∈ Finset.range n, ω k) Q (Iic r) = _
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
  rfl

end F

section G
variable {Ω : Type*} [MeasurableSpace Ω] (P : Charge Ω)

theorem set_div_eq (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    {ω | partialSum X n ω / Real.sqrt n ≤ r} = {ω | partialSum X n ω ≤ r * Real.sqrt n} := by
  have : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  ext ω; simp only [mem_ofPred_eq]; rw [div_le_iff₀ this]

theorem set_inv_eq {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    {z : ℕ → ℝ | (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, z k ≤ r} =
      {z | ∑ k ∈ Finset.range n, z k ≤ r * Real.sqrt n} := by
  have : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  ext z; simp only [mem_ofPred_eq]; rw [inv_mul_le_iff₀ this, mul_comm]

theorem part1 (X : ℕ → Ω → ℝ) (hX : IsIID P X)
    (hint : IntegrableOn (secondTail P (X 0)) (Ioi (0 : ℝ)) volume)
    (h1 : (∫ t in Ioi (0 : ℝ), secondTail P (X 0) t) = 1) (h0 : mean P (X 0) = 0) (r : ℝ) :
    Tendsto (fun n : ℕ => P.mass {ω | partialSum X n ω / Real.sqrt n ≤ r})
      atTop (𝓝 (gaussianCDF r)) := by
  have hY : Measurable (X 0) := hX.1 0
  have := law_isProb P hY hint
  set μ := law P hY with hμ
  have hIic : ∀ c, ContinuousAt (G P (X 0)) c →
      P.mass {ω | X 0 ω ≤ c} = (μ (Iic c)).toReal := fun c hc =>
    (law_Iic P hY hint hc).symm
  have hclt := clt_Q μ (law_mean P hY hint h1 h0) (law_sq P hY hint h1)
  rw [Metric.tendsto_atTop]
  intro η hη
  have hc := gaussianCDF_continuous.continuousAt (x := r)
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, hδc⟩ := hc (η / 3) (by linarith)
  have hp : dist (gaussianCDF (r + δ / 2)) (gaussianCDF r) < η / 3 :=
    hδc (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  have hm : dist (gaussianCDF (r - δ / 2)) (gaussianCDF r) < η / 3 :=
    hδc (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  have h2 := Metric.tendsto_atTop.1 (hclt (r + δ / 2)) (η / 3) (by linarith)
  have h3 := Metric.tendsto_atTop.1 (hclt (r - δ / 2)) (η / 3) (by linarith)
  obtain ⟨N2, hN2⟩ := h2
  obtain ⟨N3, hN3⟩ := h3
  refine ⟨max 1 (max N2 N3), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : N3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hdδ : 0 < δ / 2 * Real.sqrt n := by positivity
  obtain ⟨hup, hlo⟩ := sandwich P X hX μ hIic (G_atBot P hY hint) (G_atTop P hY hint) n
    (r * Real.sqrt n) (δ / 2 * Real.sqrt n) (η / 3) hdδ (by linarith)
  have e1 : {z : ℕ → ℝ | ∑ k ∈ Finset.range n, z k ≤ r * Real.sqrt n + δ / 2 * Real.sqrt n} =
      {z | (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, z k ≤ r + δ / 2} := by
    rw [set_inv_eq hn1, add_mul]
  have e2 : {z : ℕ → ℝ | ∑ k ∈ Finset.range n, z k ≤ r * Real.sqrt n - δ / 2 * Real.sqrt n} =
      {z | (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, z k ≤ r - δ / 2} := by
    rw [set_inv_eq hn1, sub_mul]
  rw [e1] at hup
  rw [e2] at hlo
  have a2 := hN2 n hn2
  have a3 := hN3 n hn3
  rw [Real.dist_eq] at a2 a3 hp hm ⊢
  rw [set_div_eq X hn1]
  rw [abs_lt] at a2 a3 hp hm ⊢
  constructor <;> linarith [a2.1, a2.2, a3.1, a3.2, hp.1, hp.2, hm.1, hm.2]

theorem part2 (X : ℕ → Ω → ℝ)
    (h : Tendsto (fun n : ℕ => P.mass {ω | partialSum X n ω / Real.sqrt n ≤ 0})
      atTop (𝓝 (gaussianCDF 0))) :
    ¬ (∀ r : ℝ, Tendsto
          (fun n : ℕ => P.mass {ω | Real.sqrt n * partialSum X n ω ≤ r})
          atTop (nhds (gaussianDensity r))) := by
  intro H
  have H0 := H 0
  have heq : (fun n : ℕ => P.mass {ω | Real.sqrt n * partialSum X n ω ≤ 0}) =ᶠ[atTop]
      (fun n : ℕ => P.mass {ω | partialSum X n ω / Real.sqrt n ≤ 0}) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    congr 1; ext ω; simp only [mem_ofPred_eq]
    rw [div_le_iff₀ hsq, zero_mul, mul_comm]
    constructor
    · intro h'; nlinarith
    · intro h'; nlinarith
  have := tendsto_nhds_unique (H0.congr' heq) h
  rw [gaussianCDF_zero] at this
  exact gaussianDensity_zero_ne this

end G

end OMA.Aux499646

theorem OMA.solution : type_of% @OMA.S_mo_499646.main := by
  intro Ω _ P X hX hint h1 h0
  exact ⟨OMA.Aux499646.part1 P X hX hint h1 h0,
    OMA.Aux499646.part2 P X (OMA.Aux499646.part1 P X hX hint h1 h0 0)⟩
