import OMAStatements.S_mo_509412
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
import Mathlib.Probability.Process.HittingTime

-- Problem: On a skew diffusion process
-- Upstream: formal-conjectures statements/mo-509412.lean:0 (declaration OMA.S_mo_509412.main)
-- Credit: @magician-blue

namespace OMA.S_mo_509412

open Filter MeasureTheory MeasurableSpace Set
open scoped NNReal ENNReal Topology MeasureTheory

variable {Ω : Type*} [m : MeasurableSpace Ω]

-- Optional sampling and annulus estimates from the w52 proof.
private lemma exists_rat_ne_zero {z : ℝ≥0 → ℝ} (hz : Continuous z)
    (hocc : (volume : Measure ℝ) {x | 0 ≤ x ∧ z x.toNNReal = 0} = 0)
    {s t : ℝ≥0} (hst : s < t) :
    ∃ q : ℚ, (s : ℝ) < (q : ℝ) ∧ (q : ℝ) < (t : ℝ) ∧ z (q : ℝ).toNNReal ≠ 0 := by
  let U := Ioo (s : ℝ) (t : ℝ) ∩ {x : ℝ | z x.toNNReal ≠ 0}
  have hopen : IsOpen U := isOpen_Ioo.inter
    (isOpen_ne_fun (hz.comp continuous_real_toNNReal) continuous_const)
  have hne : U.Nonempty := by
    by_contra h
    have hsub : Ioo (s : ℝ) (t : ℝ) ⊆ {x | 0 ≤ x ∧ z x.toNNReal = 0} := by
      intro x hx
      exact ⟨(NNReal.coe_nonneg s).trans hx.1.le, by
        by_contra hx0
        exact h ⟨x, hx, hx0⟩⟩
    have hz' := measure_mono_null hsub hocc
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hz'
    exact (not_le_of_gt (sub_pos.mpr (NNReal.coe_lt_coe.mpr hst))) hz'
  obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hopen hne
  exact ⟨q, hq.1.1, hq.1.2, hq.2⟩

private lemma isStoppingTime_add_const {F : Filtration ℝ≥0 m} {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0))) (t : ℝ≥0) :
    IsStoppingTime F (fun ω => ((σ ω + t : ℝ≥0) : WithTop ℝ≥0)) := by
  intro u
  by_cases htu : t ≤ u
  · have heq : {ω | ((σ ω + t : ℝ≥0) : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)} =
        {ω | (σ ω : WithTop ℝ≥0) ≤ ((u - t : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [mem_ofPred_eq, WithTop.coe_le_coe, le_tsub_iff_right htu]
    rw [heq]
    exact F.mono tsub_le_self _ (hσ (u - t))
  · have heq : {ω | ((σ ω + t : ℝ≥0) : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, WithTop.coe_le_coe, mem_empty_iff_false, iff_false]
      exact fun h => htu (le_add_left le_rfl |>.trans h)
    rw [heq]
    exact @MeasurableSet.empty Ω (F u)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-308084.lean
omit m in
private lemma continuous_stopped_path {E : Type*} [TopologicalSpace E] {X : ℝ≥0 → Ω → E}
    {ω : Ω} (hX : Continuous (fun t => X t ω)) (τ : Ω → WithTop ℝ≥0) :
    Continuous (fun t => stoppedProcess X τ t ω) := by
  cases hτ : τ ω with
  | top => exact hX.congr fun t => (stoppedProcess_eq_of_le (hτ ▸ le_top)).symm
  | coe u =>
    have he (t : ℝ≥0) : stoppedProcess X τ t ω = X (min t u) ω := by
      change X (min (t : WithTop ℝ≥0) (τ ω)).untopA ω = _
      rw [hτ, ← WithTop.coe_min]
      rfl
    rw [show (fun t => stoppedProcess X τ t ω) = fun t => X (min t u) ω from funext he]
    exact hX.comp (continuous_id.min (continuous_const (y := u)))

private def liftTime (T : Ω → ℝ≥0) : Ω → WithTop ℝ≥0 := fun ω => T ω

omit m in
private lemma stoppedValue_liftTime (X : Process Ω) (T : Ω → ℝ≥0) (ω : Ω) :
    stoppedValue X (liftTime T) ω = X (T ω) ω := rfl

omit m in
private lemma liftTime_min_const (T : Ω → ℝ≥0) (b : ℝ≥0) :
    liftTime (fun ω => min (T ω) b) = fun ω => min (liftTime T ω) (b : WithTop ℝ≥0) :=
  funext fun ω => WithTop.coe_min (T ω) b

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-308084.lean
private def mesh (n : ℕ) : ℝ≥0 := (n : ℝ≥0) + 1

private lemma mesh_pos (n : ℕ) : 0 < mesh n := by
  unfold mesh
  positivity

private noncomputable def up (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  (⌈t * mesh n⌉₊ : ℝ≥0) / mesh n

private lemma le_up (n : ℕ) (t : ℝ≥0) : t ≤ up n t :=
  (le_div_iff₀ (mesh_pos n)).2 (Nat.le_ceil _)

private lemma up_le_add_one (n : ℕ) (t : ℝ≥0) : up n t ≤ t + 1 := by
  apply (div_le_iff₀ (mesh_pos n)).2
  rw [add_mul, one_mul]
  have h := Nat.ceil_lt_add_one (a := t * mesh n) (zero_le)
  have hm : 1 ≤ mesh n := le_add_of_nonneg_left zero_le
  exact h.le.trans (add_le_add_right hm _)

set_option maxHeartbeats 800000 in
private lemma tendsto_up (t : ℝ≥0) : Tendsto (fun n => up n t) atTop (𝓝 t) := by
  have hm : Tendsto mesh atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    exact le_add_of_nonneg_right zero_le_one
  apply NNReal.tendsto_coe.1
  have hmr : Tendsto (fun n => (mesh n : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 hm
  have h := (tendsto_nat_ceil_mul_div_atTop (a := (t : ℝ)) t.2).comp hmr
  have ceil_real (a : ℝ≥0) : ⌈(a : ℝ)⌉₊ = ⌈a⌉₊ := by
    apply le_antisymm
    · exact Nat.ceil_le.2 (by exact_mod_cast Nat.le_ceil a)
    · exact Nat.ceil_le.2 (by exact_mod_cast Nat.le_ceil (a : ℝ))
  simpa only [up, Function.comp_def, NNReal.coe_div, NNReal.coe_natCast, ← NNReal.coe_mul,
    ceil_real] using h

private lemma up_stopping {F : Filtration ℝ≥0 m} {T : Ω → ℝ≥0}
    (hT : IsStoppingTime F (liftTime T)) (n : ℕ) :
    IsStoppingTime F (liftTime (fun ω => up n (T ω))) := by
  intro t
  let b : ℝ≥0 := (⌊t * mesh n⌋₊ : ℝ≥0) / mesh n
  have hb : b ≤ t := (div_le_iff₀ (mesh_pos n)).2 (Nat.floor_le zero_le)
  have heq : {ω | liftTime (fun ω => up n (T ω)) ω ≤ (t : WithTop ℝ≥0)} =
      {ω | liftTime T ω ≤ (b : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_ofPred_eq, liftTime, WithTop.coe_le_coe, up, b,
      div_le_iff₀ (mesh_pos n), le_div_iff₀ (mesh_pos n)]
    exact (Nat.le_floor_iff zero_le).symm.trans Nat.ceil_le
  rw [heq]
  exact F.mono hb _ (hT b)

omit m in
private lemma up_countable (T : Ω → ℝ≥0) (n : ℕ) :
    (range (liftTime (fun ω => up n (T ω)))).Countable := by
  let g : ℕ → WithTop ℝ≥0 := fun k => ↑((k : ℝ≥0) / mesh n)
  apply (countable_range g).mono
  rintro _ ⟨ω, rfl⟩
  exact ⟨⌈T ω * mesh n⌉₊, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-308084.lean
-- Path continuity is only required almost everywhere in the limiting argument.
set_option maxHeartbeats 1000000 in
private lemma sample_from_grids {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    {T : Ω → ℝ≥0} (hT : IsStoppingTime F (liftTime T))
    {G : Ω → ℝ} (hG : Integrable G P)
    (hcond : ∀ n : ℕ, (fun ω => Z (up n (T ω)) ω) =ᵐ[P]
      P[G | (up_stopping hT n).measurableSpace]) :
    Integrable (fun ω => Z (T ω) ω) P ∧
      ∀ (A : Set Ω), MeasurableSet[hT.measurableSpace] A →
        ∫ ω in A, Z (T ω) ω ∂P = ∫ ω in A, G ω ∂P := by
  let U (n : ℕ) : Ω → ℝ := fun ω => Z (up n (T ω)) ω
  have hui : UniformIntegrable U 1 P := by
    have h := hG.uniformIntegrable_condExp
      (fun n => (up_stopping hT n).measurableSpace_le)
    exact h.ae_eq (fun n => (hcond n).symm)
  have htend : ∀ᵐ ω ∂P, Tendsto (fun n => U n ω) atTop (𝓝 (Z (T ω) ω)) :=
    hcont.mono fun ω hω => hω.continuousAt.tendsto.comp (tendsto_up (T ω))
  have hi := hui.integrable_of_ae_tendsto htend
  refine ⟨hi, ?_⟩
  intro A hA
  have hL1 := tendsto_Lp_finite_of_tendsto_ae (p := 1) le_rfl (by simp) hui.1
    (memLp_one_iff_integrable.mpr hi) hui.2.1 htend
  have hL1A : Tendsto (fun n => eLpNorm (U n - (fun ω => Z (T ω) ω)) 1
      (P.restrict A)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1
      (fun _ => zero_le) (fun n => eLpNorm_mono_measure (U n - _) Measure.restrict_le_self)
  have hlim : Tendsto (fun n => ∫ ω in A, U n ω ∂P) atTop
      (𝓝 (∫ ω in A, Z (T ω) ω ∂P)) :=
    tendsto_integral_of_L1' _ (hi.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      (Eventually.of_forall fun n => ((hui.memLp n).integrable le_rfl).mono_measure
        Measure.restrict_le_self) hL1A
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => ?_)
  have hAn : MeasurableSet[(up_stopping hT n).measurableSpace] A :=
    hT.measurableSpace_mono (up_stopping hT n)
      (fun ω => WithTop.coe_le_coe.2 (le_up n (T ω))) _ hA
  rw [← setIntegral_condExp (up_stopping hT n).measurableSpace_le hG hAn]
  exact setIntegral_congr_ae ((up_stopping hT n).measurableSpace_le _ hAn)
    (by filter_upwards [hcond n] with ω hω _ using hω.symm)

private lemma sample_bounded {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : Martingale Z F P) (hcont : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    {T : Ω → ℝ≥0} (hT : IsStoppingTime F (liftTime T)) {b : ℝ≥0}
    (hb : ∀ ω, T ω ≤ b) :
    Integrable (fun ω => Z (T ω) ω) P ∧
      ∀ (A : Set Ω), MeasurableSet[hT.measurableSpace] A →
        ∫ ω in A, Z (T ω) ω ∂P = ∫ ω in A, Z (b + 1) ω ∂P := by
  apply sample_from_grids hcont hT (hZ.integrable (b + 1))
  intro n
  exact hZ.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (up_stopping hT n)
    (fun ω => WithTop.coe_le_coe.2 ((up_le_add_one n _).trans (add_le_add_left (hb ω) 1)))
    (up_countable T n)

private lemma sample_ordered {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : Martingale Z F P) (hcont : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    {S T : Ω → ℝ≥0} (hS : IsStoppingTime F (liftTime S))
    (hT : IsStoppingTime F (liftTime T)) (hST : S ≤ T) {b : ℝ≥0}
    (hb : ∀ ω, T ω ≤ b) {A : Set Ω}
    (hA : MeasurableSet[hS.measurableSpace] A) :
    ∫ ω in A, Z (S ω) ω ∂P = ∫ ω in A, Z (T ω) ω ∂P := by
  rw [(sample_bounded hZ hcont hS (fun ω => (hST ω).trans (hb ω))).2 A hA,
    (sample_bounded hZ hcont hT hb).2 A
      (hS.measurableSpace_mono hT (fun ω => WithTop.coe_le_coe.2 (hST ω)) _ hA)]

private lemma coe_untopA_of_le {v : WithTop ℝ≥0} {t : ℝ≥0} (hv : v ≤ t) :
    (v.untopA : WithTop ℝ≥0) = v := by
  lift v to ℝ≥0 using (ne_top_of_le_ne_top WithTop.coe_ne_top hv)
  rfl

omit m in
private noncomputable def cappedTime (τ : Ω → WithTop ℝ≥0) (b : ℝ≥0) : Ω → ℝ≥0 :=
  fun ω => (min (b : WithTop ℝ≥0) (τ ω)).untopA

omit m in
private lemma liftTime_cappedTime (τ : Ω → WithTop ℝ≥0) (b : ℝ≥0) :
    liftTime (cappedTime τ b) = fun ω => min (b : WithTop ℝ≥0) (τ ω) :=
  funext fun _ => coe_untopA_of_le (min_le_left _ _)

omit m in
private lemma cappedTime_le (τ : Ω → WithTop ℝ≥0) (b : ℝ≥0) (ω : Ω) :
    cappedTime τ b ω ≤ b := WithTop.untopA_le (min_le_left _ _)

private lemma isStoppingTime_cappedTime {F : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime F τ) (b : ℝ≥0) : IsStoppingTime F (liftTime (cappedTime τ b)) := by
  rw [liftTime_cappedTime]
  exact (isStoppingTime_const F b).min hτ

private lemma martingale_stopped {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {X : Process Ω} (hX : Martingale X F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hp : IsStronglyProgressive F X)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ) :
    Martingale (stoppedProcess X τ) F P := by
  let Y := stoppedProcess X τ
  have hsa : StronglyAdapted F Y := (hp.stoppedProcess hτ).stronglyAdapted
  have hi (b : ℝ≥0) : Integrable (Y b) P :=
    (sample_bounded hX hc (isStoppingTime_cappedTime hτ b) (cappedTime_le τ b)).1
  refine ⟨hsa, fun s t hst => ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) (fun E hE _ => ?_) (hsa s).aestronglyMeasurable
  let A := E ∩ {ω | (s : WithTop ℝ≥0) ≤ τ ω}
  have hC := isStoppingTime_const F s
  have hAs : MeasurableSet[(isStoppingTime_cappedTime hτ s).measurableSpace] A := by
    have hmem : MeasurableSet[hC.measurableSpace] E := by
      rw [IsStoppingTime.measurableSpace_const]
      exact hE
    have hA' := hC.measurableSet_inter_le hτ E hmem
    rw [(isStoppingTime_cappedTime hτ s).measurableSet, liftTime_cappedTime]
    exact ((hC.min hτ).measurableSet A).1 hA'
  have hEA : MeasurableSet E := F.le s _ hE
  have hle : cappedTime τ s ≤ cappedTime τ t := by
    intro ω
    rw [← WithTop.coe_le_coe]
    change liftTime (cappedTime τ s) ω ≤ liftTime (cappedTime τ t) ω
    rw [liftTime_cappedTime, liftTime_cappedTime]
    exact min_le_min (WithTop.coe_le_coe.mpr hst) le_rfl
  have hEq := sample_ordered hX hc (isStoppingTime_cappedTime hτ s)
    (isStoppingTime_cappedTime hτ t) hle (cappedTime_le τ t) hAs
  change ∫ ω in A, Y s ω ∂P = ∫ ω in A, Y t ω ∂P at hEq
  have hD : ∫ ω in E, (Y s ω - Y t ω) ∂P = 0 := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hEA inter_subset_left (s := A)]
    · rw [integral_sub (hi s).integrableOn (hi t).integrableOn, hEq, sub_self]
    · intro ω hω
      have hs' : τ ω ≤ (s : WithTop ℝ≥0) := le_of_not_ge (fun h => hω.2 ⟨hω.1, h⟩)
      have ht' := hs'.trans (WithTop.coe_le_coe.mpr hst)
      simp [Y, stoppedProcess_eq_of_ge hs', stoppedProcess_eq_of_ge ht']
  rw [integral_sub (hi s).integrableOn (hi t).integrableOn] at hD
  exact sub_eq_zero.mp hD

private lemma localMartingale_linear {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {X Y : Process Ω} (c d : ℝ)
    (hXp : IsStronglyProgressive F X) (hYp : IsStronglyProgressive F Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX : IsLocalMartingale P F X) (hY : IsLocalMartingale P F Y) :
    IsLocalMartingale P F (fun t ω => c * X t ω + d * Y t ω) := by
  obtain ⟨τ, hτ, hτLim, hMX⟩ := hX
  obtain ⟨υ, hυ, hυLim, hMY⟩ := hY
  let ρ (n : ℕ) (ω : Ω) := min (τ n ω) (υ n ω)
  refine ⟨ρ, fun n => (hτ n).min (hυ n), ?_, ?_⟩
  · filter_upwards [hτLim, hυLim] with ω hx hy
    exact ⟨fun i j hij => min_le_min (hx.1 hij) (hy.1 hij), fun t =>
      (hx.2 t).mp ((hy.2 t).mono fun _ hY hX => le_min hX hY)⟩
  · intro n
    have hx := martingale_stopped (hMX n).1 (hXc.mono fun _ hc => continuous_stopped_path hc (τ n))
      (hXp.stoppedProcess (hτ n)) (hυ n)
    have hy := martingale_stopped (hMY n).1 (hYc.mono fun _ hc => continuous_stopped_path hc (υ n))
      (hYp.stoppedProcess (hυ n)) (hτ n)
    rw [stoppedProcess_stoppedProcess'] at hx hy
    have hcomm : (fun ω => min (υ n ω) (τ n ω)) = ρ n := funext fun _ => min_comm _ _
    rw [hcomm] at hx
    change Martingale (stoppedProcess Y (ρ n)) F P at hy
    have h : Martingale (stoppedProcess (fun t ω => c * X t ω + d * Y t ω) (ρ n)) F P :=
      (hx.smul c).add (hy.smul d)
    exact ⟨h, h.integrable⟩

private lemma setIntegral_bounded_local_increment_on {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {X : Process Ω} (hX : IsLocalMartingale P F X)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    {S T : Ω → WithTop ℝ≥0} (hS : IsStoppingTime F S) (hT : IsStoppingTime F T)
    (hST : S ≤ T) {E : Set Ω} (hE : MeasurableSet[hS.measurableSpace] E)
    (hfin : ∀ᵐ ω ∂P.restrict E, T ω ≠ ⊤) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ᵐ ω ∂P.restrict E, ∀ u : WithTop ℝ≥0, S ω ≤ u → u ≤ T ω →
      ‖X u.untopA ω - X (S ω).untopA ω‖ ≤ C) :
    ∫ ω in E, (stoppedValue X T ω - stoppedValue X S ω) ∂P = 0 := by
  obtain ⟨τ, _, hloc, hm⟩ := hX
  let D (n : ℕ) (ω : Ω) :=
    stoppedProcess X (τ n) (cappedTime T n ω) ω - stoppedProcess X (τ n) (cappedTime S n ω) ω
  have hD (n : ℕ) (ω : Ω) :
      D n ω = X (min (min (↑(n : ℝ≥0) : WithTop ℝ≥0) (τ n ω)) (T ω)).untopA ω -
        X (min (min (↑(n : ℝ≥0) : WithTop ℝ≥0) (τ n ω)) (S ω)).untopA ω := by
    change X (min (liftTime (cappedTime T n) ω) (τ n ω)).untopA ω -
      X (min (liftTime (cappedTime S n) ω) (τ n ω)).untopA ω = _
    rw [liftTime_cappedTime, liftTime_cappedTime]
    rw [min_right_comm (↑(n : ℝ≥0) : WithTop ℝ≥0) (T ω) (τ n ω),
      min_right_comm (↑(n : ℝ≥0) : WithTop ℝ≥0) (S ω) (τ n ω)]
  have hEa : MeasurableSet E := hS.measurableSpace_le _ hE
  have hsamp (n : ℕ) : Integrable (D n) P ∧ ∫ ω in E, D n ω ∂P = 0 := by
    let b : ℝ≥0 := n
    let A := E ∩ {ω | S ω ≤ (b : WithTop ℝ≥0)}
    let Y := stoppedProcess X (τ n)
    have hcY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) :=
      hc.mono fun _ hω => continuous_stopped_path hω (τ n)
    have hs := isStoppingTime_cappedTime hS b
    have ht := isStoppingTime_cappedTime hT b
    have hiS := (sample_bounded (hm n).1 hcY hs (cappedTime_le S b)).1
    have hiT := (sample_bounded (hm n).1 hcY ht (cappedTime_le T b)).1
    refine ⟨hiT.sub hiS, ?_⟩
    have hA : MeasurableSet[hs.measurableSpace] A := by
      rw [hs.measurableSet, liftTime_cappedTime]
      simp only [min_comm (b : WithTop ℝ≥0)]
      exact ((hS.min_const b).measurableSet A).1
        (hS.measurableSet_inter_le (isStoppingTime_const F b) E hE)
    have hle : cappedTime S b ≤ cappedTime T b := by
      intro ω
      rw [← WithTop.coe_le_coe]
      change liftTime (cappedTime S b) ω ≤ liftTime (cappedTime T b) ω
      rw [liftTime_cappedTime, liftTime_cappedTime]
      exact min_le_min le_rfl (hST ω)
    have hEq := sample_ordered (hm n).1 hcY hs ht hle (cappedTime_le T b) hA
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hEa inter_subset_left (s := A)]
    · change ∫ ω in A, (Y (cappedTime T b ω) ω - Y (cappedTime S b ω) ω) ∂P = 0
      rw [integral_sub hiT.integrableOn hiS.integrableOn, hEq, sub_self]
    · intro ω hω
      have hbs : (b : WithTop ℝ≥0) ≤ S ω := le_of_not_ge (fun h => hω.2 ⟨hω.1, h⟩)
      rw [hD, min_eq_left ((min_le_left _ _).trans (hbs.trans (hST ω))),
        min_eq_left ((min_le_left _ _).trans hbs), sub_self]
  have hdom (n : ℕ) : ∀ᵐ ω ∂P.restrict E, ‖D n ω‖ ≤ C := by
    filter_upwards [hbd] with ω hω
    let b := min (↑(n : ℝ≥0) : WithTop ℝ≥0) (τ n ω)
    rw [hD]
    change ‖X (min b (T ω)).untopA ω - X (min b (S ω)).untopA ω‖ ≤ C
    by_cases hs : S ω ≤ b
    · rw [min_eq_right hs]
      exact hω _ (le_min hs (hST ω)) (min_le_right _ _)
    · have hs' := le_of_not_ge hs
      simpa [min_eq_left hs', min_eq_left (hs'.trans (hST ω))] using hC
  have hlim : ∀ᵐ ω ∂P.restrict E, Tendsto (fun n => D n ω) atTop
      (𝓝 (stoppedValue X T ω - stoppedValue X S ω)) := by
    filter_upwards [hfin, ae_restrict_of_ae hloc] with ω hf hl
    let t := (T ω).untopA
    have hco : (t : WithTop ℝ≥0) = T ω := by
      rw [show t = (T ω).untop hf from WithTop.untopA_eq_untop hf, WithTop.coe_untop]
    obtain ⟨k, hk⟩ := exists_nat_ge t
    have hkb : ∀ᶠ n : ℕ in atTop, T ω ≤ (↑(n : ℝ≥0) : WithTop ℝ≥0) :=
      eventually_atTop.mpr ⟨k, fun n hn => hco ▸ WithTop.coe_le_coe.mpr (hk.trans (Nat.cast_le.mpr hn))⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [hkb, hl.2 t] with n hn hτn
    have hTb : T ω ≤ min (↑(n : ℝ≥0) : WithTop ℝ≥0) (τ n ω) := le_min hn (hco ▸ hτn)
    rw [hD, min_eq_right hTb, min_eq_right ((hST ω).trans hTb)]
    rfl
  have htend := tendsto_integral_of_dominated_convergence (μ := P.restrict E) (fun _ => C)
    (fun n => (hsamp n).1.integrableOn.aestronglyMeasurable) (integrable_const C)
    hdom hlim
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr fun n => (hsamp n).2.symm)

private lemma setIntegral_bounded_local_increment {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {X : Process Ω} (hX : IsLocalMartingale P F X)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    {S T : Ω → WithTop ℝ≥0} (hS : IsStoppingTime F S) (hT : IsStoppingTime F T)
    (hST : S ≤ T) (hfin : ∀ᵐ ω ∂P, T ω ≠ ⊤)
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ᵐ ω ∂P, ∀ u : WithTop ℝ≥0, S ω ≤ u → u ≤ T ω →
      ‖X u.untopA ω - X (S ω).untopA ω‖ ≤ C)
    {E : Set Ω} (hE : MeasurableSet[hS.measurableSpace] E) :
    ∫ ω in E, (stoppedValue X T ω - stoppedValue X S ω) ∂P = 0 :=
  setIntegral_bounded_local_increment_on hX hc hS hT hST hE
    (ae_restrict_of_ae hfin) hC (ae_restrict_of_ae hbd)

private lemma localTime_increase {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Z L : Process Ω}
    (hZ : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hL : ∀ᵐ ω ∂P, Continuous (fun t => L t ω) ∧ Monotone (fun t => L t ω))
    (hocc : ∀ᵐ ω ∂P, (volume : Measure ℝ) {x | 0 ≤ x ∧ Z x.toNNReal ω = 0} = 0)
    (hM : IsLocalMartingale P F (fun t ω => |Z t ω| - |Z 0 ω| - L t ω))
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime F (liftTime σ))
    (hzero : ∀ᵐ ω ∂P, Z (σ ω) ω = 0) {d : ℝ≥0} (hd : 0 < d) :
    0 < P {ω | L (σ ω) ω < L (σ ω + d) ω} := by
  let M : Process Ω := fun t ω => |Z t ω| - |Z 0 ω| - L t ω
  obtain ⟨τ, _, hloc, hmart⟩ := hM
  change ∀ n, Martingale (stoppedProcess M (τ n)) F P ∧
    ∀ t, Integrable (stoppedProcess M (τ n) t) P at hmart
  have hcM : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := by
    filter_upwards [hZ, hL] with ω hz hl
    exact (hz.abs.sub continuous_const).sub hl.1
  by_contra hpos
  have hflat : ∀ᵐ ω ∂P, ∀ v ∈ Icc (σ ω) (σ ω + d), L v ω = L (σ ω) ω := by
    have hn : ∀ᵐ ω ∂P, ¬ L (σ ω) ω < L (σ ω + d) ω :=
      ae_iff.mpr (by simpa only [not_not] using nonpos_iff_eq_zero.mp (not_lt.mp hpos))
    filter_upwards [hn, hL] with ω hn hl v hv
    exact le_antisymm ((hl.2 hv.2).trans (not_lt.mp hn)) (hl.2 hv.1)
  have heq (n : ℕ) (b : ℝ≥0) : ∀ᵐ ω ∂P,
      stoppedProcess M (τ n) (min (σ ω + d) b) ω =
        stoppedProcess M (τ n) (min (σ ω) b) ω := by
    let U : Ω → ℝ≥0 := fun ω => min (σ ω) b
    let V : Ω → ℝ≥0 := fun ω => min (σ ω + d) b
    let N := stoppedProcess M (τ n)
    have hU : IsStoppingTime F (liftTime U) := by
      change IsStoppingTime F (liftTime (fun ω => min (σ ω) b))
      rw [liftTime_min_const]
      exact hσ.min_const b
    have hV : IsStoppingTime F (liftTime V) := by
      change IsStoppingTime F (liftTime (fun ω => min (σ ω + d) b))
      rw [liftTime_min_const]
      exact (isStoppingTime_add_const hσ d).min_const b
    have huv : U ≤ V := fun _ => min_le_min le_self_add le_rfl
    have hcN : ∀ᵐ ω ∂P, Continuous (fun t => N t ω) :=
      hcM.mono fun _ hω => continuous_stopped_path hω (τ n)
    have hiU := (sample_bounded (hmart n).1 hcN hU (b := b) (fun _ => min_le_right _ _)).1
    have hiV := (sample_bounded (hmart n).1 hcN hV (b := b) (fun _ => min_le_right _ _)).1
    have hint := sample_ordered (hmart n).1 hcN hU hV huv (b := b)
      (fun _ => min_le_right _ _) (A := univ) MeasurableSet.univ
    rw [Measure.restrict_univ] at hint
    have hnonneg : 0 ≤ᵐ[P] (fun ω => N (V ω) ω - N (U ω) ω) := by
      filter_upwards [hzero, hflat] with ω hz0 hf
      change 0 ≤ N (V ω) ω - N (U ω) ω
      by_cases hb : b ≤ σ ω
      · have hb' : b ≤ σ ω + d := hb.trans le_self_add
        simp [U, V, min_eq_right hb, min_eq_right hb']
      have hu : U ω = σ ω := min_eq_left (le_of_not_ge hb)
      have hv : σ ω ≤ V ω := hu ▸ huv ω
      by_cases hτs : τ n ω ≤ (σ ω : WithTop ℝ≥0)
      · have hτv := hτs.trans (WithTop.coe_le_coe.mpr hv)
        simp only [N, hu, stoppedProcess_eq_of_ge hτs, stoppedProcess_eq_of_ge hτv, sub_self, le_rfl]
      let w := min (V ω : WithTop ℝ≥0) (τ n ω)
      have hw : (w.untopA : WithTop ℝ≥0) = w := coe_untopA_of_le (min_le_left _ _)
      have hws : σ ω ≤ w.untopA := by
        rw [← WithTop.coe_le_coe, hw]
        exact le_min (WithTop.coe_le_coe.mpr hv) (le_of_not_ge hτs)
      have hwd : w.untopA ≤ σ ω + d :=
        (WithTop.untopA_le (min_le_left _ _)).trans (min_le_left _ _)
      change 0 ≤ M w.untopA ω - stoppedProcess M (τ n) (U ω) ω
      rw [hu, stoppedProcess_eq_of_le (le_of_not_ge hτs)]
      simp [M, hz0, hf _ ⟨hws, hwd⟩, abs_nonneg]
    have hIntZero : ∫ ω, (N (V ω) ω - N (U ω) ω) ∂P = 0 := by
      rw [integral_sub hiV hiU, hint, sub_self]
    have hEq := (integral_eq_zero_iff_of_nonneg_ae hnonneg (hiV.sub hiU)).1 hIntZero
    exact hEq.mono fun ω hω => sub_eq_zero.mp hω
  have hq : ∀ᵐ ω ∂P, ∀ (q : ℚ) (n : ℕ),
      stoppedProcess M (τ n) (min (σ ω + d) (q : ℝ).toNNReal) ω =
        stoppedProcess M (τ n) (min (σ ω) (q : ℝ).toNNReal) ω :=
    ae_all_iff.mpr fun q => ae_all_iff.mpr fun n => heq n (q : ℝ).toNNReal
  have hfalse : ∀ᵐ ω ∂P, False := by
    filter_upwards [hZ, hocc, hloc, hflat, hzero, hq] with ω hz ho ht hf hz0 hq
    obtain ⟨q, hqs, hqd, hq0⟩ := exists_rat_ne_zero hz ho (lt_add_of_pos_right _ hd)
    let b := (q : ℝ).toNNReal
    have hb : (b : ℝ) = (q : ℝ) := Real.coe_toNNReal _ ((NNReal.coe_nonneg (σ ω)).trans hqs.le)
    have hbs : σ ω ≤ b := NNReal.coe_le_coe.mp (by simpa only [hb] using hqs.le)
    have hbd : b ≤ σ ω + d := NNReal.coe_le_coe.mp (by simpa only [hb] using hqd.le)
    obtain ⟨n, hn⟩ := (ht.2 b).exists
    have hns : (σ ω : WithTop ℝ≥0) ≤ τ n ω := (WithTop.coe_le_coe.mpr hbs).trans hn
    have he := hq q n
    change stoppedProcess M (τ n) (min (σ ω + d) b) ω =
      stoppedProcess M (τ n) (min (σ ω) b) ω at he
    rw [min_eq_right hbd, min_eq_left hbs, stoppedProcess_eq_of_le hn,
      stoppedProcess_eq_of_le hns] at he
    apply hq0
    have habs : |Z b ω| = 0 := by
      dsimp only [M] at he
      rw [hz0, abs_zero, hf b ⟨hbs, hbd⟩] at he
      linarith
    exact abs_eq_zero.mp habs
  exact IsProbabilityMeasure.ne_zero P (by simpa using hfalse)

private def skewScale (p x : ℝ) : ℝ := x + (1 - 2 * p) * |x|

private lemma firstExit_unique {z : ℝ≥0 → ℝ} {s v w : ℝ≥0} {r : ℝ}
    (hv : FirstExit z s v r) (hw : FirstExit z s w r) : v = w := by
  have hle {t u : ℝ≥0} (ht : FirstExit z s t r) (hu : FirstExit z s u r) : t ≤ u := by
    by_contra! h
    exact (ht.2.2 u ⟨hu.1, h⟩).ne hu.2.1
  exact le_antisymm (hle hv hw) (hle hw hv)

private lemma exit_probability_of_integral {P : Measure Ω} [IsFiniteMeasure P]
    {Z : Process Ω} {σ : Ω → ℝ≥0} {T : Ω → WithTop ℝ≥0} {p r : ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) {E : Set Ω}
    (hZT : Measurable (stoppedValue Z T))
    (hfirst : ∀ᵐ ω ∂P, ∃ t : ℝ≥0, T ω = ↑t ∧ FirstExit (fun v => Z v ω) (σ ω) t r)
    (hI : ∫ ω in E, skewScale p (stoppedValue Z T ω) ∂P = 0) :
    P (E ∩ {ω | ∃ t, FirstExit (fun v => Z v ω) (σ ω) t r ∧ Z t ω = r}) =
      ENNReal.ofReal p * P E := by
  let A : Set Ω := {ω | stoppedValue Z T ω = r}
  have hA : MeasurableSet A := measurableSet_eq_fun hZT measurable_const
  have hpoint : (fun ω => skewScale p (stoppedValue Z T ω)) =ᵐ[P]
      (fun ω => (2 * r) * (A.indicator (1 : Ω → ℝ) ω - p)) := by
    filter_upwards [hfirst] with ω hω
    obtain ⟨t, ht, hex⟩ := hω
    have hval : stoppedValue Z T ω = Z t ω := by rw [stoppedValue, ht]; rfl
    have hsign := eq_or_eq_neg_of_abs_eq (show |Z t ω| = r from hex.2.1)
    rcases hsign with h | h
    · have hm : ω ∈ A := hval.trans h
      rw [hval, h, indicator_of_mem hm]
      simp only [Pi.one_apply, skewScale, abs_of_pos hr]
      ring
    · have hm : ω ∉ A := by
        change stoppedValue Z T ω ≠ r
        rw [hval, h]
        linarith
      rw [hval, h, indicator_of_notMem hm]
      simp only [skewScale, abs_neg, abs_of_pos hr]
      ring
  rw [integral_congr_ae (ae_restrict_of_ae hpoint), integral_const_mul] at hI
  have hi : Integrable (A.indicator (1 : Ω → ℝ)) (P.restrict E) :=
    (integrable_const (1 : ℝ)).indicator hA
  rw [integral_sub hi (integrable_const p), integral_indicator_one hA,
    integral_const, measureReal_restrict_apply hA, measureReal_restrict_apply_univ,
    smul_eq_mul, mul_eq_zero] at hI
  have hreal : (P (E ∩ A)).toReal = p * (P E).toReal := by
    have hzero := hI.resolve_left (by positivity)
    simpa [Measure.real, inter_comm E A, mul_comm p] using sub_eq_zero.mp hzero
  let B : Set Ω := {ω | ∃ t, FirstExit (fun v => Z v ω) (σ ω) t r ∧ Z t ω = r}
  have hraw : (E ∩ B : Set Ω) =ᵐ[P] (E ∩ A : Set Ω) := by
    filter_upwards [hfirst] with ω hω
    obtain ⟨t, ht, hex⟩ := hω
    have hval : stoppedValue Z T ω = Z t ω := by rw [stoppedValue, ht]; rfl
    apply propext
    change (ω ∈ E ∧ ∃ u, FirstExit (fun v => Z v ω) (σ ω) u r ∧ Z u ω = r) ↔
      (ω ∈ E ∧ stoppedValue Z T ω = r)
    rw [hval]
    refine and_congr_right fun _ => ⟨?_, fun hz => ⟨t, hex, hz⟩⟩
    rintro ⟨u, hu, hz⟩
    exact (firstExit_unique hu hex) ▸ hz
  change P (E ∩ B) = _
  rw [measure_congr hraw]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp]

private lemma exit_probability {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {Z L : Process Ω} {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r)
    (hZ : StronglyAdapted F Z) (hL : StronglyAdapted F L)
    (hcZ : ∀ ω, Continuous (fun t => Z t ω)) (hcL : ∀ ω, Continuous (fun t => L t ω))
    (hM : IsLocalMartingale P F (fun t ω => Z t ω - Z 0 ω - (2 * p - 1) * L t ω))
    (hN : IsLocalMartingale P F (fun t ω => |Z t ω| - |Z 0 ω| - L t ω))
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime F (liftTime σ))
    (h0 : ∀ᵐ ω ∂P, Z (σ ω) ω = 0)
    {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime F T) (hσT : liftTime σ ≤ T)
    (hfirst : ∀ᵐ ω ∂P, ∃ t : ℝ≥0, T ω = ↑t ∧ FirstExit (fun v => Z v ω) (σ ω) t r)
    {E : Set Ω} (hE : MeasurableSet[hσ.measurableSpace] E) :
    P (E ∩ {ω | ∃ t, FirstExit (fun v => Z v ω) (σ ω) t r ∧ Z t ω = r}) =
      ENNReal.ofReal p * P E := by
  let M : Process Ω := fun t ω => Z t ω - Z 0 ω - (2 * p - 1) * L t ω
  let N : Process Ω := fun t ω => |Z t ω| - |Z 0 ω| - L t ω
  let W : Process Ω := fun t ω => 1 * M t ω + (1 - 2 * p) * N t ω
  have hcM (ω : Ω) : Continuous (fun t => M t ω) :=
    ((hcZ ω).sub continuous_const).sub (continuous_const.mul (hcL ω))
  have hcN (ω : Ω) : Continuous (fun t => N t ω) :=
    ((hcZ ω).abs.sub continuous_const).sub (hcL ω)
  have hsM : StronglyAdapted F M := fun t =>
    ((hZ t).sub ((hZ 0).mono (F.mono (show 0 ≤ t from zero_le)))).sub
      (stronglyMeasurable_const.mul (hL t))
  have hsN : StronglyAdapted F N := by
    intro t
    change StronglyMeasurable[F t] (((fun ω => |Z t ω|) - (fun ω => |Z 0 ω|)) - L t)
    simpa only [Real.norm_eq_abs] using
      (((hZ t).norm.sub ((hZ 0).mono (F.mono (show 0 ≤ t from zero_le))).norm).sub (hL t))
  have hW : IsLocalMartingale P F W := localMartingale_linear 1 (1 - 2 * p)
    (hsM.isStronglyProgressive_of_continuous hcM) (hsN.isStronglyProgressive_of_continuous hcN)
    (ae_of_all _ hcM) (ae_of_all _ hcN) hM hN
  have hcW : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) := ae_of_all _ fun ω =>
    (continuous_const.mul (hcM ω)).add (continuous_const.mul (hcN ω))
  have hscale (u v : ℝ≥0) (ω : Ω) :
      W u ω - W v ω = skewScale p (Z u ω) - skewScale p (Z v ω) := by
    dsimp [W, N, M, skewScale]
    ring
  have hfin : ∀ᵐ ω ∂P, T ω ≠ ⊤ := hfirst.mono fun _ ⟨_, ht, _⟩ => ht ▸ WithTop.coe_ne_top
  have hbd : ∀ᵐ ω ∂P, ∀ u : WithTop ℝ≥0, liftTime σ ω ≤ u → u ≤ T ω →
      ‖W u.untopA ω - W (liftTime σ ω).untopA ω‖ ≤ (1 + |1 - 2 * p|) * r := by
    filter_upwards [hfirst, h0] with ω hω hz u hu hut
    obtain ⟨t, ht, hex⟩ := hω
    rw [ht] at hut
    lift u to ℝ≥0 using (ne_top_of_le_ne_top WithTop.coe_ne_top hut)
    have hs : σ ω ≤ u := WithTop.coe_le_coe.mp hu
    have hu' : u ≤ t := WithTop.coe_le_coe.mp hut
    have habs : |Z u ω| ≤ r := by
      rcases hu'.eq_or_lt with rfl | hlt
      · exact hex.2.1.le
      · exact (hex.2.2 _ ⟨hs, hlt⟩).le
    change ‖W u ω - W (σ ω) ω‖ ≤ _
    rw [hscale, hz]
    simp only [skewScale, abs_zero, mul_zero, add_zero, sub_zero, Real.norm_eq_abs]
    calc
      abs (Z u ω + (1 - 2 * p) * |Z u ω|) ≤ |Z u ω| + |1 - 2 * p| * |Z u ω| := by
        simpa only [abs_mul, abs_abs] using abs_add_le (Z u ω) ((1 - 2 * p) * |Z u ω|)
      _ ≤ r + |1 - 2 * p| * r := add_le_add habs (mul_le_mul_of_nonneg_left habs (abs_nonneg _))
      _ = (1 + |1 - 2 * p|) * r := by ring
  have hC : 0 ≤ (1 + |1 - 2 * p|) * r := by positivity
  have hI := setIntegral_bounded_local_increment hW hcW hσ hT hσT hfin hC hbd hE
  have hzT := (measurable_stoppedValue (hZ.isStronglyProgressive_of_continuous hcZ) hT).mono
    hT.measurableSpace_le le_rfl
  apply exit_probability_of_integral hp hr hzT hfirst
  rw [← hI]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h0] with ω hz
  change skewScale p (Z (T ω).untopA ω) = W (T ω).untopA ω - W (σ ω) ω
  rw [hscale, hz]
  simp [skewScale]

private lemma setIntegral_mul_eq_zero_of_setIntegral_eq_zero {P : Measure Ω} [IsFiniteMeasure P]
    {m' : MeasurableSpace Ω} (hm' : m' ≤ m) {f g : Ω → ℝ}
    (hf : StronglyMeasurable[m'] f) (hg : Integrable g P) (hfg : Integrable (f * g) P)
    (hI : ∀ E, MeasurableSet[m'] E → ∫ ω in E, g ω ∂P = 0)
    {E : Set Ω} (hE : MeasurableSet[m'] E) : ∫ ω in E, (f * g) ω ∂P = 0 := by
  have hg0 : P[g | m'] =ᵐ[P] 0 := by
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hm' hg
      (fun _ _ _ => (integrable_const (0 : ℝ)).integrableOn) (fun A hA _ => ?_)
      stronglyMeasurable_const.aestronglyMeasurable
    simp only [Pi.zero_apply, integral_zero, hI A hA]
  have hfg0 : P[f * g | m'] =ᵐ[P] 0 :=
    (condExp_mul_of_stronglyMeasurable_left hf hfg hg).trans (by
      filter_upwards [hg0] with ω hω
      simp only [Pi.mul_apply, hω, Pi.zero_apply, mul_zero])
  rw [← setIntegral_condExp hm' hfg hE, integral_congr_ae (ae_restrict_of_ae hfg0)]
  simp only [Pi.zero_apply, integral_zero]

private lemma setIntegral_sq_increment_eq_bracket {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {M A : Process Ω}
    (hpM : IsStronglyProgressive F M) (hpA : IsStronglyProgressive F A)
    (hcM : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hcA : ∀ᵐ ω ∂P, Continuous (fun t => A t ω))
    (hM : IsLocalMartingale P F M)
    (hQ : IsLocalMartingale P F (fun t ω => M t ω ^ 2 - A t ω))
    {S T : Ω → WithTop ℝ≥0} (hS : IsStoppingTime F S) (hT : IsStoppingTime F T)
    (hST : S ≤ T) (hfin : ∀ᵐ ω ∂P, T ω ≠ ⊤)
    {K J : ℝ} (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hb : ∀ᵐ ω ∂P, ∀ u : WithTop ℝ≥0, S ω ≤ u → u ≤ T ω →
      ‖M u.untopA ω‖ ≤ K ∧ ‖A u.untopA ω‖ ≤ J)
    {E : Set Ω} (hE : MeasurableSet[hS.measurableSpace] E) :
    (∫ ω in E, (stoppedValue M T ω - stoppedValue M S ω) ^ 2 ∂P) =
      ∫ ω in E, (stoppedValue A T ω - stoppedValue A S ω) ∂P := by
  let Q : Process Ω := fun t ω => M t ω ^ 2 - A t ω
  let B := stoppedValue M S
  let D := fun ω => stoppedValue M T ω - B ω
  let ΔA := fun ω => stoppedValue A T ω - stoppedValue A S ω
  let ΔQ := fun ω => stoppedValue Q T ω - stoppedValue Q S ω
  have hcQ : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω) := by
    filter_upwards [hcM, hcA] with ω h1 h2
    exact (h1.pow 2).sub h2
  have hbdM : ∀ᵐ ω ∂P, ∀ u : WithTop ℝ≥0, S ω ≤ u → u ≤ T ω →
      ‖M u.untopA ω - M (S ω).untopA ω‖ ≤ 2 * K := by
    filter_upwards [hb] with ω hh u hs ht
    calc
      _ ≤ ‖M u.untopA ω‖ + ‖M (S ω).untopA ω‖ := norm_sub_le _ _
      _ ≤ 2 * K := by linarith [(hh u hs ht).1, (hh (S ω) le_rfl (hST ω)).1]
  have hbdA : ∀ᵐ ω ∂P, ‖ΔA ω‖ ≤ 2 * J := by
    filter_upwards [hb] with ω hh
    calc
      ‖ΔA ω‖ ≤ ‖A (T ω).untopA ω‖ + ‖A (S ω).untopA ω‖ := norm_sub_le _ _
      _ ≤ 2 * J := by linarith [(hh _ (hST ω) le_rfl).2, (hh _ le_rfl (hST ω)).2]
  have hbdQ : ∀ᵐ ω ∂P, ∀ u : WithTop ℝ≥0, S ω ≤ u → u ≤ T ω →
      ‖Q u.untopA ω - Q (S ω).untopA ω‖ ≤ 2 * (K ^ 2 + J) := by
    filter_upwards [hb] with ω hh u hs ht
    have hterm (v : WithTop ℝ≥0) (hs : S ω ≤ v) (ht : v ≤ T ω) :
        ‖Q v.untopA ω‖ ≤ K ^ 2 + J := by
      calc
        _ ≤ ‖M v.untopA ω ^ 2‖ + ‖A v.untopA ω‖ := norm_sub_le _ _
        _ ≤ _ := by
          rw [norm_pow]
          exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hh v hs ht).1 _) (hh v hs ht).2
    calc
      _ ≤ ‖Q u.untopA ω‖ + ‖Q (S ω).untopA ω‖ := norm_sub_le _ _
      _ ≤ 2 * (K ^ 2 + J) := by linarith [hterm u hs ht, hterm _ le_rfl (hST ω)]
  have hDM (U : Set Ω) (hU : MeasurableSet[hS.measurableSpace] U) :
      ∫ ω in U, D ω ∂P = 0 :=
    setIntegral_bounded_local_increment hM hcM hS hT hST hfin (by positivity) hbdM hU
  have hDQ : ∫ ω in E, ΔQ ω ∂P = 0 :=
    setIntegral_bounded_local_increment hQ hcQ hS hT hST hfin (by positivity) hbdQ hE
  have hmB : StronglyMeasurable[hS.measurableSpace] B := (measurable_stoppedValue hpM hS).stronglyMeasurable
  have hmD : StronglyMeasurable D :=
    (((measurable_stoppedValue hpM hT).mono hT.measurableSpace_le le_rfl).sub
      (hmB.measurable.mono hS.measurableSpace_le le_rfl)).stronglyMeasurable
  have hmA : StronglyMeasurable ΔA :=
    (((measurable_stoppedValue hpA hT).mono hT.measurableSpace_le le_rfl).sub
      ((measurable_stoppedValue hpA hS).mono hS.measurableSpace_le le_rfl)).stronglyMeasurable
  have hbB : ∀ᵐ ω ∂P, ‖B ω‖ ≤ K := hb.mono fun ω h => (h (S ω) le_rfl (hST ω)).1
  have hbD : ∀ᵐ ω ∂P, ‖D ω‖ ≤ 2 * K := hbdM.mono fun ω h => h (T ω) (hST ω) le_rfl
  have hiD : Integrable D P := Integrable.of_bound hmD.aestronglyMeasurable _ hbD
  have hiA : Integrable ΔA P := Integrable.of_bound hmA.aestronglyMeasurable _ hbdA
  have hiDD : Integrable (fun ω => D ω ^ 2) P :=
    Integrable.of_bound (hmD.pow 2).aestronglyMeasurable ((2 * K) ^ 2) (by
      filter_upwards [hbD] with ω hω
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hω _)
  have hiBD : Integrable (B * D) P :=
    Integrable.of_bound ((hmB.mono hS.measurableSpace_le).mul hmD).aestronglyMeasurable (K * (2 * K)) (by
      filter_upwards [hbB, hbD] with ω h1 h2
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul h1 h2 (norm_nonneg _) hK)
  have hBD : ∫ ω in E, (B * D) ω ∂P = 0 :=
    setIntegral_mul_eq_zero_of_setIntegral_eq_zero hS.measurableSpace_le hmB hiD hiBD hDM hE
  have hpoint : ΔQ = (fun ω => D ω ^ 2 + 2 * (B * D) ω - ΔA ω) := by
    ext ω
    simp only [ΔQ, Q, D, B, ΔA, stoppedValue, Pi.mul_apply]
    ring
  rw [hpoint] at hDQ
  change ∫ ω in E, (D ω ^ 2 + 2 * (B * D) ω - ΔA ω) ∂P = 0 at hDQ
  have hiSum : Integrable (fun ω => D ω ^ 2 + 2 * (B * D) ω) P := hiDD.add (hiBD.const_mul 2)
  rw [integral_sub hiSum.integrableOn hiA.integrableOn,
    integral_add hiDD.integrableOn (hiBD.const_mul 2).integrableOn, integral_const_mul, hBD] at hDQ
  change (∫ ω in E, D ω ^ 2 ∂P) = ∫ ω in E, ΔA ω ∂P
  linarith

private noncomputable def diffusionBracket (Z : Process Ω) (a : ℝ) : Process Ω :=
  fun t ω => ∫ v in (0 : ℝ)..(t : ℝ), |Z v.toNNReal ω| ^ (2 * a)

private lemma continuous_bracket_density {z : ℝ≥0 → ℝ} (hz : Continuous z) {a : ℝ} (ha : 0 ≤ a) :
    Continuous (fun v : ℝ => |z v.toNNReal| ^ (2 * a)) :=
  (hz.comp continuous_real_toNNReal).abs.rpow_const fun _ => Or.inr (by positivity)

omit m in
private lemma continuous_diffusionBracket {Z : Process Ω} {a : ℝ} (ha : 0 ≤ a)
    {ω : Ω} (hz : Continuous (fun t => Z t ω)) : Continuous (fun t => diffusionBracket Z a t ω) :=
  (intervalIntegral.continuous_primitive
    (fun s t => (continuous_bracket_density hz ha).intervalIntegrable (μ := volume) s t) 0).comp
      NNReal.continuous_coe

private lemma stronglyAdapted_diffusionBracket {F : Filtration ℝ≥0 m} {Z : Process Ω}
    (hZ : IsStronglyProgressive F Z) {a : ℝ} (ha : 0 ≤ a) :
    StronglyAdapted F (diffusionBracket Z a) := by
  intro t
  let _ : MeasurableSpace Ω := F t
  let q : ℝ × Ω → Iic t × Ω := fun y =>
    (⟨min y.1.toNNReal t, show min y.1.toNNReal t ≤ t from min_le_right _ _⟩, y.2)
  have hq : Measurable q := ((measurable_real_toNNReal.comp measurable_fst).min
    measurable_const).subtype_mk.prodMk measurable_snd
  let g : ℝ → ℝ := fun z => |z| ^ (2 * a)
  have hg : Continuous g := continuous_abs.rpow_const fun _ => Or.inr (by positivity)
  have hmeas : StronglyMeasurable (fun y : ℝ × Ω => g (Z (min y.1.toNNReal t) y.2)) :=
    (hg.measurable.comp ((hZ t).measurable.comp hq)).stronglyMeasurable
  have heq : diffusionBracket Z a t = fun ω => ∫ v in Ioc (0 : ℝ) (t : ℝ),
      g (Z (min v.toNNReal t) ω) := by
    ext ω
    rw [diffusionBracket, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    have hv' : v.toNNReal ≤ t := NNReal.coe_le_coe.mp (by
      rw [Real.coe_toNNReal _ hv.1.le]
      exact hv.2)
    rw [min_eq_left hv']
  rw [heq]
  exact hmeas.integral_prod_left'

omit m in
private lemma diffusionBracket_increment_ge {Z : Process Ω} {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    {ω : Ω} (hz : Continuous (fun t => Z t ω)) {s t : ℝ≥0} (hst : s ≤ t)
    (hmin : ∀ v ∈ Ioo s t, x ≤ |Z v ω|) :
    (x ^ (2 * a)) * ((t : ℝ) - (s : ℝ)) ≤ diffusionBracket Z a t ω - diffusionBracket Z a s ω := by
  let f := fun v : ℝ => |Z v.toNNReal ω| ^ (2 * a)
  have hf : ∀ l u : ℝ, IntervalIntegrable f volume l u :=
    fun l u => (continuous_bracket_density hz ha).intervalIntegrable (μ := volume) l u
  have heq : diffusionBracket Z a t ω - diffusionBracket Z a s ω = ∫ v in (s : ℝ)..(t : ℝ), f v := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hf 0 s) (hf s t)
    change (∫ v in (0 : ℝ)..(t : ℝ), f v) - (∫ v in (0 : ℝ)..(s : ℝ), f v) = _
    linarith
  rw [heq]
  have hcomp : ∀ v ∈ Ioo (s : ℝ) (t : ℝ), x ^ (2 * a) ≤ f v := by
    intro v hv
    have hv0 : 0 ≤ v := (NNReal.coe_nonneg s).trans hv.1.le
    have hc : (v.toNNReal : ℝ) = v := Real.coe_toNNReal _ hv0
    have hv' : v.toNNReal ∈ Ioo s t := by
      exact ⟨NNReal.coe_lt_coe.mp (by rw [hc]; exact hv.1),
        NNReal.coe_lt_coe.mp (by rw [hc]; exact hv.2)⟩
    exact Real.rpow_le_rpow hx (hmin _ hv') (by positivity)
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (NNReal.coe_le_coe.mpr hst)
    (intervalIntegrable_const (c := x ^ (2 * a))) (hf s t) hcomp
  simpa [intervalIntegral.integral_const, mul_comm] using h

private lemma setIntegral_duration_le_of_annulus {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {M Z : Process Ω}
    (hpM : IsStronglyProgressive F M) (hpZ : IsStronglyProgressive F Z)
    (hcM : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (hcZ : ∀ ω, Continuous (fun t => Z t ω))
    {a : ℝ} (ha : 0 ≤ a) (hM : IsLocalMartingale P F M)
    (hQ : IsLocalMartingale P F (fun t ω => M t ω ^ 2 - diffusionBracket Z a t ω))
    {S T : Ω → ℝ≥0} (hS : IsStoppingTime F (liftTime S)) (hT : IsStoppingTime F (liftTime T))
    (hST : S ≤ T) {B : ℝ≥0} (hTB : ∀ ω, T ω ≤ B)
    {K J c d : ℝ} (hK : 0 ≤ K) (hJ : 0 ≤ J) (hc : 0 < c)
    (hb : ∀ᵐ ω ∂P, ∀ u ∈ Icc (S ω) (T ω), ‖M u ω‖ ≤ K ∧ ‖diffusionBracket Z a u ω‖ ≤ J)
    (hpath : ∀ᵐ ω ∂P, (∀ u ∈ Ioo (S ω) (T ω), c ≤ |Z u ω|) ∧ ‖M (T ω) ω - M (S ω) ω‖ ≤ d)
    {E : Set Ω} (hE : MeasurableSet[hS.measurableSpace] E) :
    Integrable (fun ω => (T ω : ℝ) - (S ω : ℝ)) P ∧
      (∫ ω in E, ((T ω : ℝ) - (S ω : ℝ)) ∂P) ≤ d ^ 2 * (P E).toReal / c ^ (2 * a) := by
  let A := diffusionBracket Z a
  have hcA (ω : Ω) : Continuous (fun t => A t ω) := continuous_diffusionBracket ha (hcZ ω)
  have hpA : IsStronglyProgressive F A :=
    (stronglyAdapted_diffusionBracket hpZ ha).isStronglyProgressive_of_continuous hcA
  have hst : liftTime S ≤ liftTime T := fun ω => WithTop.coe_le_coe.mpr (hST ω)
  have hf : ∀ᵐ ω ∂P, liftTime T ω ≠ ⊤ := ae_of_all _ fun _ => WithTop.coe_ne_top
  have hbd : ∀ᵐ ω ∂P, ∀ u : WithTop ℝ≥0, liftTime S ω ≤ u → u ≤ liftTime T ω →
      ‖M u.untopA ω‖ ≤ K ∧ ‖A u.untopA ω‖ ≤ J := by
    filter_upwards [hb] with ω hh u hs ht
    lift u to ℝ≥0 using (ne_top_of_le_ne_top WithTop.coe_ne_top ht)
    exact hh u ⟨WithTop.coe_le_coe.mp hs, WithTop.coe_le_coe.mp ht⟩
  have hI := setIntegral_sq_increment_eq_bracket hpM hpA hcM (ae_of_all _ hcA) hM hQ
    hS hT hst hf hK hJ hbd hE
  change (∫ ω in E, (M (T ω) ω - M (S ω) ω) ^ 2 ∂P) = ∫ ω in E, (A (T ω) ω - A (S ω) ω) ∂P at hI
  let D : Ω → ℝ := fun ω => (T ω : ℝ) - (S ω : ℝ)
  have hDm : Measurable D :=
    (measurable_coe_nnreal_real.comp hT.measurable'.untopA).sub
      (measurable_coe_nnreal_real.comp hS.measurable'.untopA)
  have hDi : Integrable D P := Integrable.of_bound hDm.aestronglyMeasurable B (ae_of_all _ fun ω => by
    have hs : (S ω : ℝ) ≤ (T ω : ℝ) := NNReal.coe_le_coe.mpr (hST ω)
    change ‖(T ω : ℝ) - (S ω : ℝ)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs)]
    exact (sub_le_self _ (NNReal.coe_nonneg _)).trans (NNReal.coe_le_coe.mpr (hTB ω)))
  have hmA : Measurable (fun ω => A (T ω) ω - A (S ω) ω) :=
    ((measurable_stoppedValue hpA hT).mono hT.measurableSpace_le le_rfl).sub
      ((measurable_stoppedValue hpA hS).mono hS.measurableSpace_le le_rfl)
  have hiA : Integrable (fun ω => A (T ω) ω - A (S ω) ω) P :=
    Integrable.of_bound hmA.aestronglyMeasurable (2 * J) (by
      filter_upwards [hb] with ω hh
      exact (norm_sub_le _ _).trans (by linarith [(hh _ ⟨hST ω, le_rfl⟩).2, (hh _ ⟨le_rfl, hST ω⟩).2]))
  have hmM : Measurable (fun ω => M (T ω) ω - M (S ω) ω) :=
    ((measurable_stoppedValue hpM hT).mono hT.measurableSpace_le le_rfl).sub
      ((measurable_stoppedValue hpM hS).mono hS.measurableSpace_le le_rfl)
  have hsq : ∀ᵐ ω ∂P, (M (T ω) ω - M (S ω) ω) ^ 2 ≤ d ^ 2 := by
    filter_upwards [hpath] with ω hh
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.norm_eq_abs _ ▸ hh.2) _
  have hiM : Integrable (fun ω => (M (T ω) ω - M (S ω) ω) ^ 2) P :=
    Integrable.of_bound (hmM.pow_const 2).aestronglyMeasurable (d ^ 2) (by
      filter_upwards [hsq] with ω hω
      rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
  refine ⟨hDi, ?_⟩
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hc _)).2
  change (∫ ω in E, D ω ∂P) * c ^ (2 * a) ≤ _
  rw [mul_comm _ (c ^ (2 * a)), ← integral_const_mul]
  calc
    (∫ ω in E, c ^ (2 * a) * D ω ∂P) ≤ ∫ ω in E, A (T ω) ω - A (S ω) ω ∂P :=
      integral_mono_ae (hDi.const_mul _).integrableOn hiA.integrableOn
        (ae_restrict_of_ae (hpath.mono fun ω hh => diffusionBracket_increment_ge ha hc.le
          (hcZ ω) (hST ω) hh.1))
    _ = ∫ ω in E, (M (T ω) ω - M (S ω) ω) ^ 2 ∂P := hI.symm
    _ ≤ ∫ _ in E, d ^ 2 ∂P :=
      integral_mono_ae hiM.integrableOn (integrable_const _ : Integrable _ (P.restrict E))
        (ae_restrict_of_ae hsq)
    _ = d ^ 2 * (P E).toReal := by rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]

private lemma exists_dyadic_shell {x r : ℝ} (hx : 0 < x) (hxr : x ≤ r) :
    ∃ j : ℕ, r / (2 : ℝ) ^ (j + 1) < x ∧ x ≤ r / (2 : ℝ) ^ j := by
  classical
  have hex : ∃ j : ℕ, r / (2 : ℝ) ^ (j + 1) < x := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r / x) (by norm_num : (1 : ℝ) < 2)
    use k
    apply (div_lt_iff₀ (by positivity)).2
    have hk' := (div_lt_iff₀ hx).mp hk
    have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
      rw [pow_succ]
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
    simpa only [mul_comm x] using hk'.trans_le (mul_le_mul_of_nonneg_right hpow hx.le)
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases hj : Nat.find hex with
  | zero => simpa using hxr
  | succ n =>
    have hn : n < Nat.find hex := hj.symm ▸ Nat.lt_succ_self n
    exact le_of_not_gt (Nat.find_min hex hn)

private lemma summable_dyadic_rpow {r b : ℝ} (hr : 0 ≤ r) (hb : 0 < b) :
    Summable (fun j : ℕ => (r / (2 : ℝ) ^ j) ^ b) := by
  have heq (j : ℕ) : (r / (2 : ℝ) ^ j) ^ b = r ^ b * ((2 : ℝ) ^ (-b)) ^ j := by
    rw [Real.div_rpow hr (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
    congr 1
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (j : ℝ),
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  simpa only [heq] using (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hb))).mul_left (r ^ b)

private lemma interval_length_le_tsum_of_cover {z : ℝ≥0 → ℝ}
    (hocc : (volume : Measure ℝ) {x | 0 ≤ x ∧ z x.toNNReal = 0} = 0)
    {s t : ℝ≥0} {A B : ℕ → ℕ → ℝ≥0}
    (hcover : ∀ u ∈ Ioo s t, z u ≠ 0 → ∃ j i, u ∈ Icc (A j i) (B j i)) :
    ENNReal.ofReal ((t : ℝ) - (s : ℝ)) ≤
      ∑' j, ∑' i, ENNReal.ofReal ((B j i : ℝ) - (A j i : ℝ)) := by
  let zeroSet : Set ℝ := {x | 0 ≤ x ∧ z x.toNNReal = 0}
  let V (j i : ℕ) : Set ℝ := Icc (A j i : ℝ) (B j i : ℝ)
  have hsub : Ioo (s : ℝ) (t : ℝ) ⊆ zeroSet ∪ ⋃ j, ⋃ i, V j i := by
    intro x hx
    have hx0 := (NNReal.coe_nonneg s).trans hx.1.le
    have hcast : (x.toNNReal : ℝ) = x := Real.coe_toNNReal _ hx0
    by_cases hz : z x.toNNReal = 0
    · exact Or.inl ⟨hx0, hz⟩
    have hx' : x.toNNReal ∈ Ioo s t :=
      ⟨NNReal.coe_lt_coe.mp (by rw [hcast]; exact hx.1),
        NNReal.coe_lt_coe.mp (by rw [hcast]; exact hx.2)⟩
    obtain ⟨j, i, hi⟩ := hcover _ hx' hz
    refine Or.inr (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨i, ?_⟩⟩)
    exact ⟨hcast ▸ NNReal.coe_le_coe.mpr hi.1, hcast ▸ NNReal.coe_le_coe.mpr hi.2⟩
  rw [← Real.volume_Ioo]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  change volume zeroSet = 0 at hocc
  rw [hocc, zero_add]
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => ?_)
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i => ?_)
  exact Real.volume_Icc.le

private lemma integral_signed_increment_eq_localTime {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {X L : Process Ω}
    (hpX : IsStronglyProgressive F X) (hpL : IsStronglyProgressive F L)
    (hcX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hcL : ∀ᵐ ω ∂P, Continuous (fun t => L t ω))
    (hN : IsLocalMartingale P F (fun t ω => X t ω - X 0 ω - L t ω))
    {S T : Ω → WithTop ℝ≥0} (hS : IsStoppingTime F S) (hT : IsStoppingTime F T)
    (hST : S ≤ T) (hfin : ∀ᵐ ω ∂P, T ω ≠ ⊤)
    {r k : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ k)
    (hbd : ∀ᵐ ω ∂P, ∀ u : WithTop ℝ≥0, S ω ≤ u → u ≤ T ω →
      ‖X u.untopA ω - X (S ω).untopA ω‖ ≤ r ∧ ‖L u.untopA ω - L (S ω).untopA ω‖ ≤ k)
    {f : Ω → ℝ} (hf : StronglyMeasurable[hS.measurableSpace] f) (hfb : ∀ᵐ ω ∂P, ‖f ω‖ ≤ 1) :
    Integrable (fun ω => f ω * (stoppedValue X T ω - stoppedValue X S ω)) P ∧
    Integrable (fun ω => (stoppedValue L T ω - stoppedValue L S ω)) P ∧
    Integrable (fun ω => f ω * (stoppedValue L T ω - stoppedValue L S ω)) P ∧
    (∫ ω, f ω * (stoppedValue X T ω - stoppedValue X S ω) ∂P) =
      ∫ ω, f ω * (stoppedValue L T ω - stoppedValue L S ω) ∂P := by
  let N : Process Ω := fun t ω => X t ω - X 0 ω - L t ω
  let DX := fun ω => stoppedValue X T ω - stoppedValue X S ω
  let DL := fun ω => stoppedValue L T ω - stoppedValue L S ω
  let DN := fun ω => stoppedValue N T ω - stoppedValue N S ω
  have hcN : ∀ᵐ ω ∂P, Continuous (fun t => N t ω) := by
    filter_upwards [hcX, hcL] with ω hx hl
    exact (hx.sub continuous_const).sub hl
  have hD (u : ℝ≥0) (ω : Ω) : N u ω - N (S ω).untopA ω =
      X u ω - X (S ω).untopA ω - (L u ω - L (S ω).untopA ω) := by
    dsimp only [N]
    ring
  have hbdN : ∀ᵐ ω ∂P, ∀ u : WithTop ℝ≥0, S ω ≤ u → u ≤ T ω →
      ‖N u.untopA ω - N (S ω).untopA ω‖ ≤ r + k := by
    filter_upwards [hbd] with ω hh u hs ht
    rw [hD]
    exact (norm_sub_le _ _).trans (add_le_add (hh u hs ht).1 (hh u hs ht).2)
  have hNm : StronglyMeasurable DN := by
    have hm {U : Process Ω} (hp : IsStronglyProgressive F U) :
        Measurable (fun ω => stoppedValue U T ω - stoppedValue U S ω) :=
      ((measurable_stoppedValue hp hT).mono hT.measurableSpace_le le_rfl).sub
        ((measurable_stoppedValue hp hS).mono hS.measurableSpace_le le_rfl)
    change StronglyMeasurable DN
    have he : DN = fun ω => DX ω - DL ω := funext fun ω => hD (T ω).untopA ω
    rw [he]
    exact ((hm hpX).sub (hm hpL)).stronglyMeasurable
  have hLm : StronglyMeasurable DL :=
    (((measurable_stoppedValue hpL hT).mono hT.measurableSpace_le le_rfl).sub
      ((measurable_stoppedValue hpL hS).mono hS.measurableSpace_le le_rfl)).stronglyMeasurable
  have hDN : ∀ᵐ ω ∂P, ‖DN ω‖ ≤ r + k := hbdN.mono fun ω h => h _ (hST ω) le_rfl
  have hDL : ∀ᵐ ω ∂P, ‖DL ω‖ ≤ k := hbd.mono fun ω h => (h _ (hST ω) le_rfl).2
  have hprod {g : Ω → ℝ} (hg : StronglyMeasurable g) {C : ℝ} (hb : ∀ᵐ ω ∂P, ‖g ω‖ ≤ C) :
      Integrable (f * g) P := by
    refine Integrable.of_bound ((hf.mono hS.measurableSpace_le).mul hg).aestronglyMeasurable C ?_
    filter_upwards [hfb, hb] with ω h1 h2
    rw [Pi.mul_apply, norm_mul, ← one_mul C]
    exact mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
  have hND := Integrable.of_bound hNm.aestronglyMeasurable _ hDN
  have hN0 : ∫ ω, (f * DN) ω ∂P = 0 := by
    rw [← Measure.restrict_univ (μ := P)]
    apply setIntegral_mul_eq_zero_of_setIntegral_eq_zero hS.measurableSpace_le hf hND (hprod hNm hDN)
    · intro E hE
      exact setIntegral_bounded_local_increment hN hcN hS hT hST hfin (add_nonneg hr hk) hbdN hE
    · exact MeasurableSet.univ
  have hpoint (ω : Ω) : f ω * DX ω = (f * DN) ω + (f * DL) ω := by
    simp only [Pi.mul_apply, DX, DN, DL, stoppedValue, hD]
    ring
  have hiV : Integrable (fun ω => f ω * DX ω) P :=
    ((hprod hNm hDN).add (hprod hLm hDL)).congr (ae_of_all _ fun ω => (hpoint ω).symm)
  refine ⟨hiV, Integrable.of_bound hLm.aestronglyMeasurable _ hDL, hprod hLm hDL, ?_⟩
  change (∫ ω, f ω * DX ω ∂P) = ∫ ω, (f * DL) ω ∂P
  simp only [hpoint, integral_add (hprod hNm hDN) (hprod hLm hDL), hN0, zero_add]

private noncomputable def gapSign (δ x : ℝ) : ℝ := if x ≤ δ / 4 then 1 else -1

private noncomputable def entryIndicator (s r : ℝ≥0) : ℝ := if s < r then 1 else 0

private lemma gap_gain_lower {δ r : ℝ} (hδ : 0 ≤ δ)
    {s t u R : ℝ≥0} (hst : s ≤ t) (htu : t ≤ u) (huR : u ≤ R)
    {x y : ℝ} (hxy : s < R → x ∈ Icc 0 r ∧ y ∈ Icc 0 r)
    (he : u < R → (x ≤ δ / 4 ∨ 2 * δ ≤ x) ∧ δ / 2 ≤ y ∧ y ≤ δ)
    (heq : t = u → x = y) :
    (δ / 4) * entryIndicator u R - r * (entryIndicator s R - entryIndicator u R) ≤
      gapSign δ x * (y - x) := by
  by_cases hu : u < R
  · have hs := (hst.trans htu).trans_lt hu
    obtain ⟨h1, h2, h3⟩ := he hu
    unfold entryIndicator gapSign
    simp only [if_pos hu, if_pos hs, mul_one, sub_self, mul_zero, sub_zero]
    split_ifs with hsmall
    · linarith
    · linarith [h1.resolve_left hsmall]
  by_cases hs : s < R
  · obtain ⟨hx, hy⟩ := hxy hs
    simp only [entryIndicator, if_neg hu, if_pos hs, mul_zero, sub_zero, mul_one, zero_sub]
    unfold gapSign
    split_ifs <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hs' : R ≤ s := le_of_not_gt hs
  have htu' : t = u := le_antisymm htu ((huR.trans hs').trans hst)
  simp [entryIndicator, hu, hs, heq htu']

private lemma sum_gap_scores_lower {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 ≤ r)
    {A B : ℕ → ℝ≥0} {R : ℝ≥0} {x : ℝ≥0 → ℝ}
    (hAB : ∀ i, A i ≤ B i) (hBA : ∀ i, B i ≤ A (i + 1)) (hAR : ∀ i, A i ≤ R)
    (hx : ∀ i, A i < R → x (B i) ∈ Icc 0 r ∧ x (A (i + 1)) ∈ Icc 0 r)
    (he : ∀ i, A (i + 1) < R →
      (x (B i) ≤ δ / 4 ∨ 2 * δ ≤ x (B i)) ∧ δ / 2 ≤ x (A (i + 1)) ∧ x (A (i + 1)) ≤ δ)
    (n : ℕ) :
    (δ / 4) * (∑ i ∈ Finset.range n, entryIndicator (A (i + 1)) R) ≤
      (∑ i ∈ Finset.range n, gapSign δ (x (B i)) * (x (A (i + 1)) - x (B i))) + r := by
  have haux (k : ℕ) :
      (δ / 4) * (∑ i ∈ Finset.range k, entryIndicator (A (i + 1)) R) ≤
        (∑ i ∈ Finset.range k, gapSign δ (x (B i)) * (x (A (i + 1)) - x (B i))) +
          r * (entryIndicator (A 0) R - entryIndicator (A k) R) := by
    induction k with
    | zero => simp
    | succ i ih =>
      have hi := gap_gain_lower hδ (hAB i) (hBA i) (hAR (i + 1))
        (hx i) (he i) (fun e => congrArg x e)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      linarith
  refine (haux n).trans (add_le_add_right ?_ _)
  have h₀ : entryIndicator (A 0) R ≤ 1 := by unfold entryIndicator; split_ifs <;> norm_num
  have hn : 0 ≤ entryIndicator (A n) R := by unfold entryIndicator; split_ifs <;> norm_num
  simpa only [mul_one] using mul_le_mul_of_nonneg_left ((sub_le_self _ hn).trans h₀) hr

private lemma sum_localTime_gaps_le {L : ℝ≥0 → ℝ} (hL : Monotone L)
    {A B : ℕ → ℝ≥0} {s R : ℝ≥0} (hs : s ≤ A 0)
    (hAB : ∀ i, A i ≤ B i) (hAR : ∀ i, A i ≤ R) (n : ℕ) :
    (∑ i ∈ Finset.range n, (L (A (i + 1)) - L (B i))) ≤ L R - L s := by
  have haux (k : ℕ) : (∑ i ∈ Finset.range k, (L (A (i + 1)) - L (B i))) ≤ L (A k) - L (A 0) := by
    induction k with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ]
      linarith [hL (hAB i)]
  exact (haux n).trans (sub_le_sub (hL (hAR n)) (hL hs))

private lemma tsum_entryProb_le_of_gap_scores {P : Measure Ω} [IsProbabilityMeasure P]
    {A B : ℕ → Ω → ℝ≥0} {S R : Ω → ℝ≥0} {X L : Process Ω} {δ r : ℝ}
    (hδ : 0 < δ) (hr : 0 ≤ r)
    (hSA : S ≤ A 0) (hAB : ∀ i, A i ≤ B i) (hBA : ∀ i, B i ≤ A (i + 1)) (hAR : ∀ i, A i ≤ R)
    (hXm : ∀ᵐ ω ∂P, ∀ i, A i ω < R ω →
      X (B i ω) ω ∈ Icc 0 r ∧ X (A (i + 1) ω) ω ∈ Icc 0 r)
    (hLmon : ∀ᵐ ω ∂P, Monotone (fun t => L t ω))
    (hgeom : ∀ᵐ ω ∂P, ∀ i, A (i + 1) ω < R ω →
      (X (B i ω) ω ≤ δ / 4 ∨ 2 * δ ≤ X (B i ω) ω) ∧
        δ / 2 ≤ X (A (i + 1) ω) ω ∧ X (A (i + 1) ω) ω ≤ δ)
    (hEe : ∀ i, MeasurableSet {ω | A (i + 1) ω < R ω})
    (hLi : Integrable (fun ω => L (R ω) ω - L (S ω) ω) P)
    (hLmean : ∫ ω, (L (R ω) ω - L (S ω) ω) ∂P ≤ r)
    (hWi : ∀ i, Integrable (fun ω => L (A (i + 1) ω) ω - L (B i ω) ω) P)
    (hVi : ∀ i, Integrable (fun ω => gapSign δ (X (B i ω) ω) *
      (X (A (i + 1) ω) ω - X (B i ω) ω)) P)
    (hstep : ∀ i, (∫ ω, gapSign δ (X (B i ω) ω) * (X (A (i + 1) ω) ω - X (B i ω) ω) ∂P) ≤
      ∫ ω, (L (A (i + 1) ω) ω - L (B i ω) ω) ∂P) :
    (∑' i, P {ω | A (i + 1) ω < R ω}) ≤ ENNReal.ofReal (2 * r / (δ / 4)) := by
  let E (i : ℕ) : Set Ω := {ω | A (i + 1) ω < R ω}
  let I (i : ℕ) (ω : Ω) := entryIndicator (A (i + 1) ω) (R ω)
  let V (i : ℕ) (ω : Ω) := gapSign δ (X (B i ω) ω) * (X (A (i + 1) ω) ω - X (B i ω) ω)
  let W (i : ℕ) (ω : Ω) := L (A (i + 1) ω) ω - L (B i ω) ω
  have hIeq (i : ℕ) : I i = (E i).indicator (1 : Ω → ℝ) := by
    funext ω
    by_cases h : A (i + 1) ω < R ω <;> simp [I, entryIndicator, E, h]
  have hIi (i : ℕ) : Integrable (I i) P := by
    rw [hIeq]
    exact (integrable_const (1 : ℝ)).indicator (hEe i)
  have hIint (i : ℕ) : ∫ ω, I i ω ∂P = (P (E i)).toReal := by
    rw [hIeq, integral_indicator_one (hEe i)]
    rfl
  have hVsum (n : ℕ) : ∫ ω, (∑ i ∈ Finset.range n, V i ω) ∂P ≤ r := by
    have h := integral_mono_ae (integrable_finsetSum (Finset.range n) (fun i _ => hWi i)) hLi
      (hLmon.mono fun ω hω => sum_localTime_gaps_le hω (hSA ω) (fun i => hAB i ω) (fun i => hAR i ω) n)
    calc
      (∫ ω, (∑ i ∈ Finset.range n, V i ω) ∂P) ≤ ∫ ω, (∑ i ∈ Finset.range n, W i ω) ∂P := by
        rw [integral_finsetSum _ (fun i _ => hVi i), integral_finsetSum _ (fun i _ => hWi i)]
        exact Finset.sum_le_sum (fun i _ => hstep i)
      _ ≤ r := h.trans hLmean
  have hpartial (n : ℕ) : ∑ i ∈ Finset.range n, (P (E i)).toReal ≤ 2 * r / (δ / 4) := by
    have hpt : ∀ᵐ ω ∂P, (δ / 4) * (∑ i ∈ Finset.range n, I i ω) ≤
        (∑ i ∈ Finset.range n, V i ω) + r := by
      filter_upwards [hXm, hgeom] with ω hx hg
      exact sum_gap_scores_lower (x := fun t => X t ω) hδ.le hr
        (fun i => hAB i ω) (fun i => hBA i ω) (fun i => hAR i ω) hx hg n
    have hi1 : Integrable (fun ω => ∑ i ∈ Finset.range n, I i ω) P :=
      integrable_finsetSum _ (fun i _ => hIi i)
    have hi2 : Integrable (fun ω => ∑ i ∈ Finset.range n, V i ω) P :=
      integrable_finsetSum _ (fun i _ => hVi i)
    apply (le_div_iff₀ (show 0 < δ / 4 by positivity)).2
    rw [mul_comm]
    calc
      (δ / 4) * (∑ i ∈ Finset.range n, (P (E i)).toReal) =
          ∫ ω, (δ / 4) * (∑ i ∈ Finset.range n, I i ω) ∂P := by
        rw [integral_const_mul, integral_finsetSum _ (fun i _ => hIi i)]
        simp only [hIint]
      _ ≤ ∫ ω, ((∑ i ∈ Finset.range n, V i ω) + r) ∂P :=
        integral_mono_ae (hi1.const_mul _) (hi2.add (integrable_const r)) hpt
      _ ≤ 2 * r := by
        rw [integral_add hi2 (integrable_const r)]
        have hc : ∫ _ : Ω, r ∂P = r := by simp [integral_const]
        rw [hc]
        linarith [hVsum n]
  change (∑' i, P (E i)) ≤ _
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  calc
    (∑ i ∈ Finset.range n, P (E i)) = ENNReal.ofReal (∑ i ∈ Finset.range n, (P (E i)).toReal) := by
      simp [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg), ENNReal.ofReal_toReal,
        measure_ne_top]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hpartial n)

private lemma lintegral_le_mul_measure_of_setIntegral {P : Measure Ω} [IsFiniteMeasure P]
    {D : Ω → ℝ} (hDi : Integrable D P) (hD : 0 ≤ᵐ[P] D)
    {E : Set Ω} (hzero : ∀ᵐ ω ∂P, ω ∉ E → D ω = 0)
    {c : ℝ} (hc : 0 ≤ c) (hI : ∫ ω in E, D ω ∂P ≤ c * (P E).toReal) :
    (∫⁻ ω, ENNReal.ofReal (D ω) ∂P) ≤ ENNReal.ofReal c * P E := by
  have heq := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := P) nullMeasurableSet_univ (subset_univ E)
    (hzero.mono fun ω hω hs => hω hs.2)
  change (∫ ω in univ, D ω ∂P) = ∫ ω in E, D ω ∂P at heq
  rw [Measure.restrict_univ] at heq
  rw [← ofReal_integral_eq_lintegral_ofReal hDi hD, heq, ← ENNReal.ofReal_toReal (measure_ne_top P E),
    ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal hI

private lemma lintegral_covered_time_le {P : Measure Ω} {Z : Process Ω}
    {S R : Ω → ℝ≥0} {A B : ℕ → ℕ → Ω → ℝ≥0} {cost : ℕ → ℝ}
    (hcost : Summable cost) (hcost0 : ∀ j, 0 ≤ cost j)
    (hAm : ∀ j i, Measurable (A j i)) (hBm : ∀ j i, Measurable (B j i))
    (hocc : ∀ᵐ ω ∂P, (volume : Measure ℝ) {x | 0 ≤ x ∧ Z x.toNNReal ω = 0} = 0)
    (hcover : ∀ᵐ ω ∂P, ∀ u ∈ Ioo (S ω) (R ω), Z u ω ≠ 0 →
      ∃ j i, u ∈ Icc (A j i ω) (B j i ω))
    (hrow : ∀ j, (∑' i, ∫⁻ ω, ENNReal.ofReal ((B j i ω : ℝ) - (A j i ω : ℝ)) ∂P) ≤ ENNReal.ofReal (cost j)) :
    (∫⁻ ω, ENNReal.ofReal ((R ω : ℝ) - (S ω : ℝ)) ∂P) ≤ ENNReal.ofReal (∑' j, cost j) := by
  let D (j i : ℕ) (ω : Ω) := ENNReal.ofReal ((B j i ω : ℝ) - (A j i ω : ℝ))
  have hmD (j i : ℕ) : Measurable (D j i) := Measurable.ennreal_ofReal
    (((measurable_coe_nnreal_real.comp (hBm j i))).sub (measurable_coe_nnreal_real.comp (hAm j i)))
  have hmRow (j : ℕ) : Measurable (fun ω => ∑' i, D j i ω) := Measurable.tsum (hmD j)
  rw [ENNReal.ofReal_tsum_of_nonneg hcost0 hcost]
  calc
    _ ≤ ∫⁻ ω, (∑' j, ∑' i, D j i ω) ∂P := lintegral_mono_ae (by
      filter_upwards [hocc, hcover] with ω ho hv
      exact interval_length_le_tsum_of_cover ho hv)
    _ = ∑' j, ∑' i, ∫⁻ ω, D j i ω ∂P := by
      rw [lintegral_tsum (fun j => (hmRow j).aemeasurable)]
      simp_rw [lintegral_tsum (fun i => (hmD _ i).aemeasurable)]
    _ ≤ _ := ENNReal.tsum_le_tsum hrow

private lemma ae_not_of_diverging_duration {P : Measure Ω} {D : ℕ → Ω → ℝ≥0∞}
    (hm : ∀ n, Measurable (D n)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hI : ∀ n, (∫⁻ ω, D n ω ∂P) ≤ C) {q : Ω → Prop}
    (hdiv : ∀ᵐ ω ∂P, q ω → Tendsto (fun n => D n ω) atTop (𝓝 ⊤)) : ∀ᵐ ω ∂P, ¬ q ω := by
  have hL : (∫⁻ ω, liminf (fun n => D n ω) atTop ∂P) ≤ C :=
    (lintegral_liminf_le hm).trans (liminf_le_of_frequently_le' (Eventually.of_forall hI).frequently)
  have hLt := ae_lt_top (Measurable.liminf hm) (ne_top_of_le_ne_top hC hL)
  filter_upwards [hLt, hdiv] with ω ht hd hq
  exact ht.ne (hd hq).liminf_eq

private def CappedFirstHit (x : ℝ≥0 → ℝ) (D : Set ℝ) (s t R : ℝ≥0) : Prop :=
  s ≤ t ∧ t ≤ R ∧ (∀ v ∈ Ico s t, x v ∉ D) ∧ (t < R → x t ∈ D)

private lemma capped_hits_cover {x : ℝ≥0 → ℝ} (hx : Continuous x)
    {D C : Set ℝ} (hD : IsClosed D) (hC : IsClosed C) (hDC : Disjoint D C)
    {A B : ℕ → ℝ≥0} {S R : ℝ≥0}
    (hA0 : CappedFirstHit x D S (A 0) R)
    (hA : ∀ i, CappedFirstHit x D (B i) (A (i + 1)) R)
    (hB : ∀ i, CappedFirstHit x C (A i) (B i) R)
    {u : ℝ≥0} (huS : S ≤ u) (huR : u < R) (huD : x u ∈ D) : ∃ i, u ∈ Icc (A i) (B i) := by
  classical
  have hex : ∃ i, u < B i := by
    by_contra! hnone
    have hmono : Monotone A := monotone_nat_of_le_succ fun i => (hB i).1.trans (hA i).1
    have hAbdd : BddAbove (range A) := ⟨u, by
      rintro _ ⟨i, rfl⟩
      exact (hB i).1.trans (hnone i)⟩
    have hlimA := tendsto_atTop_ciSup hmono hAbdd
    have hshift : Tendsto (fun i : ℕ => i + 1) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
    have hlimB : Tendsto B atTop (𝓝 (⨆ i, A i)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlimA (hlimA.comp hshift)
        (fun i => (hB i).1) (fun i => (hA i).1)
    have hAMem (i : ℕ) : x (A i) ∈ D := by
      have hi := ((hB i).1.trans (hnone i)).trans_lt huR
      cases i with
      | zero => exact hA0.2.2.2 hi
      | succ i => exact (hA i).2.2.2 hi
    have hBMem (i : ℕ) : x (B i) ∈ C := (hB i).2.2.2 ((hnone i).trans_lt huR)
    have hvD := hD.mem_of_tendsto (hx.continuousAt.tendsto.comp hlimA) (Eventually.of_forall hAMem)
    have hvC := hC.mem_of_tendsto (hx.continuousAt.tendsto.comp hlimB) (Eventually.of_forall hBMem)
    exact Set.disjoint_left.mp hDC hvD hvC
  use Nat.find hex
  refine ⟨?_, (Nat.find_spec hex).le⟩
  by_contra! h
  cases hi : Nat.find hex with
  | zero => exact hA0.2.2.1 u ⟨huS, hi ▸ h⟩ huD
  | succ i =>
    have hlt : i < Nat.find hex := hi.symm ▸ Nat.lt_succ_self i
    have hle : B i ≤ u := le_of_not_gt (Nat.find_min hex hlt)
    exact (hA i).2.2.1 u ⟨hle, hi ▸ h⟩ huD

private def HasCappedFirstHit (F : Filtration ℝ≥0 m) (X : Process Ω) (R : Ω → ℝ≥0) : Prop :=
  ∀ {D : Set ℝ}, IsClosed D → ∀ {S : Ω → ℝ≥0}, IsStoppingTime F (liftTime S) → S ≤ R →
    ∃ T : Ω → ℝ≥0, IsStoppingTime F (liftTime T) ∧
      ∀ ω, CappedFirstHit (fun t => X t ω) D (S ω) (T ω) (R ω)

private lemma exists_alternating_hits {F : Filtration ℝ≥0 m} {X : Process Ω}
    {S R : Ω → ℝ≥0} (hS : IsStoppingTime F (liftTime S)) (hSR : S ≤ R)
    (hHit : HasCappedFirstHit F X R) {D C : Set ℝ} (hD : IsClosed D) (hC : IsClosed C) :
    ∃ A B : ℕ → Ω → ℝ≥0, (∀ i, IsStoppingTime F (liftTime (A i))) ∧
      (∀ i, IsStoppingTime F (liftTime (B i))) ∧
      (∀ ω, CappedFirstHit (fun t => X t ω) D (S ω) (A 0 ω) (R ω)) ∧
      (∀ i ω, CappedFirstHit (fun t => X t ω) D (B i ω) (A (i + 1) ω) (R ω)) ∧
      ∀ i ω, CappedFirstHit (fun t => X t ω) C (A i ω) (B i ω) (R ω) := by
  classical
  let Stop := {T : Ω → ℝ≥0 // IsStoppingTime F (liftTime T) ∧ T ≤ R}
  let hit {U : Set ℝ} (hU : IsClosed U) (T : Stop) : Stop :=
    let h := hHit hU T.2.1 T.2.2
    ⟨h.choose, h.choose_spec.1, fun ω => (h.choose_spec.2 ω).2.1⟩
  have hhit {U : Set ℝ} (hU : IsClosed U) (T : Stop) (ω : Ω) :
      CappedFirstHit (fun t => X t ω) U (T.1 ω) ((hit hU T).1 ω) (R ω) :=
    (hHit hU T.2.1 T.2.2).choose_spec.2 ω
  let initial : Stop := ⟨S, hS, hSR⟩
  let a : ℕ → Stop := Nat.rec (hit hD initial) (fun _ v => hit hD (hit hC v))
  let b : ℕ → Stop := fun i => hit hC (a i)
  exact ⟨fun i => (a i).1, fun i => (b i).1, fun i => (a i).2.1, fun i => (b i).2.1,
    hhit hD initial, fun i => hhit hD (b i), fun i => hhit hC (a i)⟩

private lemma annulus_path_bounds {z l : ℝ≥0 → ℝ} (hz : Continuous z) {δ : ℝ} (hδ : 0 < δ)
    (hl : ∀ s t, s < t → (∀ v ∈ Ioo s t, z v ≠ 0) → l s = l t)
    {s t R : ℝ≥0} (hstart : s < R → |z s| ≤ δ)
    (hstop : CappedFirstHit (fun v => |z v|) (Iic (δ / 4) ∪ Ici (2 * δ)) s t R) :
    (∀ v ∈ Ioo s t, δ / 4 ≤ |z v|) ∧ l s = l t ∧ |z t - z s| ≤ 3 * δ := by
  have hinner (v : ℝ≥0) (hv : v ∈ Ico s t) : δ / 4 < |z v| ∧ |z v| < 2 * δ := by
    have hn := hstop.2.2.1 v hv
    exact ⟨lt_of_not_ge (fun h => hn (Or.inl h)), lt_of_not_ge (fun h => hn (Or.inr h))⟩
  refine ⟨fun v hv => (hinner v ⟨hv.1.le, hv.2⟩).1.le, ?_⟩
  rcases hstop.1.eq_or_lt with rfl | hst
  · exact ⟨rfl, by simp [show 0 ≤ 3 * δ by positivity]⟩
  have hlt : l s = l t := hl s t hst fun v hv h => by
    have hi := (hinner v ⟨hv.1.le, hv.2⟩).1
    rw [h, abs_zero] at hi
    linarith
  have htip : |z t| ≤ 2 * δ := by
    have hsub : Ico s t ⊆ (fun v => |z v|) ⁻¹' Iic (2 * δ) := fun v hv => (hinner v hv).2.le
    have hmem : t ∈ closure (Ico s t) := by
      rw [closure_Ico hst.ne]
      exact ⟨hst.le, le_rfl⟩
    exact closure_minimal hsub (isClosed_Iic.preimage hz.abs) hmem
  have hbase := hstart (hst.trans_le hstop.2.1)
  refine ⟨hlt, ?_⟩
  calc
    |z t - z s| ≤ |z t| + |z s| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (z t) (-z s)
    _ ≤ 3 * δ := by linarith

private lemma tsum_annulus_visitProb_le {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X L : Process Ω}
    (hpX : IsStronglyProgressive F X) (hpL : IsStronglyProgressive F L)
    (hcX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hcL : ∀ᵐ ω ∂P, Continuous (fun t => L t ω))
    (hmL : ∀ᵐ ω ∂P, Monotone (fun t => L t ω))
    (hN : IsLocalMartingale P F (fun t ω => X t ω - X 0 ω - L t ω))
    {S R : Ω → ℝ≥0} (hS : IsStoppingTime F (liftTime S)) (hR : IsStoppingTime F (liftTime R))
    (hSR : S ≤ R) {δ r k : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) (hk : 0 ≤ k)
    (hX : ∀ᵐ ω ∂P, S ω < R ω → ∀ t ∈ Icc (S ω) (R ω), X t ω ∈ Icc 0 r)
    (hL : ∀ᵐ ω ∂P, ∀ t ∈ Icc (S ω) (R ω), L t ω ∈ Icc 0 k)
    {A B : ℕ → Ω → ℝ≥0}
    (hA : ∀ i, IsStoppingTime F (liftTime (A i))) (hB : ∀ i, IsStoppingTime F (liftTime (B i)))
    (hSA : S ≤ A 0) (hAB : ∀ i, A i ≤ B i) (hBA : ∀ i, B i ≤ A (i + 1)) (hAR : ∀ i, A i ≤ R)
    (hgeom : ∀ᵐ ω ∂P, ∀ i, A (i + 1) ω < R ω →
      (X (B i ω) ω ≤ δ / 4 ∨ 2 * δ ≤ X (B i ω) ω) ∧
        δ / 2 ≤ X (A (i + 1) ω) ω ∧ X (A (i + 1) ω) ω ≤ δ) :
    (∑' i, P {ω | A i ω < R ω}) ≤ 1 + ENNReal.ofReal (2 * r / (δ / 4)) := by
  have hbd {U V : Ω → ℝ≥0} (hSU : S ≤ U) (hVR : V ≤ R) :
      ∀ᵐ ω ∂P, ∀ u : WithTop ℝ≥0, liftTime U ω ≤ u → u ≤ liftTime V ω →
        ‖X u.untopA ω - X (U ω) ω‖ ≤ r ∧ ‖L u.untopA ω - L (U ω) ω‖ ≤ k := by
    filter_upwards [hX, hL] with ω hx hl u hu hv
    lift u to ℝ≥0 using (ne_top_of_le_ne_top WithTop.coe_ne_top hv)
    change ‖X u ω - X (U ω) ω‖ ≤ r ∧ ‖L u ω - L (U ω) ω‖ ≤ k
    have hu₁ : U ω ≤ u := WithTop.coe_le_coe.mp hu
    have hu₂ : u ≤ R ω := (WithTop.coe_le_coe.mp hv).trans (hVR ω)
    by_cases hactive : S ω < R ω
    · have hm₁ : u ∈ Icc (S ω) (R ω) := ⟨(hSU ω).trans hu₁, hu₂⟩
      have hm₂ : U ω ∈ Icc (S ω) (R ω) := ⟨hSU ω, hu₁.trans hu₂⟩
      have hdiff (v w C : ℝ) (h₁ : v ∈ Icc 0 C) (h₂ : w ∈ Icc 0 C) : ‖v - w‖ ≤ C := by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
      exact ⟨hdiff _ _ _ (hx hactive _ hm₁) (hx hactive _ hm₂), hdiff _ _ _ (hl _ hm₁) (hl _ hm₂)⟩
    · have he : u = U ω := le_antisymm (hu₂.trans ((le_of_not_gt hactive).trans (hSU ω))) hu₁
      simp [he, hr, hk]
  have stats {U V : Ω → ℝ≥0} (hU : IsStoppingTime F (liftTime U)) (hV : IsStoppingTime F (liftTime V))
      (hSU : S ≤ U) (hUV : U ≤ V) (hVR : V ≤ R) {f : Ω → ℝ}
      (hf : StronglyMeasurable[hU.measurableSpace] f) (hfb : ∀ᵐ ω ∂P, ‖f ω‖ ≤ 1) :=
    integral_signed_increment_eq_localTime hpX hpL hcX hcL hN hU hV
      (fun ω => WithTop.coe_le_coe.mpr (hUV ω)) (ae_of_all _ fun _ => WithTop.coe_ne_top)
      hr hk (hbd hSU hVR) hf hfb
  have htotal := stats hS hR le_rfl hSR le_rfl
    (f := fun _ => 1) stronglyMeasurable_const (by simp)
  have hLi : Integrable (fun ω => L (R ω) ω - L (S ω) ω) P := htotal.2.1
  have hLmean : ∫ ω, (L (R ω) ω - L (S ω) ω) ∂P ≤ r := by
    have he : (∫ ω, (X (R ω) ω - X (S ω) ω) ∂P) = ∫ ω, (L (R ω) ω - L (S ω) ω) ∂P := by
      simpa only [one_mul, stoppedValue_liftTime] using htotal.2.2.2
    have hi : Integrable (fun ω => X (R ω) ω - X (S ω) ω) P := by
      simpa only [one_mul, stoppedValue_liftTime] using htotal.1
    rw [← he]
    have hb : ∀ᵐ ω ∂P, X (R ω) ω - X (S ω) ω ≤ r :=
      (hbd (U := S) (V := R) le_rfl le_rfl).mono fun ω h => by
      have hn : ‖X (R ω) ω - X (S ω) ω‖ ≤ r :=
        (h (liftTime R ω) (WithTop.coe_le_coe.mpr (hSR ω)) le_rfl).1
      rw [Real.norm_eq_abs] at hn
      exact (le_abs_self _).trans hn
    calc
      _ ≤ ∫ _ : Ω, r ∂P := integral_mono_ae hi (integrable_const _) hb
      _ = _ := by simp [integral_const]
  have hSAi (i : ℕ) : S ≤ A i := by
    have hm : Monotone A := monotone_nat_of_le_succ fun i => (hAB i).trans (hBA i)
    exact hSA.trans (hm (Nat.zero_le i))
  have hmSign : Measurable (gapSign δ) := Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hsign (x : ℝ) : ‖gapSign δ x‖ ≤ 1 := by unfold gapSign; split_ifs <;> norm_num
  have hGap (i : ℕ) := stats (hB i) (hA (i + 1)) ((hSAi i).trans (hAB i)) (hBA i) (hAR (i + 1))
    (f := fun ω => gapSign δ (X (B i ω) ω))
    ((hmSign.comp (measurable_stoppedValue hpX (hB i))).stronglyMeasurable)
    (ae_of_all _ fun ω => hsign (X (B i ω) ω))
  have hstep (i : ℕ) :
      (∫ ω, gapSign δ (X (B i ω) ω) * (X (A (i + 1) ω) ω - X (B i ω) ω) ∂P) ≤
        ∫ ω, (L (A (i + 1) ω) ω - L (B i ω) ω) ∂P := by
    refine (hGap i).2.2.2.le.trans (integral_mono_ae (hGap i).2.2.1 (hGap i).2.1 ?_)
    filter_upwards [hmL] with ω hm
    have hh := (le_abs_self (gapSign δ (X (B i ω) ω))).trans
      (by simpa only [Real.norm_eq_abs] using hsign (X (B i ω) ω))
    exact (mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (hm (hBA i ω)))).trans_eq (one_mul _)
  have hXends : ∀ᵐ ω ∂P, ∀ i, A i ω < R ω →
      X (B i ω) ω ∈ Icc 0 r ∧ X (A (i + 1) ω) ω ∈ Icc 0 r := by
    filter_upwards [hX] with ω hω i hi
    have hact := (hSAi i ω).trans_lt hi
    exact ⟨hω hact _ ⟨(hSAi i ω).trans (hAB i ω), (hBA i ω).trans (hAR (i + 1) ω)⟩,
      hω hact _ ⟨hSAi (i + 1) ω, hAR (i + 1) ω⟩⟩
  have hEe (i : ℕ) : MeasurableSet {ω | A (i + 1) ω < R ω} :=
    measurableSet_lt (hA (i + 1)).measurable'.untopA hR.measurable'.untopA
  have htail := tsum_entryProb_le_of_gap_scores hδ hr hSA hAB hBA hAR hXends hmL hgeom hEe
    hLi hLmean (fun i => (hGap i).2.1) (fun i => (hGap i).1) hstep
  rw [tsum_eq_zero_add' ENNReal.summable]
  exact add_le_add (prob_le_one) htail

private lemma annulus_cost_le {r δ a : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) :
    (3 * δ) ^ 2 / (δ / 4) ^ (2 * a) * (1 + 2 * r / (δ / 4)) ≤
      (81 * r * (4 : ℝ) ^ (2 * a)) * δ ^ (1 - 2 * a) := by
  have hr : 1 ≤ r / δ := (le_div_iff₀ hδ).2 (by simpa using hδr)
  have hcount : 1 + 2 * r / (δ / 4) ≤ 9 * (r / δ) := by
    rw [show 2 * r / (δ / 4) = 8 * (r / δ) by ring]
    linarith
  calc
    _ ≤ (3 * δ) ^ 2 / (δ / 4) ^ (2 * a) * (9 * (r / δ)) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by
      rw [Real.div_rpow hδ.le (by norm_num), Real.rpow_sub hδ, Real.rpow_one]
      have h1 := (Real.rpow_pos_of_pos hδ (2 * a)).ne'
      have h2 := (Real.rpow_pos_of_pos (show (0 : ℝ) < 4 by norm_num) (2 * a)).ne'
      field_simp [hδ.ne', h1, h2]
      ring

private lemma lintegral_annulus_durations_le {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Z L M : Process Ω} {a δ r : ℝ}
    (ha : 0 ≤ a) (hδ : 0 < δ) (hδr : δ ≤ r)
    (hpM : IsStronglyProgressive F M) (hpZ : IsStronglyProgressive F Z)
    (hcM : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (hcZ : ∀ ω, Continuous (fun t => Z t ω))
    (hM : IsLocalMartingale P F M)
    (hQ : IsLocalMartingale P F (fun t ω => M t ω ^ 2 - diffusionBracket Z a t ω))
    (hflat : ∀ᵐ ω ∂P, ∀ s t, s < t → (∀ v ∈ Ioo s t, Z v ω ≠ 0) → L s ω = L t ω)
    (hΔM : ∀ᵐ ω ∂P, ∀ s t, L s ω = L t ω → M t ω - M s ω = Z t ω - Z s ω)
    {S R : Ω → ℝ≥0} (hR : IsStoppingTime F (liftTime R)) {T : ℝ≥0} (hRT : ∀ ω, R ω ≤ T)
    {K J : ℝ} (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hbd : ∀ᵐ ω ∂P, ∀ u ∈ Icc (S ω) (R ω), ‖M u ω‖ ≤ K ∧ ‖diffusionBracket Z a u ω‖ ≤ J)
    {A B : ℕ → Ω → ℝ≥0} (hA : ∀ i, IsStoppingTime F (liftTime (A i)))
    (hB : ∀ i, IsStoppingTime F (liftTime (B i)))
    (hSA : ∀ i, S ≤ A i) (hAentry : ∀ i ω, A i ω < R ω → |Z (A i ω) ω| ≤ δ)
    (hBhit : ∀ i ω, CappedFirstHit (fun t => |Z t ω|) (Iic (δ / 4) ∪ Ici (2 * δ)) (A i ω) (B i ω) (R ω))
    (hvisits : (∑' i, P {ω | A i ω < R ω}) ≤ 1 + ENNReal.ofReal (2 * r / (δ / 4))) :
    (∑' i, ∫⁻ ω, ENNReal.ofReal ((B i ω : ℝ) - (A i ω : ℝ)) ∂P) ≤
      ENNReal.ofReal ((81 * r * (4 : ℝ) ^ (2 * a)) * δ ^ (1 - 2 * a)) := by
  have hr : 0 < r := hδ.trans_le hδr
  let c : ℝ := (3 * δ) ^ 2 / (δ / 4) ^ (2 * a)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let E (i : ℕ) : Set Ω := {ω | A i ω < R ω}
  have hterm (i : ℕ) : (∫⁻ ω, ENNReal.ofReal ((B i ω : ℝ) - (A i ω : ℝ)) ∂P) ≤ ENNReal.ofReal c * P (E i) := by
    have hEi : MeasurableSet[(hA i).measurableSpace] (E i) := by
      have hs := (hR.measurableSet_stopping_time_le (hA i)).compl
      have he : E i = {ω | liftTime R ω ≤ liftTime (A i) ω}ᶜ := by
        ext ω
        change A i ω < R ω ↔ ¬ ((R ω : WithTop ℝ≥0) ≤ (A i ω : WithTop ℝ≥0))
        exact lt_iff_not_ge.trans (not_congr WithTop.coe_le_coe.symm)
      rwa [he]
    have hpath : ∀ᵐ ω ∂P,
        (∀ u ∈ Ioo (A i ω) (B i ω), δ / 4 ≤ |Z u ω|) ∧ ‖M (B i ω) ω - M (A i ω) ω‖ ≤ 3 * δ := by
      filter_upwards [hflat, hΔM] with ω hlf hm
      have h := annulus_path_bounds (hcZ ω) hδ hlf (hAentry i ω) (hBhit i ω)
      exact ⟨h.1, by rw [hm _ _ h.2.1, Real.norm_eq_abs]; exact h.2.2⟩
    have hb : ∀ᵐ ω ∂P, ∀ u ∈ Icc (A i ω) (B i ω),
        ‖M u ω‖ ≤ K ∧ ‖diffusionBracket Z a u ω‖ ≤ J :=
      hbd.mono fun ω h u hu => h u ⟨(hSA i ω).trans hu.1, hu.2.trans (hBhit i ω).2.1⟩
    have hs := setIntegral_duration_le_of_annulus hpM hpZ hcM hcZ ha hM hQ (hA i) (hB i)
      (fun ω => (hBhit i ω).1) (fun ω => ((hBhit i ω).2.1).trans (hRT ω)) hK hJ
      (show 0 < δ / 4 by positivity) hb hpath hEi
    have hz : ∀ᵐ ω ∂P, ω ∉ E i → (B i ω : ℝ) - (A i ω : ℝ) = 0 := ae_of_all _ fun ω hn => by
      have he : A i ω = R ω := le_antisymm ((hBhit i ω).1.trans (hBhit i ω).2.1) (le_of_not_gt hn)
      have he' : B i ω = R ω := le_antisymm (hBhit i ω).2.1 (he ▸ (hBhit i ω).1)
      simp [he, he']
    refine lintegral_le_mul_measure_of_setIntegral hs.1
      (ae_of_all _ fun ω => sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hBhit i ω).1)) hz hc ?_
    simpa only [c, div_mul_eq_mul_div] using hs.2
  calc
    _ ≤ ∑' i, ENNReal.ofReal c * P (E i) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal c * (∑' i, P (E i)) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal c * (1 + ENNReal.ofReal (2 * r / (δ / 4))) := by gcongr
    _ = ENNReal.ofReal (c * (1 + 2 * r / (δ / 4))) := by
      rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (annulus_cost_le hδ hδr)

private lemma lintegral_bounded_window_duration_le {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Z L M : Process Ω} {a r : ℝ} (ha : 0 ≤ a) (ha' : a < 1 / 2) (hr : 0 < r)
    (hZ : StronglyAdapted F Z) (hL : StronglyAdapted F L) (hpM : IsStronglyProgressive F M)
    (hcZ : ∀ ω, Continuous (fun t => Z t ω)) (hcL : ∀ ω, Continuous (fun t => L t ω))
    (hcM : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hM : IsLocalMartingale P F M)
    (hQ : IsLocalMartingale P F (fun t ω => M t ω ^ 2 - diffusionBracket Z a t ω))
    (hN : IsLocalMartingale P F (fun t ω => |Z t ω| - |Z 0 ω| - L t ω))
    (hmL : ∀ᵐ ω ∂P, Monotone (fun t => L t ω))
    (hflat : ∀ᵐ ω ∂P, ∀ s t, s < t → (∀ v ∈ Ioo s t, Z v ω ≠ 0) → L s ω = L t ω)
    (hΔM : ∀ᵐ ω ∂P, ∀ s t, L s ω = L t ω → M t ω - M s ω = Z t ω - Z s ω)
    (hocc : ∀ᵐ ω ∂P, (volume : Measure ℝ) {x | 0 ≤ x ∧ Z x.toNNReal ω = 0} = 0)
    {S R : Ω → ℝ≥0} (hS : IsStoppingTime F (liftTime S)) (hR : IsStoppingTime F (liftTime R)) (hSR : S ≤ R)
    {T : ℝ≥0} (hRT : ∀ ω, R ω ≤ T) (hHit : HasCappedFirstHit F (fun t ω => |Z t ω|) R)
    {K J k : ℝ} (hK : 0 ≤ K) (hJ : 0 ≤ J) (hk : 0 ≤ k)
    (hbM : ∀ᵐ ω ∂P, ∀ v ∈ Icc (S ω) (R ω), ‖M v ω‖ ≤ K ∧ ‖diffusionBracket Z a v ω‖ ≤ J)
    (hbL : ∀ᵐ ω ∂P, ∀ v ∈ Icc (S ω) (R ω), L v ω ∈ Icc 0 k)
    (hbZ : ∀ᵐ ω ∂P, S ω < R ω → ∀ v ∈ Icc (S ω) (R ω), |Z v ω| ≤ r) :
    (∫⁻ ω, ENNReal.ofReal ((R ω : ℝ) - (S ω : ℝ)) ∂P) ≤
      ENNReal.ofReal (∑' j : ℕ, (81 * r * (4 : ℝ) ^ (2 * a)) * (r / (2 : ℝ) ^ j) ^ (1 - 2 * a)) := by
  classical
  let X : Process Ω := fun t ω => |Z t ω|
  let δ (j : ℕ) := r / (2 : ℝ) ^ j
  let D (j : ℕ) := Icc (δ j / 2) (δ j)
  let C (j : ℕ) := Iic (δ j / 4) ∪ Ici (2 * δ j)
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hδr (j : ℕ) : δ j ≤ r := by
    apply (div_le_iff₀ (show 0 < (2 : ℝ) ^ j by positivity)).2
    simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)) hr.le
  have hClosedC (j : ℕ) : IsClosed (C j) := isClosed_Iic.union isClosed_Ici
  have hDisjoint (j : ℕ) : Disjoint (D j) (C j) := by
    refine Set.disjoint_left.2 fun x hx hy => ?_
    change δ j / 2 ≤ x ∧ x ≤ δ j at hx
    change x ≤ δ j / 4 ∨ 2 * δ j ≤ x at hy
    rcases hy with hy | hy <;> linarith [hδ j, hx.1, hx.2]
  have hChoose (j : ℕ) := exists_alternating_hits (X := X) hS hSR hHit
    (D := D j) (C := C j) isClosed_Icc (hClosedC j)
  choose A B hA hB hA0 hNext hEnd using hChoose
  have hSA0 (j : ℕ) : S ≤ A j 0 := fun ω => (hA0 j ω).1
  have hAB (j i : ℕ) : A j i ≤ B j i := fun ω => (hEnd j i ω).1
  have hBA (j i : ℕ) : B j i ≤ A j (i + 1) := fun ω => (hNext j i ω).1
  have hAR (j i : ℕ) : A j i ≤ R := fun ω => ((hEnd j i ω).1).trans (hEnd j i ω).2.1
  have hSA (j i : ℕ) : S ≤ A j i :=
    (hSA0 j).trans ((monotone_nat_of_le_succ fun i => (hAB j i).trans (hBA j i)) (Nat.zero_le i))
  have hEntry (j i : ℕ) (ω : Ω) (hi : A j i ω < R ω) : X (A j i ω) ω ∈ D j := by
    cases i with
    | zero => exact (hA0 j ω).2.2.2 hi
    | succ i => exact (hNext j i ω).2.2.2 hi
  have hpZ := hZ.isStronglyProgressive_of_continuous hcZ
  have hpL := hL.isStronglyProgressive_of_continuous hcL
  have hcX (ω : Ω) : Continuous (fun t => X t ω) := (hcZ ω).abs
  have hsX : StronglyAdapted F X := by
    intro t
    change StronglyMeasurable[F t] (fun ω => |Z t ω|)
    simpa only [Real.norm_eq_abs] using (hZ t).norm
  have hpX := hsX.isStronglyProgressive_of_continuous hcX
  have hbX : ∀ᵐ ω ∂P, S ω < R ω → ∀ v ∈ Icc (S ω) (R ω), X v ω ∈ Icc 0 r :=
    hbZ.mono fun ω h hs v hv => ⟨abs_nonneg _, h hs v hv⟩
  have hcover : ∀ᵐ ω ∂P, ∀ u ∈ Ioo (S ω) (R ω), Z u ω ≠ 0 →
      ∃ j i, u ∈ Icc (A j i ω) (B j i ω) := by
    filter_upwards [hbZ] with ω hω u hu hzu
    obtain ⟨j, hj, hj'⟩ := exists_dyadic_shell (abs_pos.mpr hzu)
      (hω (hu.1.trans hu.2) u ⟨hu.1.le, hu.2.le⟩)
    have hjD : X u ω ∈ D j := by
      have he : δ j / 2 = r / (2 : ℝ) ^ (j + 1) := by simp [δ, pow_succ, div_div]
      change δ j / 2 ≤ |Z u ω| ∧ |Z u ω| ≤ δ j
      exact ⟨he.symm ▸ hj.le, hj'⟩
    obtain ⟨i, hi⟩ := capped_hits_cover (hcX ω) isClosed_Icc (hClosedC j) (hDisjoint j)
      (hA0 j ω) (fun i => hNext j i ω) (fun i => hEnd j i ω) hu.1.le hu.2 hjD
    exact ⟨j, i, hi⟩
  have hsum : Summable (fun j : ℕ => (81 * r * (4 : ℝ) ^ (2 * a)) * (δ j) ^ (1 - 2 * a)) :=
    (summable_dyadic_rpow hr.le (show 0 < 1 - 2 * a by linarith)).mul_left _
  refine lintegral_covered_time_le hsum (fun j => by have hj := hδ j; positivity)
    (fun j i => (hA j i).measurable'.untopA) (fun j i => (hB j i).measurable'.untopA) hocc hcover ?_
  intro j
  have hgeom : ∀ᵐ ω ∂P, ∀ i, A j (i + 1) ω < R ω →
      (X (B j i ω) ω ≤ δ j / 4 ∨ 2 * δ j ≤ X (B j i ω) ω) ∧
        δ j / 2 ≤ X (A j (i + 1) ω) ω ∧ X (A j (i + 1) ω) ω ≤ δ j := by
    refine ae_of_all _ fun ω i hi => ?_
    have hb := (hEnd j i ω).2.2.2 ((hBA j i ω).trans_lt hi)
    exact ⟨hb, hEntry j (i + 1) ω hi⟩
  have hvisits := tsum_annulus_visitProb_le hpX hpL (ae_of_all _ hcX) (ae_of_all _ hcL) hmL hN
    hS hR hSR (hδ j) hr.le hk hbX hbL (hA j) (hB j) (hSA0 j) (hAB j) (hBA j) (hAR j) hgeom
  exact lintegral_annulus_durations_le ha (hδ j) (hδr j) hpM hpZ hcM hcZ hM hQ hflat hΔM hR hRT
    hK hJ hbM (hA j) (hB j) (hSA j) (fun i ω h => (hEntry j i ω h).2) (hEnd j) hvisits

-- Augmentation and hitting-time lemmas from the w55 proof.
-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Probability/Process/Filtration/AmbientNullAugmentation.lean
private def ambientAugment (P : Measure Ω) (F : Filtration ℝ≥0 m) : Filtration ℝ≥0 m where
  seq t := m ⊓ eventuallyMeasurableSpace (F t) (ae P)
  mono' s t hst := inf_le_inf_left _ fun A hA => by
    obtain ⟨B, hB, hAB⟩ := hA
    exact ⟨B, F.mono hst _ hB, hAB⟩
  le' _ := inf_le_left

private lemma le_ambientAugment (P : Measure Ω) (F : Filtration ℝ≥0 m) :
    F ≤ ambientAugment P F :=
  fun t => le_inf (F.le t) le_eventuallyMeasurableSpace

private lemma measurableSet_ambientAugment_of_ae {P : Measure Ω} {F : Filtration ℝ≥0 m}
    (t : ℝ≥0) {G : Set Ω} (hG : MeasurableSet G) (hfull : G ∈ ae P) :
    MeasurableSet[ambientAugment P F t] G :=
  measurableSet_inf.mpr ⟨hG, eventuallyMeasurableSet_of_mem_filter hfull⟩

private lemma stopping_ambientAugment {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {S : Ω → WithTop ℝ≥0} (hS : IsStoppingTime F S) :
    IsStoppingTime (ambientAugment P F) S :=
  fun t => le_ambientAugment P F t _ (hS t)

private lemma measurableSet_stopping_ambientAugment {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {S : Ω → WithTop ℝ≥0} (hS : IsStoppingTime F S) {E : Set Ω}
    (hE : MeasurableSet[hS.measurableSpace] E) :
    MeasurableSet[(stopping_ambientAugment (P := P) hS).measurableSpace] E := by
  refine ((stopping_ambientAugment hS).measurableSet E).2 ⟨?_, ?_⟩
  · exact (iSup_mono (le_ambientAugment P F)) E ((hS.measurableSet E).1 hE).1
  · intro t
    exact le_ambientAugment P F t _ (((hS.measurableSet E).1 hE).2 t)

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Diffusion/RiemannianBrownianExistence.lean
private lemma martingale_ambientAugment {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {X : Process Ω} (hX : Martingale X F P) :
    Martingale X (ambientAugment P F) P := by
  let F' := ambientAugment P F
  have had : StronglyAdapted F' X := fun t => (hX.stronglyMeasurable t).mono (le_ambientAugment P F t)
  refine ⟨had, fun s t hst => ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (F'.le s) (hX.integrable t)
    (fun _ _ _ => (hX.integrable s).integrableOn) (fun A hA _ => ?_) (had s).aestronglyMeasurable
  obtain ⟨_, B, hB, hAB⟩ := measurableSet_inf.mp hA
  exact (setIntegral_congr_set hAB).trans
    ((hX.setIntegral_eq hst hB).trans (setIntegral_congr_set hAB.symm))

private lemma stronglyAdapted_ambientAugment_indicator {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Process Ω} (hX : StronglyAdapted F X) {G : Set Ω}
    (hG : MeasurableSet G) (hfull : G ∈ ae P) :
    StronglyAdapted (ambientAugment P F) (fun t => G.indicator (X t)) :=
  fun t => (((hX t).mono (le_ambientAugment P F t)).measurable.indicator
    (measurableSet_ambientAugment_of_ae t hG hfull)).stronglyMeasurable

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StochasticCalculus/ItoIntegral/BurkholderLp.lean
private lemma localMartingale_ambientAugment_indicator {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {X : Process Ω} (hX : IsLocalMartingale P F X) {G : Set Ω}
    (hG : MeasurableSet G) (hfull : G ∈ ae P) :
    IsLocalMartingale P (ambientAugment P F) (fun t => G.indicator (X t)) := by
  obtain ⟨τ, hτ, hlim, hM⟩ := hX
  refine ⟨τ, fun n => stopping_ambientAugment (hτ n), hlim, fun n => ?_⟩
  have heq : stoppedProcess (fun t => G.indicator (X t)) (τ n) =
      (fun t => G.indicator (stoppedProcess X (τ n) t)) := by
    funext t ω
    by_cases hω : ω ∈ G <;> simp [stoppedProcess, hω]
  rw [heq]
  have hgood : ∀ᵐ ω ∂P, ω ∈ G := hfull
  have h := (martingale_ambientAugment (hM n).1).congr
    (stronglyAdapted_ambientAugment_indicator (hM n).1.stronglyAdapted hG hfull)
    (fun t => hgood.mono fun ω hω => (indicator_of_mem hω _).symm)
  exact ⟨h, h.integrable⟩

private lemma regularize_skewDiffusion_with {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {p a : ℝ} (ha : 0 < a) {Z L : Process Ω}
    (h : SkewDiffusion P F p a Z L) {Q : Ω → (ℝ≥0 → ℝ) → Prop}
    (hQ0 : ∀ ω, Q ω (fun _ => 0)) (hQZ : ∀ᵐ ω ∂P, Q ω (fun t => Z t ω)) :
    ∃ Z' L', SkewDiffusion P (ambientAugment P F) p a Z' L' ∧
      (∀ ω, Continuous (fun t => Z' t ω) ∧ Continuous (fun t => L' t ω) ∧
        L' 0 ω = 0 ∧ Monotone (fun t => L' t ω) ∧
        ∀ s t, s < t → (∀ v ∈ Ioo s t, Z' v ω ≠ 0) → L' s ω = L' t ω) ∧
      (∀ ω, Q ω (fun t => Z' t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, Z' t ω = Z t ω ∧ L' t ω = L t ω := by
  obtain ⟨hZ, hL, hpath, hM, hQ, hN⟩ := h
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp (hpath.and hQZ))
  let G := Nᶜ
  have hG : MeasurableSet G := hNm.compl
  have hfull : ∀ᵐ ω ∂P, ω ∈ G := compl_mem_ae_iff.mpr hN0
  let Z' : Process Ω := fun t => G.indicator (Z t)
  let L' : Process Ω := fun t => G.indicator (L t)
  have hagree (ω : Ω) (hω : ω ∈ G) (t : ℝ≥0) : Z' t ω = Z t ω ∧ L' t ω = L t ω :=
    ⟨indicator_of_mem hω _, indicator_of_mem hω _⟩
  have hreg (ω : Ω) : Continuous (fun t => Z' t ω) ∧ Continuous (fun t => L' t ω) ∧
      L' 0 ω = 0 ∧ Monotone (fun t => L' t ω) ∧
      ∀ s t, s < t → (∀ v ∈ Ioo s t, Z' v ω ≠ 0) → L' s ω = L' t ω := by
    by_cases hω : ω ∈ G
    · have hp := (not_not.mp (fun hb => hω (hNsub hb))).1
      simp only [Z', L', indicator_of_mem hω]
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩
    · simp [Z', L', indicator_of_notMem hω, monotone_const, continuous_const]
  have hregQ (ω : Ω) : Q ω (fun t => Z' t ω) := by
    by_cases hω : ω ∈ G
    · have hωQ := (not_not.mp (fun hb => hω (hNsub hb))).2
      simpa only [Z', indicator_of_mem hω] using hωQ
    · simpa only [Z', indicator_of_notMem hω] using hQ0 ω
  refine ⟨Z', L', ⟨stronglyAdapted_ambientAugment_indicator hZ hG hfull,
    stronglyAdapted_ambientAugment_indicator hL hG hfull, ?_, ?_, ?_, ?_⟩,
    hreg, hregQ, hfull.mono hagree⟩
  · filter_upwards [hpath, hfull] with ω hp hω
    simpa only [Z', L', indicator_of_mem hω] using hp
  · convert localMartingale_ambientAugment_indicator hM hG hfull using 1
    ext t ω
    by_cases hω : ω ∈ G <;> simp [Z', L', hω]
  · convert localMartingale_ambientAugment_indicator hQ hG hfull using 1
    ext t ω
    by_cases hω : ω ∈ G <;> simp [Z', L', hω, Real.zero_rpow (show 2 * a ≠ 0 by positivity)]
  · convert localMartingale_ambientAugment_indicator hN hG hfull using 1
    ext t ω
    by_cases hω : ω ∈ G <;> simp [Z', L', hω]

private lemma regularize_skewDiffusion {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {p a : ℝ} (ha : 0 < a) {Z L : Process Ω}
    (h : SkewDiffusion P F p a Z L) :
    ∃ Z' L', SkewDiffusion P (ambientAugment P F) p a Z' L' ∧
      (∀ ω, Continuous (fun t => Z' t ω) ∧ Continuous (fun t => L' t ω) ∧
        L' 0 ω = 0 ∧ Monotone (fun t => L' t ω) ∧
        ∀ s t, s < t → (∀ v ∈ Ioo s t, Z' v ω ≠ 0) → L' s ω = L' t ω) ∧
      ∀ᵐ ω ∂P, ∀ t, Z' t ω = Z t ω ∧ L' t ω = L t ω := by
  obtain ⟨Z', L', hdiff, hreg, _, hsame⟩ := regularize_skewDiffusion_with ha h
    (Q := fun _ _ => True) (fun _ => trivial) (ae_of_all _ fun _ => trivial)
  exact ⟨Z', L', hdiff, hreg, hsame⟩

private lemma regularize_skewDiffusion_at_zero {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {p a : ℝ} (ha : 0 < a) {Z L : Process Ω}
    (h : SkewDiffusion P F p a Z L) {σ : Ω → ℝ≥0} (hσ0 : ∀ᵐ ω ∂P, Z (σ ω) ω = 0) :
    ∃ Z' L', SkewDiffusion P (ambientAugment P F) p a Z' L' ∧
      (∀ ω, Continuous (fun t => Z' t ω) ∧ Continuous (fun t => L' t ω) ∧
        L' 0 ω = 0 ∧ Monotone (fun t => L' t ω) ∧
        ∀ s t, s < t → (∀ v ∈ Ioo s t, Z' v ω ≠ 0) → L' s ω = L' t ω) ∧
      (∀ ω, Z' (σ ω) ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ t, Z' t ω = Z t ω ∧ L' t ω = L t ω :=
  regularize_skewDiffusion_with ha h (Q := fun ω z => z (σ ω) = 0) (fun _ => rfl) hσ0

omit m in
private noncomputable def relativeHit {E : Type*} (X : ℝ≥0 → Ω → E) (D : Set E)
    (S : Ω → WithTop ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  if S ω = ⊤ then ⊤ else hittingAfter X D (S ω).untopA ω

omit m in
private lemma relativeHit_coe {E : Type*} {X : ℝ≥0 → Ω → E} {D : Set E}
    {S : Ω → WithTop ℝ≥0} {ω : Ω} {s : ℝ≥0} (hs : S ω = (s : WithTop ℝ≥0)) :
    relativeHit X D S ω = hittingAfter X D s ω := by
  rw [relativeHit, hs, if_neg WithTop.coe_ne_top]
  rfl

omit m in
private lemma le_relativeHit {E : Type*} {X : ℝ≥0 → Ω → E} {D : Set E}
    (S : Ω → WithTop ℝ≥0) : S ≤ relativeHit X D S := by
  intro ω
  cases h : S ω with
  | top => simp [relativeHit, h]
  | coe s => rw [relativeHit_coe h]; exact le_hittingAfter ω

omit m in
private lemma relativeHit_le_of_mem {E : Type*} {X : ℝ≥0 → Ω → E} {D : Set E}
    {S : Ω → WithTop ℝ≥0} {ω : Ω} {t : ℝ≥0} (hst : S ω ≤ t) (hD : X t ω ∈ D) :
    relativeHit X D S ω ≤ t := by
  cases h : S ω with
  | top => exact ((WithTop.coe_lt_top t).not_ge (h ▸ hst)).elim
  | coe s =>
    rw [relativeHit_coe h]
    exact hittingAfter_le_of_mem (WithTop.coe_le_coe.mp (h ▸ hst)) hD

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Probability/Process/HittingTime.lean
omit m in
private lemma closed_relativeHit_spec {E : Type*} [TopologicalSpace E] {X : ℝ≥0 → Ω → E}
    {D : Set E} (hD : IsClosed D) {S : Ω → WithTop ℝ≥0} {ω : Ω}
    (hc : Continuous (fun t => X t ω)) (hf : relativeHit X D S ω ≠ ⊤) :
    ∃ t : ℝ≥0, relativeHit X D S ω = t ∧
      IsLeast {u : ℝ≥0 | S ω ≤ (u : WithTop ℝ≥0) ∧ X u ω ∈ D} t := by
  classical
  cases h : S ω with
  | top => exact (hf (by simp [relativeHit, h])).elim
  | coe s =>
    rw [relativeHit_coe h] at hf ⊢
    let A : Set ℝ≥0 := {u | s ≤ u ∧ X u ω ∈ D}
    have hn : A.Nonempty := by
      by_contra hen
      exact hf (hittingAfter_eq_top_iff.mpr fun u hsu hu => hen ⟨u, hsu, hu⟩)
    have hb : BddBelow A := ⟨s, fun _ hu => hu.1⟩
    have hA : IsClosed A := isClosed_Ici.inter (hD.preimage hc)
    have heq : hittingAfter X D s ω = (sInf A : ℝ≥0) := by
      have hex : ∃ u, s ≤ u ∧ X u ω ∈ D := hn
      simp only [hittingAfter_def, if_pos hex, A]
    refine ⟨sInf A, heq, ?_⟩
    simpa only [h, WithTop.coe_le_coe] using
      (show IsLeast A (sInf A) from ⟨hA.csInf_mem hn hb, fun u hu => csInf_le hb hu⟩)

omit m in
private lemma closed_relativeHit_le_iff {E : Type*} [TopologicalSpace E] {X : ℝ≥0 → Ω → E}
    {D : Set E} (hD : IsClosed D) {S : Ω → WithTop ℝ≥0} {ω : Ω}
    (hc : Continuous (fun t => X t ω)) (t : ℝ≥0) :
    relativeHit X D S ω ≤ t ↔ ∃ u ≤ t, S ω ≤ (u : WithTop ℝ≥0) ∧ X u ω ∈ D := by
  refine ⟨fun ht => ?_, fun ⟨u, hut, hsu, hmem⟩ =>
    (relativeHit_le_of_mem hsu hmem).trans (WithTop.coe_le_coe.mpr hut)⟩
  obtain ⟨u, hu, hleast⟩ := closed_relativeHit_spec hD hc (ne_top_of_le_ne_top WithTop.coe_ne_top ht)
  exact ⟨u, WithTop.coe_le_coe.mp (hu ▸ ht), hleast.1⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-447353.lean
private lemma relativeHit_ge_stopping {F : Filtration ℝ≥0 m} {X : Process Ω}
    (hp : IsStronglyProgressive F X) (hc : ∀ ω, Continuous (fun t => X t ω))
    {S : Ω → WithTop ℝ≥0} (hS : IsStoppingTime F S) (r : ℝ) :
    IsStoppingTime F (relativeHit X (Ici r) S) := by
  intro t
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense (Iic t)
  let : Countable D := hD.to_subtype
  let U (u : Iic t) (ω : Ω) := max (min (S ω) (t : WithTop ℝ≥0)) (u.1 : WithTop ℝ≥0)
  have hUm (u : Iic t) : Measurable[F t] (stoppedValue X (U u)) :=
    (stronglyMeasurable_stoppedValue_of_le hp ((hS.min_const t).max_const u.1)
      (fun ω => max_le (min_le_right (S ω) _) (WithTop.coe_le_coe.mpr u.2))).measurable
  have heq : {ω | relativeHit X (Ici r) S ω ≤ t} = {ω | S ω ≤ t} ∩
      ⋂ q : {q : ℚ // (q : ℝ) < r}, ⋃ u : D, {ω | (q.1 : ℝ) < stoppedValue X (U u.1) ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion,
      closed_relativeHit_le_iff isClosed_Ici (hc ω), mem_Ici]
    by_cases hst : S ω ≤ (t : WithTop ℝ≥0)
    · lift S ω to ℝ≥0 using (ne_top_of_le_ne_top WithTop.coe_ne_top hst) with s hs
      have hy (u : Iic t) : stoppedValue X (U u) ω = X (max s u.1) ω := by
        change X (max (min (S ω) (t : WithTop ℝ≥0)) (u.1 : WithTop ℝ≥0)).untopA ω = _
        rw [← hs, min_eq_left hst, ← WithTop.coe_max]
        rfl
      have hs' : s ≤ t := WithTop.coe_le_coe.mp hst
      rw [and_iff_right hst]
      constructor
      · rintro ⟨v, hvt, hsv, hv⟩ q
        have ho : IsOpen ((fun u : Iic t => X (max s u.1) ω) ⁻¹' Ioi (q.1 : ℝ)) :=
          isOpen_Ioi.preimage ((hc ω).comp (continuous_const.max continuous_subtype_val))
        have hv' : ⟨v, hvt⟩ ∈ (fun u : Iic t => X (max s u.1) ω) ⁻¹' Ioi (q.1 : ℝ) := by
          change (q.1 : ℝ) < X (max s v) ω
          rw [max_eq_right (WithTop.coe_le_coe.mp hsv)]
          exact q.2.trans_le hv
        obtain ⟨u, hu, huD⟩ := hd.inter_open_nonempty _ ho ⟨⟨v, hvt⟩, hv'⟩
        exact ⟨⟨u, huD⟩, (hy u).symm ▸ hu⟩
      · intro hh
        obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn
          ⟨s, le_rfl, hs'⟩ (hc ω).continuousOn
        refine ⟨v, hv.2, WithTop.coe_le_coe.mpr hv.1, ?_⟩
        by_contra! hvr
        obtain ⟨q, hvq, hqr⟩ := exists_rat_btwn hvr
        obtain ⟨u, hu⟩ := hh ⟨q, hqr⟩
        rw [hy] at hu
        exact (hvq.trans hu).not_ge (hmax ⟨le_max_left _ _, max_le hs' u.1.2⟩)
    · refine ⟨?_, fun h => (hst h.1).elim⟩
      rintro ⟨v, hvt, hsv, _⟩
      exact (hst (hsv.trans (WithTop.coe_le_coe.mpr hvt))).elim
  rw [heq]
  exact (hS t).inter (MeasurableSet.iInter fun q => MeasurableSet.iUnion fun u =>
    measurableSet_lt measurable_const (hUm u.1))

omit m in
private lemma lt_level_of_lt_relativeHit {X : Process Ω} {r : ℝ} {S : Ω → WithTop ℝ≥0}
    {ω : Ω} {t : ℝ≥0} (hst : S ω ≤ t) (ht : (t : WithTop ℝ≥0) < relativeHit X (Ici r) S ω) :
    X t ω < r :=
  lt_of_not_ge fun hr => ht.not_ge (relativeHit_le_of_mem hst hr)

omit m in
private lemma le_level_of_le_relativeHit {X : Process Ω} {r : ℝ} {S : Ω → WithTop ℝ≥0}
    {ω : Ω} {s t : ℝ≥0} (hc : Continuous (fun t => X t ω)) (hs : S ω = s)
    (hstart : X s ω ≤ r) (hst : s ≤ t) (ht : (t : WithTop ℝ≥0) ≤ relativeHit X (Ici r) S ω) :
    X t ω ≤ r := by
  by_contra! h
  obtain ⟨u, ⟨hsu, hut⟩, hu⟩ := intermediate_value_Icc hst hc.continuousOn ⟨hstart, h.le⟩
  have hu' : u < t := lt_of_le_of_ne hut fun he => h.ne' (he ▸ hu)
  have hhit : relativeHit X (Ici r) S ω ≤ u :=
    relativeHit_le_of_mem (hs.symm ▸ WithTop.coe_le_coe.mpr hsu) hu.ge
  exact (WithTop.coe_lt_coe.mpr hu').not_ge (ht.trans hhit)

omit m in
private lemma relativeHit_abs_firstExit {Z : Process Ω} {σ : Ω → ℝ≥0} {r : ℝ} {ω : Ω}
    (hc : Continuous (fun t => Z t ω)) (hz : |Z (σ ω) ω| ≤ r)
    (hf : relativeHit (fun t ω => |Z t ω|) (Ici r) (fun ω => (σ ω : WithTop ℝ≥0)) ω ≠ ⊤) :
    ∃ t : ℝ≥0, relativeHit (fun t ω => |Z t ω|) (Ici r) (fun ω => (σ ω : WithTop ℝ≥0)) ω = t ∧
      FirstExit (fun v => Z v ω) (σ ω) t r := by
  obtain ⟨t, ht, hleast⟩ := closed_relativeHit_spec isClosed_Ici hc.abs hf
  have hst : σ ω ≤ t := WithTop.coe_le_coe.mp hleast.1.1
  refine ⟨t, ht, hst, le_antisymm ?_ hleast.1.2, ?_⟩
  · exact le_level_of_le_relativeHit (X := fun t ω => |Z t ω|)
      (S := fun ω => (σ ω : WithTop ℝ≥0)) hc.abs rfl hz hst ht.ge
  · intro v hv
    exact lt_level_of_lt_relativeHit (X := fun t ω => |Z t ω|)
      (S := fun ω => (σ ω : WithTop ℝ≥0))
      (WithTop.coe_le_coe.mpr hv.1) (ht ▸ WithTop.coe_lt_coe.mpr hv.2)

private lemma relativeHit_abs_stopping {F : Filtration ℝ≥0 m} {Z : Process Ω}
    (hZ : StronglyAdapted F Z) (hc : ∀ ω, Continuous (fun t => Z t ω))
    {S : Ω → WithTop ℝ≥0} (hS : IsStoppingTime F S) (r : ℝ) :
    IsStoppingTime F (relativeHit (fun t ω => |Z t ω|) (Ici r) S) := by
  have had : StronglyAdapted F (fun t ω => |Z t ω|) := fun t =>
    (continuous_abs.measurable.comp (hZ t).measurable).stronglyMeasurable
  exact relativeHit_ge_stopping (had.isStronglyProgressive_of_continuous fun ω => (hc ω).abs)
    (fun ω => (hc ω).abs) hS r

omit m in
private lemma relativeHit_abs_eq_iff_firstExit {Z : Process Ω} {σ : Ω → ℝ≥0} {r : ℝ}
    {ω : Ω} {t : ℝ≥0} (hc : Continuous (fun u => Z u ω)) (hz : |Z (σ ω) ω| ≤ r) :
    relativeHit (fun u ω => |Z u ω|) (Ici r) (liftTime σ) ω = t ↔
      FirstExit (fun u => Z u ω) (σ ω) t r := by
  constructor
  · intro ht
    obtain ⟨v, hv, hex⟩ := relativeHit_abs_firstExit hc hz (ht ▸ WithTop.coe_ne_top)
    exact WithTop.coe_injective (hv.symm.trans ht) ▸ hex
  · intro hex
    have ht : relativeHit (fun u ω => |Z u ω|) (Ici r) (liftTime σ) ω ≤ t :=
      relativeHit_le_of_mem (WithTop.coe_le_coe.mpr hex.1) hex.2.1.ge
    obtain ⟨v, hv, hfirst⟩ := relativeHit_abs_firstExit hc hz
      (ne_top_of_le_ne_top WithTop.coe_ne_top ht)
    rw [← firstExit_unique hfirst hex]
    exact hv

private lemma relativeHit_closed_stopping {F : Filtration ℝ≥0 m} {X : Process Ω}
    (hX : StronglyAdapted F X) (hc : ∀ ω, Continuous (fun t => X t ω))
    {D : Set ℝ} (hD : IsClosed D) {S : Ω → WithTop ℝ≥0} (hS : IsStoppingTime F S) :
    IsStoppingTime F (relativeHit X D S) := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · intro t
    have he : {ω | relativeHit X ∅ S ω ≤ (t : WithTop ℝ≥0)} = ∅ := by
      ext ω
      simpa [relativeHit, hittingAfter_empty] using (WithTop.coe_lt_top t).not_ge
    rw [he]
    exact @MeasurableSet.empty Ω (F t)
  let g (x : ℝ) := -Metric.infDist x D
  have hg : Continuous g := (Metric.continuous_infDist_pt D).neg
  have he : D = g ⁻¹' Ici 0 := by
    ext x
    change x ∈ D ↔ 0 ≤ -Metric.infDist x D
    rw [hD.mem_iff_infDist_zero hne, neg_nonneg]
    exact ⟨fun h => h.le, fun h => le_antisymm h Metric.infDist_nonneg⟩
  have ha : StronglyAdapted F (fun t ω => g (X t ω)) := fun t =>
    (hg.measurable.comp (hX t).measurable).stronglyMeasurable
  have hpath (ω : Ω) : Continuous (fun t => g (X t ω)) := hg.comp (hc ω)
  rw [he]
  exact relativeHit_ge_stopping (ha.isStronglyProgressive_of_continuous hpath) hpath hS 0

omit m in
private noncomputable def clipStop (T : Ω → WithTop ℝ≥0) (R : Ω → ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (min (T ω) (liftTime R ω)).untopA

omit m in
private lemma liftTime_clipStop (T : Ω → WithTop ℝ≥0) (R : Ω → ℝ≥0) (ω : Ω) :
    liftTime (clipStop T R) ω = min (T ω) (liftTime R ω) :=
  coe_untopA_of_le (min_le_right _ _)

omit m in
private lemma clipStop_le_cap (T : Ω → WithTop ℝ≥0) (R : Ω → ℝ≥0) : clipStop T R ≤ R := by
  intro ω
  apply WithTop.coe_le_coe.mp
  change liftTime (clipStop T R) ω ≤ liftTime R ω
  rw [liftTime_clipStop]
  exact min_le_right _ _

omit m in
private lemma liftTime_clipStop_le (T : Ω → WithTop ℝ≥0) (R : Ω → ℝ≥0) : liftTime (clipStop T R) ≤ T := by
  intro ω
  rw [liftTime_clipStop]
  exact min_le_left _ _

omit m in
private lemma clipStop_mono {T U : Ω → WithTop ℝ≥0} (hTU : T ≤ U) (R : Ω → ℝ≥0) :
    clipStop T R ≤ clipStop U R := by
  intro ω
  apply WithTop.coe_le_coe.mp
  change liftTime (clipStop T R) ω ≤ liftTime (clipStop U R) ω
  simp only [liftTime_clipStop]
  exact min_le_min (hTU ω) le_rfl

omit m in
private lemma clipStop_liftTime (S R : Ω → ℝ≥0) (ω : Ω) :
    clipStop (liftTime S) R ω = min (S ω) (R ω) := by
  change (min ((S ω : ℝ≥0) : WithTop ℝ≥0) (R ω : WithTop ℝ≥0)).untopA = _
  rw [← WithTop.coe_min]
  rfl

omit m in
private lemma clipStop_start_eq_of_lt {S R : Ω → ℝ≥0} {T : Ω → WithTop ℝ≥0} {ω : Ω}
    (h : clipStop (liftTime S) R ω < clipStop T R ω) : clipStop (liftTime S) R ω = S ω := by
  have hlt := h.trans_le (clipStop_le_cap T R ω)
  rw [clipStop_liftTime] at hlt ⊢
  exact min_eq_left ((min_lt_iff.mp hlt).resolve_right (lt_irrefl _)).le

omit m in
private lemma clipStop_abs_bound {Z : Process Ω} {σ C : Ω → ℝ≥0} {r : ℝ} {ω : Ω}
    (hc : Continuous (fun t => Z t ω)) (hstart : |Z (σ ω) ω| ≤ r)
    (hactive : clipStop (liftTime σ) C ω <
      clipStop (relativeHit (fun t ω => |Z t ω|) (Ici r) (liftTime σ)) C ω)
    {t : ℝ≥0} (ht : t ∈ Icc (clipStop (liftTime σ) C ω)
      (clipStop (relativeHit (fun t ω => |Z t ω|) (Ici r) (liftTime σ)) C ω)) : |Z t ω| ≤ r := by
  have hs := clipStop_start_eq_of_lt hactive
  exact le_level_of_le_relativeHit (S := liftTime σ) hc.abs rfl hstart (hs ▸ ht.1)
    ((WithTop.coe_le_coe.mpr ht.2).trans (liftTime_clipStop_le _ _ ω))

private lemma clipStop_stopping {F : Filtration ℝ≥0 m} {T : Ω → WithTop ℝ≥0} {R : Ω → ℝ≥0}
    (hT : IsStoppingTime F T) (hR : IsStoppingTime F (liftTime R)) :
    IsStoppingTime F (liftTime (clipStop T R)) := by
  rw [show liftTime (clipStop T R) = fun ω => min (T ω) (liftTime R ω) from funext (liftTime_clipStop T R)]
  exact hT.min hR

private lemma hasCappedFirstHit_of_continuous {F : Filtration ℝ≥0 m} {X : Process Ω}
    (hX : StronglyAdapted F X) (hc : ∀ ω, Continuous (fun t => X t ω)) {R : Ω → ℝ≥0}
    (hR : IsStoppingTime F (liftTime R)) : HasCappedFirstHit F X R := by
  intro D hD S hS hSR
  let H := relativeHit X D (liftTime S)
  let T := clipStop H R
  refine ⟨T, clipStop_stopping (relativeHit_closed_stopping hX hc hD hS) hR, fun ω => ?_⟩
  have hcoe : (T ω : WithTop ℝ≥0) = min (H ω) (liftTime R ω) := liftTime_clipStop H R ω
  have hST : S ω ≤ T ω := WithTop.coe_le_coe.mp
    (hcoe.symm ▸ le_min (le_relativeHit (liftTime S) ω) (WithTop.coe_le_coe.mpr (hSR ω)))
  refine ⟨hST, clipStop_le_cap H R ω, fun v hv hmem => ?_, fun hf => ?_⟩
  · have hle : H ω ≤ (v : WithTop ℝ≥0) :=
      relativeHit_le_of_mem (S := liftTime S) (WithTop.coe_le_coe.mpr hv.1) hmem
    exact (WithTop.coe_lt_coe.mpr hv.2).not_ge
      ((show (T ω : WithTop ℝ≥0) ≤ H ω from hcoe.symm ▸ min_le_left _ _).trans hle)
  · have hlt : H ω < liftTime R ω :=
      (min_lt_iff.mp (hcoe ▸ WithTop.coe_lt_coe.mpr hf)).resolve_right (lt_irrefl _)
    obtain ⟨u, hu, hleast⟩ := closed_relativeHit_spec hD (hc ω)
      (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := R ω)) hlt.le)
    have he : (T ω : WithTop ℝ≥0) = u := hcoe.trans ((min_eq_left hlt.le).trans hu)
    exact (WithTop.coe_injective he).symm ▸ hleast.1.2

omit m in
private noncomputable def boundedHorizon (H : Process Ω) (n : ℕ) : Ω → ℝ≥0 :=
  cappedTime (relativeHit H (Ici ((n : ℝ) + 1)) (liftTime (fun _ => 0))) n

private lemma boundedHorizon_stopping {F : Filtration ℝ≥0 m} {H : Process Ω}
    (hH : StronglyAdapted F H) (hc : ∀ ω, Continuous (fun t => H t ω)) (n : ℕ) :
    IsStoppingTime F (liftTime (boundedHorizon H n)) :=
  isStoppingTime_cappedTime (relativeHit_ge_stopping (hH.isStronglyProgressive_of_continuous hc) hc
    (isStoppingTime_const F 0) _) n

omit m in
private lemma boundedHorizon_bounds {H : Process Ω} {ω : Ω}
    (hc : Continuous (fun t => H t ω)) (h0 : H 0 ω ≤ 0) (n : ℕ) {t : ℝ≥0}
    (ht : t ≤ boundedHorizon H n ω) : H t ω ≤ (n : ℝ) + 1 := by
  let T := relativeHit H (Ici ((n : ℝ) + 1)) (liftTime (fun _ : Ω => 0))
  have hcap : liftTime (boundedHorizon H n) ω = min (↑(n : ℝ≥0) : WithTop ℝ≥0) (T ω) :=
    congrFun (liftTime_cappedTime T n) ω
  have hl : liftTime (boundedHorizon H n) ω ≤ T ω := by rw [hcap]; exact min_le_right _ _
  have ht' : (t : WithTop ℝ≥0) ≤ T ω := (WithTop.coe_le_coe.mpr ht).trans hl
  exact le_level_of_le_relativeHit (S := liftTime (fun _ => 0)) hc rfl
    (h0.trans (by positivity)) zero_le ht'

omit m in
private lemma eventually_le_boundedHorizon {H : Process Ω} {ω : Ω}
    (hc : Continuous (fun t => H t ω)) (t : ℝ≥0) :
    ∀ᶠ n : ℕ in atTop, t ≤ boundedHorizon H n ω := by
  obtain ⟨v, _, hv⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le⟩ hc.continuousOn
  obtain ⟨k, hk⟩ := exists_nat_ge t
  obtain ⟨j, hj⟩ := exists_nat_gt (H v ω)
  refine eventually_atTop.mpr ⟨max k j, fun n hn => ?_⟩
  let T := relativeHit H (Ici ((n : ℝ) + 1)) (liftTime (fun _ : Ω => 0))
  have hn' : t ≤ (n : ℝ≥0) := hk.trans (Nat.cast_le.mpr ((le_max_left _ _).trans hn))
  have ht : (t : WithTop ℝ≥0) ≤ T ω := by
    by_contra! ht
    obtain ⟨u, hu, _, hhit⟩ := (closed_relativeHit_le_iff isClosed_Ici hc t).mp ht.le
    have hju : (n : ℝ) + 1 ≤ H u ω := hhit
    have hjn : (j : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right _ _).trans hn)
    have huv : H u ω ≤ H v ω := hv ⟨zero_le, hu⟩
    linarith
  apply WithTop.coe_le_coe.mp
  change (t : WithTop ℝ≥0) ≤ liftTime (cappedTime T n) ω
  rw [liftTime_cappedTime]
  exact le_min (WithTop.coe_le_coe.mpr hn') ht

omit m in
private lemma clipStop_duration_tendsto_top {C : ℕ → Ω → ℝ≥0}
    {S : Ω → ℝ≥0} {T : Ω → WithTop ℝ≥0} {ω : Ω}
    (hC : ∀ t, ∀ᶠ n in atTop, t ≤ C n ω) (hT : T ω = ⊤) :
    Tendsto (fun n => ENNReal.ofReal ((clipStop T (C n) ω : ℝ) -
      (clipStop (liftTime S) (C n) ω : ℝ))) atTop (𝓝 ⊤) := by
  refine ENNReal.tendsto_nhds_top fun k => ?_
  filter_upwards [hC (S ω + k + 1)] with n hn
  have ht : clipStop T (C n) ω = C n ω := by
    apply WithTop.coe_injective
    change liftTime (clipStop T (C n)) ω = liftTime (C n) ω
    rw [liftTime_clipStop, hT, min_eq_right le_top]
  have hs : S ω ≤ C n ω := calc
    S ω ≤ S ω + k := le_add_of_nonneg_right zero_le
    _ ≤ S ω + k + 1 := le_add_of_nonneg_right zero_le
    _ ≤ C n ω := hn
  rw [ht, clipStop_liftTime, min_eq_left hs, ← ENNReal.ofReal_natCast k,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg _)]
  have hb := NNReal.coe_le_coe.mpr hn
  push_cast at hb
  linarith

private lemma finite_of_boundedHorizon_lintegral {P : Measure Ω} {F : Filtration ℝ≥0 m} {H : Process Ω}
    (hH : StronglyAdapted F H) (hc : ∀ ω, Continuous (fun t => H t ω))
    {S : Ω → ℝ≥0} (hS : IsStoppingTime F (liftTime S)) {T : Ω → WithTop ℝ≥0}
    (hT : IsStoppingTime F T) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hbound : ∀ n, (∫⁻ ω, ENNReal.ofReal ((clipStop T (boundedHorizon H n) ω : ℝ) -
      (clipStop (liftTime S) (boundedHorizon H n) ω : ℝ)) ∂P) ≤ B) : ∀ᵐ ω ∂P, T ω ≠ ⊤ := by
  refine ae_not_of_diverging_duration (D := fun n ω => ENNReal.ofReal
    ((clipStop T (boundedHorizon H n) ω : ℝ) - (clipStop (liftTime S) (boundedHorizon H n) ω : ℝ)))
    (fun n => ?_) hB hbound (ae_of_all _ fun ω hf =>
      clipStop_duration_tendsto_top (fun t => eventually_le_boundedHorizon (hc ω) t) hf)
  have hR := boundedHorizon_stopping hH hc n
  exact ENNReal.measurable_ofReal.comp
    ((measurable_coe_nnreal_real.comp (clipStop_stopping hT hR).measurable'.untopA).sub
    (measurable_coe_nnreal_real.comp (clipStop_stopping hS hR).measurable'.untopA))

omit m in
private noncomputable def skewMartingale (Z L : Process Ω) (p : ℝ) : Process Ω :=
  fun t ω => Z t ω - Z 0 ω - (2 * p - 1) * L t ω

private lemma finite_skew_exit_of_window_bound {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {Z L : Process Ω} {p a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hZ : StronglyAdapted F Z) (hL : StronglyAdapted F L) (hcZ : ∀ ω, Continuous (fun t => Z t ω))
    (hcL : ∀ ω, Continuous (fun t => L t ω) ∧ L 0 ω = 0 ∧ Monotone (fun t => L t ω))
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime F (liftTime σ)) (hzero : ∀ᵐ ω ∂P, Z (σ ω) ω = 0)
    (hwindow : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {S R : Ω → ℝ≥0},
      IsStoppingTime F (liftTime S) → IsStoppingTime F (liftTime R) → S ≤ R →
      ∀ {T : ℝ≥0} {K : ℝ}, (∀ ω, R ω ≤ T) → 0 ≤ K →
      (∀ᵐ ω ∂P, S ω < R ω → ∀ t ∈ Icc (S ω) (R ω), |Z t ω| ≤ r) →
      (∀ᵐ ω ∂P, ∀ t ∈ Icc (S ω) (R ω), L t ω ∈ Icc 0 K) →
      (∀ᵐ ω ∂P, ∀ t ∈ Icc (S ω) (R ω),
        ‖skewMartingale Z L p t ω‖ ≤ K ∧ ‖diffusionBracket Z a t ω‖ ≤ K) →
      HasCappedFirstHit F (fun t ω => |Z t ω|) R →
      (∫⁻ ω, ENNReal.ofReal ((R ω : ℝ) - (S ω : ℝ)) ∂P) ≤ B) :
    ∀ᵐ ω ∂P, relativeHit (fun t ω => |Z t ω|) (Ici r) (liftTime σ) ω ≠ ⊤ := by
  let M := skewMartingale Z L p
  let A := diffusionBracket Z a
  let H : Process Ω := fun t ω => max ‖M t ω‖ (max ‖A t ω‖ ‖L t ω‖)
  have hM : StronglyAdapted F M := fun t =>
    ((hZ t).sub ((hZ 0).mono (F.mono (show 0 ≤ t from zero_le)))).sub
      (stronglyMeasurable_const.mul (hL t))
  have hA : StronglyAdapted F A := stronglyAdapted_diffusionBracket
    (hZ.isStronglyProgressive_of_continuous hcZ) ha
  have hH : StronglyAdapted F H := fun t =>
    ((hM t).norm.measurable.max ((hA t).norm.measurable.max (hL t).norm.measurable)).stronglyMeasurable
  have hcM (ω : Ω) : Continuous (fun t => M t ω) :=
    ((hcZ ω).sub continuous_const).sub (continuous_const.mul (hcL ω).1)
  have hcA (ω : Ω) : Continuous (fun t => A t ω) := continuous_diffusionBracket ha (hcZ ω)
  have hcH (ω : Ω) : Continuous (fun t => H t ω) :=
    (hcM ω).norm.max ((hcA ω).norm.max (hcL ω).1.norm)
  have hH0 (ω : Ω) : H 0 ω ≤ 0 := by
    simp [H, M, A, skewMartingale, diffusionBracket, (hcL ω).2.1]
  let X : Process Ω := fun t ω => |Z t ω|
  have hX : StronglyAdapted F X := by
    intro t
    simpa only [X, Real.norm_eq_abs] using (hZ t).norm
  have hcX (ω : Ω) : Continuous (fun t => X t ω) := (hcZ ω).abs
  let τ := relativeHit X (Ici r) (liftTime σ)
  have hτ : IsStoppingTime F τ := relativeHit_closed_stopping hX hcX isClosed_Ici hσ
  obtain ⟨B, hB, hI⟩ := hwindow
  refine finite_of_boundedHorizon_lintegral hH hcH hσ hτ hB (fun n => ?_)
  let C := boundedHorizon H n
  let S := clipStop (liftTime σ) C
  let R := clipStop τ C
  have hC := boundedHorizon_stopping hH hcH n
  have hS : IsStoppingTime F (liftTime S) := clipStop_stopping hσ hC
  have hR : IsStoppingTime F (liftTime R) := clipStop_stopping hτ hC
  have hSR : S ≤ R := clipStop_mono (le_relativeHit (liftTime σ)) C
  have hRC : R ≤ C := clipStop_le_cap τ C
  have hRn (ω : Ω) : R ω ≤ n := (hRC ω).trans (cappedTime_le _ _ ω)
  let K : ℝ := (n : ℝ) + 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hbd (ω : Ω) (t : ℝ≥0) (ht : t ≤ R ω) : H t ω ≤ K :=
    boundedHorizon_bounds (hcH ω) (hH0 ω) n (ht.trans (hRC ω))
  refine hI hS hR hSR hRn hK ?_ ?_ ?_ (hasCappedFirstHit_of_continuous hX hcX hR)
  · filter_upwards [hzero] with ω hz hact t ht
    exact clipStop_abs_bound (hcZ ω) (by simpa only [hz, abs_zero] using hr) hact ht
  · exact ae_of_all _ fun ω t ht => ⟨by simpa only [(hcL ω).2.1] using (hcL ω).2.2 (show 0 ≤ t from zero_le),
      (Real.le_norm_self _).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (hbd ω t ht.2))⟩
  · exact ae_of_all _ fun ω t ht => ⟨(le_max_left _ _).trans (hbd ω t ht.2),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (hbd ω t ht.2)⟩

private lemma skew_conclusions_of_finite_exit {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {p a : ℝ} (hp : 0 ≤ p) (ha : 0 < a) {Z L : Process Ω}
    (h : SkewDiffusion P F p a Z L) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime F (liftTime σ)) (hzero : ∀ᵐ ω ∂P, Z (σ ω) ω = 0)
    (hfinite : ∀ (G : Filtration ℝ≥0 m) (X K : Process Ω), SkewDiffusion P G p a X K →
      (∀ ω, Continuous (fun t => X t ω) ∧ Continuous (fun t => K t ω) ∧
        K 0 ω = 0 ∧ Monotone (fun t => K t ω) ∧
        ∀ s t, s < t → (∀ v ∈ Ioo s t, X v ω ≠ 0) → K s ω = K t ω) →
      IsStoppingTime G (liftTime σ) → (∀ᵐ ω ∂P, X (σ ω) ω = 0) →
      ∀ r : ℝ, 0 < r → ∀ᵐ ω ∂P,
        relativeHit (fun t ω => |X t ω|) (Ici r) (liftTime σ) ω ≠ ⊤) :
    (∀ r : ℝ, 0 < r →
      (∀ᵐ ω ∂P, ∃ t, FirstExit (fun v => Z v ω) (σ ω) t r) ∧
      ∀ E : Set Ω, MeasurableSet[hσ.measurableSpace] E →
        P (E ∩ {ω | ∃ t, FirstExit (fun v => Z v ω) (σ ω) t r ∧ Z t ω = r}) =
          ENNReal.ofReal p * P E) ∧
    ∀ t : ℝ≥0, 0 < t → 0 < P {ω | L (σ ω) ω < L (σ ω + t) ω} := by
  obtain ⟨X, K, hdiff, hreg, hsame⟩ := regularize_skewDiffusion ha h
  have hsG : IsStoppingTime (ambientAugment P F) (liftTime σ) := stopping_ambientAugment hσ
  have h0 : ∀ᵐ ω ∂P, X (σ ω) ω = 0 := by
    filter_upwards [hsame, hzero] with ω hw hω
    rw [(hw (σ ω)).1, hω]
  refine ⟨?_, ?_⟩
  · intro r hr
    let T := relativeHit (fun t ω => |X t ω|) (Ici r) (liftTime σ)
    have hcX (ω : Ω) : Continuous (fun t => X t ω) := (hreg ω).1
    have hcK (ω : Ω) : Continuous (fun t => K t ω) := (hreg ω).2.1
    have hpX : StronglyAdapted (ambientAugment P F) (fun t ω => |X t ω|) := by
      intro t
      simpa only [Real.norm_eq_abs] using (hdiff.1 t).norm
    have hT : IsStoppingTime (ambientAugment P F) T :=
      relativeHit_ge_stopping (hpX.isStronglyProgressive_of_continuous fun ω => (hcX ω).abs)
        (fun ω => (hcX ω).abs) hsG r
    have hfirst : ∀ᵐ ω ∂P, ∃ t : ℝ≥0, T ω = t ∧ FirstExit (fun v => X v ω) (σ ω) t r := by
      filter_upwards [hfinite _ _ _ hdiff hreg hsG h0 r hr, h0] with ω hf hω
      exact relativeHit_abs_firstExit (hcX ω) (by simpa [hω] using hr.le) hf
    refine ⟨?_, fun E hE => ?_⟩
    · filter_upwards [hfirst, hsame] with ω hω hw
      obtain ⟨t, _, ht⟩ := hω
      have he : (fun v => X v ω) = fun v => Z v ω := funext fun v => (hw v).1
      exact ⟨t, he ▸ ht⟩
    · have he : (E ∩ {ω | ∃ t, FirstExit (fun v => Z v ω) (σ ω) t r ∧ Z t ω = r} : Set Ω) =ᵐ[P]
          (E ∩ {ω | ∃ t, FirstExit (fun v => X v ω) (σ ω) t r ∧ X t ω = r} : Set Ω) := by
        filter_upwards [hsame] with ω hw
        have he : (fun v => X v ω) = fun v => Z v ω := funext fun v => (hw v).1
        apply propext
        change (ω ∈ E ∧ ∃ t, FirstExit (fun v => Z v ω) (σ ω) t r ∧ Z t ω = r) ↔
          (ω ∈ E ∧ ∃ t, FirstExit (fun v => X v ω) (σ ω) t r ∧ X t ω = r)
        constructor
        · rintro ⟨hE, t, ht, hz⟩
          exact ⟨hE, t, he.symm ▸ ht, (hw t).1.trans hz⟩
        · rintro ⟨hE, t, ht, hz⟩
          exact ⟨hE, t, he ▸ ht, (hw t).1.symm.trans hz⟩
      rw [measure_congr he]
      obtain ⟨hX, hK, _, hM, _, hN⟩ := hdiff
      exact exit_probability hp hr hX hK hcX hcK hM hN hsG h0 hT (le_relativeHit _) hfirst
        (measurableSet_stopping_ambientAugment hσ hE)
  · intro t ht
    obtain ⟨_, _, hpath, _, _, hN⟩ := h
    exact localTime_increase (hpath.mono fun _ hp => hp.1)
      (hpath.mono fun _ hp => ⟨hp.2.1, hp.2.2.2.1⟩)
      (hpath.mono fun _ hp => hp.2.2.2.2.2) hN hσ hzero ht

private lemma relativeHit_abs_ae_ne_top {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {p a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2)
    {Z L : Process Ω} (h : SkewDiffusion P F p a Z L)
    (hreg : ∀ ω, Continuous (fun t => Z t ω) ∧ Continuous (fun t => L t ω) ∧
      L 0 ω = 0 ∧ Monotone (fun t => L t ω) ∧
      ∀ s t, s < t → (∀ v ∈ Ioo s t, Z v ω ≠ 0) → L s ω = L t ω)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime F (liftTime σ))
    (hzero : ∀ᵐ ω ∂P, Z (σ ω) ω = 0) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, relativeHit (fun t ω => |Z t ω|) (Ici r) (liftTime σ) ω ≠ ⊤ := by
  obtain ⟨hZ, hL, hpath, hM, hQ, hN⟩ := h
  have hcZ (ω : Ω) : Continuous (fun t => Z t ω) := (hreg ω).1
  have hcL (ω : Ω) : Continuous (fun t => L t ω) := (hreg ω).2.1
  let M := skewMartingale Z L p
  have hcM (ω : Ω) : Continuous (fun t => M t ω) :=
    ((hcZ ω).sub continuous_const).sub (continuous_const.mul (hcL ω))
  have hsM : StronglyAdapted F M := fun t =>
    ((hZ t).sub ((hZ 0).mono (F.mono (show 0 ≤ t from zero_le)))).sub
      (stronglyMeasurable_const.mul (hL t))
  have hΔM : ∀ᵐ ω ∂P, ∀ s t, L s ω = L t ω → M t ω - M s ω = Z t ω - Z s ω := by
    refine ae_of_all _ fun ω s t hst => ?_
    dsimp only [M, skewMartingale]
    rw [hst]
    ring
  refine finite_skew_exit_of_window_bound (p := p) ha.le hr.le hZ hL hcZ
    (fun ω => ⟨hcL ω, (hreg ω).2.2.1, (hreg ω).2.2.2.1⟩) hσ hzero ?_
  refine ⟨ENNReal.ofReal (∑' j : ℕ, (81 * r * (4 : ℝ) ^ (2 * a)) *
    (r / (2 : ℝ) ^ j) ^ (1 - 2 * a)), ENNReal.ofReal_ne_top, ?_⟩
  intro S R hS hR hSR T K hRT hK hbZ hbL hbM hHit
  exact lintegral_bounded_window_duration_le ha.le ha' hr hZ hL
    (hsM.isStronglyProgressive_of_continuous hcM) hcZ hcL (ae_of_all _ hcM)
    hM hQ hN (ae_of_all _ fun ω => (hreg ω).2.2.2.1)
    (ae_of_all _ fun ω => (hreg ω).2.2.2.2) hΔM
    (hpath.mono fun _ hw => hw.2.2.2.2.2)
    hS hR hSR hRT hHit hK hK hK hbM hbL hbZ

end OMA.S_mo_509412

open OMA.S_mo_509412 in
theorem OMA.solution : type_of% @OMA.S_mo_509412.main := by
  intro Ω m P _ F p a hp _ ha ha' Z L h σ hσ hzero
  exact skew_conclusions_of_finite_exit hp ha h hσ hzero
    (fun _ _ _ h' hreg hσ' hzero' _ hr => relativeHit_abs_ae_ne_top ha ha' h' hreg hσ' hzero' hr)
