import OMAStatements.S_mo_408158

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace OMA.S_mo_408158
noncomputable section

private theorem sm (a : ℝ) : Measurable (shift a) :=
  (show Continuous (shift a) from continuous_id.add continuous_const).measurable

private theorem ev (t : Time) : Measurable (fun x : PathR => x t) :=
  (show Continuous (fun x : PathR => x t) by fun_prop).measurable

@[simp] private theorem undo (a : ℝ) (x : PathR) : shift (-a) (shift a x) = x := by
  ext t
  change x t + a + -a = x t
  ring

@[simp] private theorem undo' (a : ℝ) (x : PathR) : shift a (shift (-a) x) = x := by
  simpa using undo (-a) x

@[simp] private theorem moveInc (a : ℝ) (s t : Time) (x : PathR) :
    inc s t (shift a x) = inc s t x := by
  change x t + a - (x s + a) = x t - x s
  ring

private def moved (a : ℝ) (F : Info) : Info := fun t => (F t).map (shift a)

variable {F : Info} {W : PathR → PathR} {t : Time}

private theorem below (a : ℝ) (h : ∀ s, F s ≤ pathMeas) (s : Time) :
    moved a F s ≤ pathMeas := by
  intro A hA
  have hB : MeasurableSet (shift a ⁻¹' A) := h s _ hA
  simpa [Set.preimage_preimage, Function.comp_def] using hB.preimage (sm (-a))

private theorem elemMeas (h : ∀ s, F s ≤ pathMeas) (hw : Measurable W)
    {H J} (e : Elementary F W t H J) : (∀ r, Measurable (H r)) ∧ Measurable J := by
  induction e with
  | rect s u _ _ A ha c =>
    have ma : MeasurableSet A := h s _ ha
    constructor
    · intro r
      by_cases hr : r ∈ Ioc s u
      · simpa [hr] using (measurable_const (a := c)).indicator ma
      · simp [hr, measurable_const]
    · exact (measurable_const.mul (((ev u).comp hw).sub ((ev s).comp hw))).indicator ma
  | add _ _ ih ik => exact ⟨fun r => (ih.1 r).add (ik.1 r), ih.2.add ik.2⟩

private theorem elemMove (a : ℝ) {H J} (e : Elementary F W t H J) :
    Elementary (moved a F) (W ∘ shift (-a)) t
      (fun r x => H r (shift (-a) x)) (fun x => J (shift (-a) x)) := by
  induction e with
  | rect s u hs hu A ha c =>
    have hb : MeasurableSet[moved a F s] (shift (-a) ⁻¹' A) := by
      change MeasurableSet[F s] (shift a ⁻¹' (shift (-a) ⁻¹' A))
      simpa [Set.preimage_preimage, Function.comp_def] using ha
    exact Elementary.rect s u hs hu _ hb c
  | add _ _ ih ik => exact Elementary.add ih ik

private theorem transport (P : Law) (a : ℝ) (hp : P ∈ diffusions) :
    orbit P a ∈ diffusions := by
  obtain ⟨F,W,σ,hf,hb,hm,hw,hσ,hi⟩ := hp
  let τ : Time × ℝ → ℝ := fun z => σ (z.1, z.2 - a)
  have mt : Measurable τ := hσ.comp (measurable_fst.prodMk (measurable_snd.sub measurable_const))
  have mw := hw.1.comp (sm (-a))
  have mb := below a hb
  refine ⟨moved a F, W ∘ shift (-a), τ, fun _ _ h => MeasurableSpace.map_mono (hf h),
    mb, ?_, ?_, mt, ?_⟩
  · constructor
    · intro r
      constructor
      · intro B hB
        exact ((hm.1 r).1.add (measurable_const (a := a))) hB
      · rw [orbit, ProbabilityMeasure.toMeasure_map,
          memLp_map_measure_iff (ev r).aestronglyMeasurable (sm a).aemeasurable]
        exact (hm.1 r).2.add (memLp_const a)
    · intro s u hsu A ha
      have mi : Measurable (A.indicator (inc s u)) :=
        ((ev u).sub (ev s)).indicator (mb s _ ha)
      rw [orbit, ProbabilityMeasure.toMeasure_map,
        integral_map (sm a).aemeasurable mi.aestronglyMeasurable]
      have eq : (fun x => A.indicator (inc s u) (shift a x)) =
          (shift a ⁻¹' A).indicator (inc s u) := by
        funext x
        by_cases hx : shift a x ∈ A
        · have hy : x ∈ shift a ⁻¹' A := hx
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, moveInc]
        · have hy : x ∉ shift a ⁻¹' A := hx
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]
      rw [eq]
      exact hm.2 s u hsu _ ha
  · refine ⟨mw, ?_, ?_, ?_⟩
    · intro r B hB
      change MeasurableSet[F r] {x | W (shift (-a) (shift a x)) r ∈ B}
      simp only [undo]
      exact hw.2.1 r hB
    · rw [orbit, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (sm a) (s := {x | (W ∘ shift (-a)) x 0 = 0}) (measurableSet_eq_fun ((ev 0).comp mw) measurable_const)]
      simpa [Set.preimage, Function.comp_def] using hw.2.2.1
    · intro s u hsu A ha B hB
      have ma : MeasurableSet A := mb s _ ha
      have mI : Measurable (inc s u) := (ev u).sub (ev s)
      rw [orbit, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (sm a) (ma.inter (hB.preimage (mI.comp mw))),
        Measure.map_apply (sm a) ma]
      simpa [Set.preimage_inter, Set.preimage_preimage, Function.comp_def] using
        hw.2.2.2 s u hsu (shift a ⁻¹' A) ha B hB
  · intro r ε hε
    obtain ⟨H,J,e,hH,hJ⟩ := hi r ε hε
    have em := elemMove a e
    obtain ⟨mH,mJ⟩ := elemMeas mb mw em
    refine ⟨_,_,em,?_,?_⟩
    · refine lt_of_eq_of_lt ?_ hH
      apply lintegral_congr
      intro v
      have mg := mt.comp ((measurable_const (a := v)).prodMk (ev v))
      rw [orbit, ProbabilityMeasure.toMeasure_map,
        lintegral_map (f := fun x : PathR => ENNReal.ofReal ((τ (v, x v) - H v (shift (-a) x))^2))
          (((mg.sub (mH v)).pow_const 2).ennreal_ofReal) (sm a)]
      simp only [undo, τ]
      have hh (x : PathR) : shift a x v - a = x v := add_sub_cancel_right _ _
      simp only [hh]
    · rw [orbit, ProbabilityMeasure.toMeasure_map,
        lintegral_map (f := fun x => ENNReal.ofReal ((inc 0 r x - J (shift (-a) x))^2))
          (((((ev r).sub (ev 0)).sub mJ).pow_const 2).ennreal_ofReal) (sm a)]
      simpa only [undo, moveInc] using hJ

private theorem invariant (P : Law) (a : ℝ) :
    orbit P a ∈ diffusions ↔ P ∈ diffusions := by
  refine ⟨fun h => ?_, transport P a⟩
  have eq : orbit (orbit P a) (-a) = P := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [orbit, ProbabilityMeasure.toMeasure_map, Measure.map_map (sm (-a)) (sm a)]
    have iden : shift (-a) ∘ shift a = id := funext (undo a)
    rw [iden, Measure.map_id]
  exact eq ▸ transport (orbit P a) (-a) h

end
end OMA.S_mo_408158

open OMA.S_mo_408158

theorem OMA.solution : type_of% @OMA.S_mo_408158.main := by
  let : TopologicalSpace Law := orbitTopology
  refine ⟨⟨?_⟩, invariant, ?_⟩
  · unfold orbitTopology
    apply isOpen_iSup_iff.mpr
    intro P
    apply isOpen_coinduced.mpr
    by_cases h : P ∈ diffusions
    · have eq : orbit P ⁻¹' diffusionsᶜ = ∅ := by
        ext a
        simp [invariant, h]
      rw [eq]
      exact isOpen_empty
    · have eq : orbit P ⁻¹' diffusionsᶜ = univ := by
        ext a
        simp [invariant, h]
      rw [eq]
      exact isOpen_univ
  · let P : Law := ⟨Measure.dirac (0 : PathR), inferInstance⟩
    refine ⟨P, fun h => not_isOpen_singleton (0 : ℝ) ?_⟩
    unfold orbitTopology at h
    have ho := isOpen_coinduced.mp (isOpen_iSup_iff.mp h P)
    have eq : orbit P ⁻¹' {P} = {(0 : ℝ)} := by
      ext a
      change orbit P a = P ↔ a = 0
      rw [← ProbabilityMeasure.toMeasure_injective.eq_iff, orbit,
        ProbabilityMeasure.toMeasure_map]
      change (Measure.dirac (0 : PathR)).map (shift a) = Measure.dirac 0 ↔ a = 0
      rw [Measure.map_dirac]
      constructor
      · intro he
        by_contra hn
        have ne : shift a 0 ≠ 0 := by
          intro heq
          apply hn
          simpa [shift] using congrArg (fun x : PathR => x 0) heq
        have he' := congrArg (fun μ : Measure PathR => μ {0}) he
        simp [ne] at he'
      · rintro rfl
        simp [shift]
    rwa [eq] at ho
