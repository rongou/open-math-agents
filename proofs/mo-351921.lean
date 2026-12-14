import OMAStatements.S_mo_351921
import Mathlib

-- Problem: mo-351921
-- Upstream: https://mathoverflow.net/questions/351921
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory ProbabilityTheory


open OMA.S_mo_351921 in
theorem OMA.solution : type_of% @OMA.S_mo_351921.main := by
  intro Ω B _ _ S J _ _ T P _ ζ ψ F hζ hψ hind hG hcov
  have hζb : ∀ b, Measurable (fun ω => ζ ω b) := fun b => (measurable_pi_apply b).comp hζ
  have hI : iIndepFun (fun b ω => ζ ω b) P :=
    IsGaussianProcess.iIndepFun_of_covariance_eq_zero (X := fun b s ω => ζ ω b s) hG
      (fun b s => ((measurable_pi_apply s).comp (hζb b)).aemeasurable) hcov
  have hpi : P.map ζ = Measure.pi (fun b => P.map (fun ω => ζ ω b)) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun b => (hζb b).aemeasurable)).1 hI
  have hprod : P.map (fun ω => (ζ ω, ψ ω)) = (P.map ζ).prod (P.map ψ) :=
    (indepFun_iff_map_prod_eq_prod_map_map hζ.aemeasurable hψ.aemeasurable).1 hind
  have hblock : ∀ b (h : (S b → ℝ) → ℝ), Measurable h →
      (∫ z, h (z b) ∂P.map ζ) = ∫ z, h z ∂P.map (fun ω => ζ ω b) := by
    intro b h hh
    have hm : Measurable (fun z : OMA.S_mo_351921.Field S => h (z b)) :=
      hh.comp (measurable_pi_apply b)
    rw [integral_map hζ.aemeasurable hm.aestronglyMeasurable,
      integral_map (hζb b).aemeasurable hh.aestronglyMeasurable]
  have hrm : ∀ b i, Measurable (restrictField (A := S b) (T b i)) := fun b i =>
    measurable_pi_lambda _ (fun s => measurable_pi_apply _)
  constructor
  · intro hF
    have hex : ∀ b i, ∃ f : (T b i → ℝ) → ℝ, Measurable f ∧
        F b i = f ∘ (fun ω => restrictField (T b i) ((ζ ω + ψ ω) b)) :=
      fun b i => (hF b i).exists_eq_measurable_comp
    choose f hfm hfe using hex
    have hbm : ∀ b, Measurable (blockProduct T f b) := fun b =>
      Finset.measurable_prod _ (fun i _ => (hfm b i).comp (hrm b i))
    have hfpm : Measurable (fieldProduct (blockProduct T f)) :=
      Finset.measurable_prod _ (fun b _ => (hbm b).comp (measurable_pi_apply b))
    have hfe' : ∀ ω, fieldProduct (blockProduct T f) (ζ ω + ψ ω) = ∏ b, ∏ i, F b i ω := by
      intro ω
      simp only [fieldProduct, blockProduct, hfe, Function.comp_apply]
    refine ⟨f, fun b i => ⟨hfm b i, fun ω => by rw [hfe b i]; rfl⟩, hfpm, hfe', ?_, ?_, ?_, ?_, ?_⟩
    · exact (StronglyMeasurable.integral_prod_left' (μ := P.map ζ)
        (f := fun p : Field S × Field S => fieldProduct (blockProduct T f) (p.1 + p.2))
        (hfpm.comp measurable_add).stronglyMeasurable).measurable
    · intro b
      exact (StronglyMeasurable.integral_prod_left' (μ := P.map (fun ω => ζ ω b))
        (f := fun p : (S b → ℝ) × (S b → ℝ) => blockProduct T f b (p.1 + p.2))
        ((hbm b).comp measurable_add).stronglyMeasurable).measurable
    · intro b y
      exact hblock b (fun w => blockProduct T f b (w + y b))
        ((hbm b).comp (measurable_id.add_const _))
    · intro y
      rw [hpi]
      exact integral_fintype_prod_eq_prod (fun b w => blockProduct T f b (w + y b))
    · intro hint
      have h2 : Integrable
          (fun p : Field S × Field S => fieldProduct (blockProduct T f) (p.1 + p.2))
          ((P.map ζ).prod (P.map ψ)) := by
        have hm : Measurable
            (fun p : Field S × Field S => fieldProduct (blockProduct T f) (p.1 + p.2)) :=
          hfpm.comp measurable_add
        rw [← hprod, integrable_map_measure hm.aestronglyMeasurable
          (hζ.prodMk hψ).aemeasurable]
        convert hint using 1
        funext ω
        exact hfe' ω
      exact h2.prod_left_ae
  · intro hF
    have hex : ∀ b i, ∃ k : (T b i → ℝ) × (T b i → ℝ) → ℝ, Measurable k ∧
        F b i = k ∘ (fun ω => (restrictField (T b i) (ζ ω b), restrictField (T b i) (ψ ω b))) :=
      fun b i => (hF b i).exists_eq_measurable_comp
    choose k hkm hke using hex
    let K : (b : B) → ((S b → ℝ) × (S b → ℝ)) → ℝ := fun b p =>
      ∏ i, k b i (restrictField (T b i) p.1, restrictField (T b i) p.2)
    have hKm : ∀ b, Measurable (K b) := fun b =>
      Finset.measurable_prod _ (fun i _ => (hkm b i).comp
        (((hrm b i).comp measurable_fst).prodMk ((hrm b i).comp measurable_snd)))
    have hKe : ∀ b ω, K b (ζ ω b, ψ ω b) = ∏ i, F b i ω := by
      intro b ω
      simp only [K, hke, Function.comp_apply]
    have hGKm : Measurable (globalKernel K) :=
      Finset.measurable_prod _ (fun b _ => (hKm b).comp
        (((measurable_pi_apply b).comp measurable_fst).prodMk
          ((measurable_pi_apply b).comp measurable_snd)))
    have hGKe : ∀ ω, globalKernel K (ζ ω, ψ ω) = ∏ b, ∏ i, F b i ω := fun ω =>
      Finset.prod_congr rfl fun b _ => hKe b ω
    refine ⟨K, fun b => ⟨hKm b, hKe b⟩, hGKm, hGKe, ?_, ?_, ?_, ?_, ?_⟩
    · exact (StronglyMeasurable.integral_prod_left' (μ := P.map ζ)
        hGKm.stronglyMeasurable).measurable
    · intro b
      exact (StronglyMeasurable.integral_prod_left' (μ := P.map (fun ω => ζ ω b))
        (hKm b).stronglyMeasurable).measurable
    · intro b y
      exact hblock b (fun w => K b (w, y b)) ((hKm b).comp (measurable_id.prodMk measurable_const))
    · intro y
      rw [hpi]
      exact integral_fintype_prod_eq_prod (fun b w => K b (w, y b))
    · intro hint
      have h2 : Integrable (globalKernel K) ((P.map ζ).prod (P.map ψ)) := by
        rw [← hprod, integrable_map_measure hGKm.aestronglyMeasurable (hζ.prodMk hψ).aemeasurable]
        convert hint using 1
        funext ω
        exact hGKe ω
      exact h2.prod_left_ae
