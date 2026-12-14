import OMAStatements.S_mo_416593

/- Crux: For every universe u, let R = AddCommGrpCat.of (ULift.{u} ℤ).
   Then ¬ IsZero (((AlgebraicTopology.singularHomologyFunctor Ab.{u} 1).obj R).obj
     (TopCat.of (ULift.{u} Circle))).
   The lift of an edge to the real covering of Circle defines its endpoint
   displacement. On every singular triangle the three displacements telescope. -/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open Set Topology Manifold Complex
open scoped Simplicial ContDiff Topology ComplexConjugate
open OMA.S_mo_416593 (Euclidean IntegralHomologyIso HasSmoothBundleRestriction SmoothFiberBundle)

namespace OMA.Mo416593

universe u

noncomputable section

private abbrev Coeff : Ab.{u} := AddCommGrpCat.of (ULift.{u} ℤ)

private abbrev circleSet : SSet.{u} := TopCat.toSSet.obj (TopCat.of (ULift.{u} Circle))

private abbrev Simplex (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

private abbrev vertex {n : ℕ} (i : Fin (n + 1)) : Simplex n :=
  stdSimplex.vertex i

private theorem exists_circleLift {n : ℕ} (s : C(Simplex n, Circle)) :
    ∃ l : C(Simplex n, ℝ), Circle.exp ∘ l = s := by
  let hc := convex_stdSimplex ℝ (Fin (n + 1))
  letI : ContractibleSpace (Simplex n) := hc.contractibleSpace ⟨_, (vertex 0).property⟩
  letI : LocallyPathConnectedSpace (Simplex n) := hc.locallyPathConnectedSpace _
  obtain ⟨r, hr⟩ := Circle.exp_surjective (s (vertex 0))
  obtain ⟨l, ⟨_, hl⟩, _⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts s (vertex 0) r hr
  exact ⟨l, hl⟩

private def circleLift {n : ℕ} (s : C(Simplex n, Circle)) : C(Simplex n, ℝ) :=
  (exists_circleLift s).choose

private theorem circleLift_spec {n : ℕ} (s : C(Simplex n, Circle)) :
    Circle.exp ∘ circleLift s = s :=
  (exists_circleLift s).choose_spec

private theorem displacement_eq (s : C(Simplex 1, Circle)) (l : C(Simplex 1, ℝ))
    (hl : Circle.exp ∘ l = s) :
    circleLift s (vertex 1) - circleLift s (vertex 0) = l (vertex 1) - l (vertex 0) := by
  let c := circleLift s (vertex 0) - l (vertex 0)
  have hc : Circle.exp c = 1 := by
    have h := congr_fun (circleLift_spec s) (vertex 0)
    have h' := congr_fun hl (vertex 0)
    change Circle.exp (circleLift s (vertex 0)) = _ at h
    change Circle.exp (l (vertex 0)) = _ at h'
    rw [show c = circleLift s (vertex 0) + -l (vertex 0) by simp [c, sub_eq_add_neg],
      Circle.exp_add, Circle.exp_neg, h, h', mul_inv_cancel]
  have he : (fun x => l x + c) = (circleLift s : Simplex 1 → ℝ) := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq
      (l.continuous.add continuous_const) (circleLift s).continuous _ (vertex 0)
    · change l (vertex 0) + c = circleLift s (vertex 0)
      dsimp [c]
      ring
    · funext x
      change Circle.exp (l x + c) = Circle.exp (circleLift s x)
      rw [Circle.exp_add, hc, mul_one]
      exact (congr_fun hl x).trans (congr_fun (circleLift_spec s) x).symm
  have h₀ := congr_fun he (vertex 0)
  have h₁ := congr_fun he (vertex 1)
  linarith

private def simplexEquiv (n : ℕ) :
    circleSet.{u}.obj (Opposite.op ⦋n⦌) ≃ C(Simplex n, Circle) :=
  ((TopCat.of (ULift.{u} Circle)).toSSetObjEquiv _).trans
    ((Homeomorph.refl _).continuousMapCongr Homeomorph.ulift)

private def simplexMap {n : ℕ} (s : circleSet.{u}.obj (Opposite.op ⦋n⦌)) :
    C(Simplex n, Circle) :=
  simplexEquiv n s

private theorem simplexMap_face {n : ℕ} (i : Fin (n + 2))
    (s : circleSet.{u}.obj (Opposite.op ⦋n + 1⦌)) :
    simplexMap (circleSet.{u}.δ i s) =
      (simplexMap s).comp ⟨_, stdSimplex.continuous_map (SimplexCategory.δ i)⟩ := by
  rfl

private def displacement (s : circleSet.{u}.obj (Opposite.op ⦋1⦌)) : ℝ :=
  circleLift (simplexMap s) (vertex 1) - circleLift (simplexMap s) (vertex 0)

private def scalarHom (r : ℝ) : Coeff.{u} ⟶ AddCommGrpCat.of (ULift.{u} ℝ) :=
  AddCommGrpCat.ofHom
    { toFun := fun k => ULift.up (k.down • r)
      map_zero' := by apply ULift.ext; exact zero_zsmul _
      map_add' := fun _ _ => ULift.ext _ _ (add_zsmul ..) }

private def winding : (circleSet.{u}.chainComplex Coeff.{u}).X 1 ⟶ AddCommGrpCat.of (ULift.{u} ℝ) :=
  Sigma.desc (fun s => scalarHom (displacement s))

private theorem winding_ι (s : circleSet.{u}.obj (Opposite.op ⦋1⦌)) :
    circleSet.{u}.ιChainComplex (R := Coeff.{u}) s ≫ winding = scalarHom (displacement s) := by
  exact Sigma.ι_desc _ _

private theorem displacement_face (s : circleSet.{u}.obj (Opposite.op ⦋2⦌)) (i : Fin 3) :
    displacement (circleSet.{u}.δ i s) =
      circleLift (simplexMap s) (vertex (i.succAbove 1)) -
        circleLift (simplexMap s) (vertex (i.succAbove 0)) := by
  let e : C(Simplex 1, Simplex 2) := ⟨_, stdSimplex.continuous_map (SimplexCategory.δ i)⟩
  have h := displacement_eq (simplexMap (circleSet.{u}.δ i s)) ((circleLift (simplexMap s)).comp e)
    (by rw [simplexMap_face]; funext x; exact congr_fun (circleLift_spec (simplexMap s)) (e x))
  rw [displacement, h]
  change (circleLift (simplexMap s)) (stdSimplex.map (SimplexCategory.δ i) (vertex 1)) -
    (circleLift (simplexMap s)) (stdSimplex.map (SimplexCategory.δ i) (vertex 0)) = _
  rw [stdSimplex.map_vertex, stdSimplex.map_vertex]
  rfl

private theorem winding_boundary : (circleSet.{u}.chainComplex Coeff.{u}).d 2 1 ≫ winding = 0 := by
  apply SSet.chainComplex_hom_ext
  intro s
  rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, comp_zero, Fin.sum_univ_three]
  simp only [Preadditive.zsmul_comp, winding_ι]
  apply AddCommGrpCat.hom_ext
  ext k
  change (-1 : ℤ) ^ (0 : ℕ) • (k.down • displacement (circleSet.{u}.δ 0 s)) +
    (-1 : ℤ) ^ (1 : ℕ) • (k.down • displacement (circleSet.{u}.δ 1 s)) +
    (-1 : ℤ) ^ (2 : ℕ) • (k.down • displacement (circleSet.{u}.δ 2 s)) = 0
  rw [displacement_face, displacement_face, displacement_face]
  have h₀ : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
  have h₁ : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := rfl
  have h₂ : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
  have h₃ : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
  have h₄ : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := rfl
  have h₅ : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
  rw [h₀, h₁, h₂, h₃, h₄, h₅]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  ring

private def liftedLoop : C(Simplex 1, ℝ) :=
  ⟨fun x => 2 * Real.pi * x.val 1, continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)⟩

private def loopMap : C(Simplex 1, Circle) :=
  (⟨Circle.exp, Circle.isCoveringMap_exp.continuous⟩ : C(ℝ, Circle)).comp liftedLoop

private def loopSimplex : circleSet.{u}.obj (Opposite.op ⦋1⦌) :=
  (simplexEquiv 1).symm loopMap

private theorem loop_cycle :
    circleSet.{u}.ιChainComplex (R := Coeff.{u}) loopSimplex ≫ (circleSet.{u}.chainComplex Coeff.{u}).d 1 0 = 0 := by
  have h : circleSet.{u}.δ (0 : Fin 2) loopSimplex = circleSet.{u}.δ (1 : Fin 2) loopSimplex := by
    apply (simplexEquiv 0).injective
    change simplexMap _ = simplexMap _
    rw [simplexMap_face, simplexMap_face]
    apply ContinuousMap.ext
    intro x
    rw [Subsingleton.elim x (vertex (n := 0) 0)]
    have hl : simplexMap loopSimplex.{u} = loopMap := Equiv.apply_symm_apply _ _
    change simplexMap loopSimplex (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) (vertex 0)) =
      simplexMap loopSimplex (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) (vertex 0))
    rw [hl, stdSimplex.map_vertex, stdSimplex.map_vertex]
    have h₀ : (SimplexCategory.δ (0 : Fin 2)) (0 : Fin 1) = 1 := rfl
    have h₁ : (SimplexCategory.δ (1 : Fin 2)) (0 : Fin 1) = 0 := rfl
    rw [h₀, h₁]
    change Circle.exp (liftedLoop (vertex 1)) = Circle.exp (liftedLoop (vertex 0))
    have h₂ : liftedLoop (vertex 1) = 2 * Real.pi := by simp [liftedLoop, vertex]
    have h₃ : liftedLoop (vertex 0) = 0 := by simp [liftedLoop, vertex, Pi.single_apply]
    rw [h₂, h₃, Circle.exp_two_pi, Circle.exp_zero]
  rw [SSet.ιChainComplex_d, Fin.sum_univ_two]
  simp [h]

private theorem loop_winding :
    circleSet.{u}.ιChainComplex (R := Coeff.{u}) loopSimplex ≫ winding ≠ 0 := by
  rw [winding_ι]
  intro h
  have hz := congrArg ULift.down (DFunLike.congr_fun (AddCommGrpCat.hom_ext_iff.mp h) (ULift.up 1))
  change (1 : ℤ) • displacement loopSimplex = 0 at hz
  have hl : simplexMap loopSimplex.{u} = loopMap := Equiv.apply_symm_apply _ _
  have hd : displacement loopSimplex = 2 * Real.pi := by
    unfold displacement
    rw [hl, displacement_eq loopMap liftedLoop rfl]
    norm_num [liftedLoop, vertex, Pi.single_apply]
  rw [one_zsmul, hd] at hz
  linarith [Real.pi_pos]

private theorem circle_homology_nonzero :
    ¬ IsZero (((singularHomologyFunctor Ab.{u} 1).obj Coeff.{u}).obj (TopCat.of (ULift.{u} Circle))) := by
  intro hz
  let K := circleSet.{u}.chainComplex Coeff.{u}
  let c : Coeff.{u} ⟶ (K.sc 1).cycles := K.liftCycles' (circleSet.{u}.ιChainComplex (R := Coeff.{u}) loopSimplex) 0
    (show (ComplexShape.down ℕ).Rel 1 0 by rfl) loop_cycle
  have hb : (K.sc 1).toCycles ≫ (K.sc 1).iCycles ≫ winding = 0 := by
    have hp : (ComplexShape.down ℕ).prev 1 = 2 := (ComplexShape.down ℕ).prev_eq'
      (show (ComplexShape.down ℕ).Rel 2 1 by rfl)
    have hf (j : ℕ) (hj : j = 2) : K.d j 1 ≫ winding = 0 := by
      subst j
      exact winding_boundary
    exact (ShortComplex.toCycles_i_assoc (K.sc 1) winding).trans (hf _ hp)
  let d := (K.sc 1).descHomology ((K.sc 1).iCycles ≫ winding) hb
  have hd : d = 0 := (show IsZero (K.homology 1) from hz).eq_of_src _ _
  apply loop_winding
  calc
    _ = (c ≫ (K.sc 1).iCycles) ≫ winding :=
      congrArg (fun q => q ≫ winding)
        (HomologicalComplex.liftCycles_i K _ 0
          ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 by rfl)) loop_cycle).symm
    _ = c ≫ (K.sc 1).homologyπ ≫ d :=
      (Category.assoc _ _ _).trans (congrArg (fun q => c ≫ q) (ShortComplex.π_descHomology _ _ _).symm)
    _ = 0 := by
      change c ≫ (K.sc 1).homologyπ ≫ d = 0
      calc
        _ = c ≫ (K.sc 1).homologyπ ≫ 0 := congrArg (fun q => c ≫ (K.sc 1).homologyπ ≫ q) hd
        _ = 0 := by simp only [comp_zero]



private abbrev model (d : ℕ) := 𝓘(ℝ, Euclidean d)

private def pulledCharts {A B H : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace H] [ChartedSpace H A] (e : B ≃ₜ A) : ChartedSpace H B where
  atlas := e.transOpenPartialHomeomorph '' atlas H A
  chartAt x := e.transOpenPartialHomeomorph (chartAt H (e x))
  mem_chart_source x := mem_chart_source H (e x)
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas H (e x))

private theorem pulled_transition {A B H : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace H] (e : B ≃ₜ A) (c d : OpenPartialHomeomorph A H) :
    (e.transOpenPartialHomeomorph c).symm.trans (e.transOpenPartialHomeomorph d) =
      c.symm.trans d := by
  apply OpenPartialHomeomorph.ext
  · intro x
    change d (e (e.symm (c.symm x))) = _
    rw [e.apply_symm_apply]
    rfl
  · intro x
    change c (e (e.symm (d.symm x))) = _
    rw [e.apply_symm_apply]
    rfl
  · ext x
    change (x ∈ c.target ∧ e (e.symm (c.symm x)) ∈ d.source) ↔ _
    rw [e.apply_symm_apply]
    rfl

private theorem pulledManifold {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {d : ℕ} [ChartedSpace (Euclidean d) A] [IsManifold (model d) ∞ A] (e : B ≃ₜ A) :
    letI := pulledCharts (H := Euclidean d) e
    IsManifold (model d) ∞ B := by
  letI := pulledCharts (H := Euclidean d) e
  refine IsManifold.mk' _ _ _ (gr := ⟨?_⟩)
  rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
  rw [pulled_transition]
  exact (contDiffGroupoid ∞ (model d)).compatible hc hc'

private theorem pulledMaximal {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {d : ℕ} [ChartedSpace (Euclidean d) A] (e : B ≃ₜ A)
    (c : OpenPartialHomeomorph A (Euclidean d))
    (hc : c ∈ IsManifold.maximalAtlas (model d) ∞ A) :
    letI := pulledCharts (H := Euclidean d) e
    e.transOpenPartialHomeomorph c ∈ IsManifold.maximalAtlas (model d) ∞ B := by
  letI := pulledCharts (H := Euclidean d) e
  apply mem_maximalAtlas_iff.mpr
  rintro _ ⟨c', hc', rfl⟩
  rw [pulled_transition, pulled_transition]
  exact mem_maximalAtlas_iff.mp hc c' hc'

private def pulledDiffeo {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {d : ℕ} [ChartedSpace (Euclidean d) A] (e : B ≃ₜ A) :
    letI := pulledCharts (H := Euclidean d) e
    B ≃ₘ⟮model d, model d⟯ A := by
  letI := pulledCharts (H := Euclidean d) e
  refine ⟨e.toEquiv, ?_, ?_⟩
  · intro x
    rw [contMDiffAt_iff]
    refine ⟨e.continuous.continuousAt, ?_⟩
    have hh := (contMDiffAt_iff.mp (contMDiffAt_id (n := ∞) (I := model d) (x := e x))).2
    have hfun : (extChartAt (model d) (e x) ∘ e ∘ (extChartAt (model d) x).symm) =
        (extChartAt (model d) (e x) ∘ id ∘ (extChartAt (model d) (e x)).symm) := by
      funext z
      change extChartAt (model d) (e x) (e (e.symm ((extChartAt (model d) (e x)).symm z))) = _
      rw [e.apply_symm_apply]
      rfl
    change ContDiffWithinAt ℝ ∞
      (extChartAt (model d) (e x) ∘ e ∘ (extChartAt (model d) x).symm)
      (range (model d)) (extChartAt (model d) (e x) (e x))
    rw [hfun]
    exact hh
  · intro x
    rw [contMDiffAt_iff]
    refine ⟨e.symm.continuous.continuousAt, ?_⟩
    have hh := (contMDiffAt_iff.mp (contMDiffAt_id (n := ∞) (I := model d) (x := x))).2
    have he : e (e.symm x) = x := e.apply_symm_apply x
    have hfun : (extChartAt (model d) (e.symm x) ∘ e.symm ∘ (extChartAt (model d) x).symm) =
        (extChartAt (model d) x ∘ id ∘ (extChartAt (model d) x).symm) := by
      funext z
      change extChartAt (model d) (e (e.symm x)) (e (e.symm ((extChartAt (model d) x).symm z))) = _
      rw [he, e.apply_symm_apply]
      rfl
    change ContDiffWithinAt ℝ ∞
      (extChartAt (model d) (e.symm x) ∘ e.symm ∘ (extChartAt (model d) x).symm)
      (range (model d)) (extChartAt (model d) x x)
    rw [hfun]
    exact hh

private theorem pulledEmbedding {A B A' B' : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace A'] [TopologicalSpace B']
    {a b : ℕ} [ChartedSpace (Euclidean a) A] [ChartedSpace (Euclidean b) B]
    (ea : A' ≃ₜ A) (eb : B' ≃ₜ B) {f : A → B}
    (hf : IsSmoothEmbedding (model a) (model b) ∞ f)
    {g : A' → B'} (hg : ∀ x, eb (g x) = f (ea x)) :
    letI := pulledCharts (H := Euclidean a) ea
    letI := pulledCharts (H := Euclidean b) eb
    IsSmoothEmbedding (model a) (model b) ∞ g := by
  letI := pulledCharts (H := Euclidean a) ea
  letI := pulledCharts (H := Euclidean b) eb
  obtain ⟨⟨F, _, _, hi⟩, ht⟩ := hf
  constructor
  · refine ⟨F, inferInstance, inferInstance, fun x => ?_⟩
    let h := hi (ea x)
    apply IsImmersionAtOfComplement.mk_of_charts h.equiv
      (ea.transOpenPartialHomeomorph h.domChart) (eb.transOpenPartialHomeomorph h.codChart)
    · exact h.mem_domChart_source
    · change eb (g x) ∈ h.codChart.source
      rw [hg]
      exact h.mem_codChart_source
    · exact pulledMaximal ea _ h.domChart_mem_maximalAtlas
    · exact pulledMaximal eb _ h.codChart_mem_maximalAtlas
    · intro y hy
      change eb (g y) ∈ h.codChart.source
      rw [hg]
      exact h.source_subset_preimage_source hy
    · intro z hz
      change (h.codChart.extend (model b))
          (eb (g (ea.symm ((h.domChart.extend (model a)).symm z)))) = _
      rw [hg, ea.apply_symm_apply]
      exact h.writtenInCharts hz
  · have hh : g = eb.symm ∘ f ∘ ea := by
      funext x
      change g x = eb.symm (f (ea x))
      rw [← hg, eb.symm_apply_apply]
    rw [hh]
    exact (eb.symm.isEmbedding.comp ht).comp ea.isEmbedding


private def eucl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (h : Module.finrank ℝ E = d) :
    E ≃L[ℝ] Euclidean d :=
  ContinuousLinearEquiv.ofFinrankEq (h.trans finrank_euclideanSpace_fin.symm)

private def c2 : ℂ ≃L[ℝ] Euclidean 2 := eucl Complex.finrank_real_complex

private def c4 : (ℂ × ℂ) ≃L[ℝ] Euclidean 4 :=
  eucl (by simp [Module.finrank_prod, Complex.finrank_real_complex])

private def c3 : (ℂ × ℝ) ≃L[ℝ] Euclidean 3 :=
  eucl (by simp [Module.finrank_prod, Complex.finrank_real_complex])

private def r2 : (ℝ × ℝ) ≃L[ℝ] Euclidean 2 :=
  eucl (by simp [Module.finrank_prod])

private def phase (a : ℂ) : ℂ := a / (‖a‖ : ℂ)

private theorem phase_norm {a : ℂ} (ha : a ≠ 0) : ‖phase a‖ = 1 := by
  rw [phase, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a),
    div_self (norm_ne_zero_iff.mpr ha)]

private theorem phase_mul_conj {a : ℂ} (ha : a ≠ 0) : phase a * conj (phase a) = 1 := by
  rw [Complex.mul_conj', phase_norm ha]
  norm_num

private theorem phase_ne_neg_one {a : ℂ} (ha : a ∈ slitPlane) : phase a ≠ -1 := by
  intro h
  have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (slitPlane_ne_zero ha)
  have hh := (div_eq_iff hn).mp h
  simp only [neg_one_mul] at hh
  have hi := congrArg Complex.im hh
  have hr := congrArg Complex.re hh
  simp only [neg_im, ofReal_im, neg_zero] at hi
  simp only [neg_re, ofReal_re] at hr
  exact (mem_slitPlane_iff.mp ha).elim (fun h => by linarith [norm_nonneg a]) (fun h => h hi)

private theorem phase_eq_neg_one {a : ℂ} (ha : a ≠ 0) (hs : a ∉ slitPlane) : phase a = -1 := by
  have hm : ¬ 0 < a.re ∧ a.im = 0 := by simpa [mem_slitPlane_iff] using hs
  have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ha
  apply (div_eq_iff hn).2
  have hreal : a = (a.re : ℂ) := by apply Complex.ext <;> simp [hm.2]
  have habs : ‖a‖ = -a.re := by
    nth_rw 1 [hreal]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (le_of_not_gt hm.1)]
  rw [habs, neg_one_mul, ofReal_neg, neg_neg]
  exact hreal

private def project (a w : ℂ) : ℂ := (w + phase a * conj w) / 2

private theorem project_fixed {a : ℂ} (ha : a ≠ 0) (w : ℂ) :
    phase a * conj (project a w) = project a w := by
  simp only [project, map_div₀, map_add, map_mul, map_ofNat, conj_conj]
  rw [← mul_div_assoc]
  congr 1
  rw [mul_add, ← mul_assoc, phase_mul_conj ha, one_mul, add_comm]

private theorem project_at_I_of_phase {a : ℂ} (ha : phase a = -1) :
    project a I = I := by
  rw [project, ha, conj_I]
  ring

private def domain : TopologicalSpace.Opens (ℂ × ℂ) :=
  ⟨{p | p.1 ≠ 0 ∧ (p.1 ∈ slitPlane ∨ p.2.im ≠ 0)},
    (isOpen_ne.preimage continuous_fst).inter
      ((isOpen_slitPlane.preimage continuous_fst).union
        (isOpen_ne.preimage (continuous_im.comp continuous_snd)))⟩

private theorem domain_nonempty : Nonempty domain :=
  ⟨⟨(1, 0), one_ne_zero, Or.inl (by simp [mem_slitPlane_iff])⟩⟩

private instance : Nonempty domain := domain_nonempty

private def blow (x : domain) : ℂ := project x.val.1 x.val.2

private theorem phase_contDiffAt {a : ℂ} (ha : a ≠ 0) :
    ContDiffAt ℝ ∞ phase a := by
  have hn := (contDiffAt_inv ℝ (norm_ne_zero_iff.mpr ha) (n := ∞)).comp a
    (contDiffAt_norm ℝ ha)
  have h := Complex.ofRealCLM.contDiff.contDiffAt.comp a hn
  have he : phase = fun z : ℂ => z * ((‖z‖⁻¹ : ℝ) : ℂ) := by
    funext z
    rw [phase, div_eq_mul_inv, Complex.ofReal_inv]
  rw [he]
  exact contDiffAt_id.mul h

private theorem project_contDiffAt (p : ℂ × ℂ) (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => project p.1 p.2) p := by
  have h₁ := (phase_contDiffAt hp).comp p (contDiffAt_fst (𝕜 := ℝ) (n := ∞))
  have h₂ := Complex.conjCLE.contDiff.contDiffAt.comp p (contDiffAt_snd (𝕜 := ℝ) (n := ∞))
  exact ((contDiffAt_snd.add (h₁.mul h₂))).div_const 2

private def xCoord (p : domain) : Euclidean 4 := c4 (p : ℂ × ℂ)

private theorem xCoord_open : IsOpenEmbedding xCoord :=
  c4.toHomeomorph.isOpenEmbedding.comp (IsOpen.isOpenEmbedding_subtypeVal domain.isOpen)

private local instance : ChartedSpace (Euclidean 4) domain := xCoord_open.singletonChartedSpace

private local instance : IsManifold (model 4) ∞ domain := xCoord_open.isManifold_singleton

private theorem yCoord_open : IsOpenEmbedding c2 := c2.toHomeomorph.isOpenEmbedding

private local instance : ChartedSpace (Euclidean 2) ℂ := yCoord_open.singletonChartedSpace

private local instance : IsManifold (model 2) ∞ ℂ := yCoord_open.isManifold_singleton

private theorem blow_smooth : ContMDiff (model 4) (model 2) ∞ blow := by
  apply ContMDiff.of_comp_isOpenEmbedding yCoord_open
  have h : ContMDiffOn (model 4) (model 2) ∞ (fun z : Euclidean 4 =>
      c2 (project (c4.symm z).1 (c4.symm z).2)) (range xCoord) := by
    apply ContDiffOn.contMDiffOn
    rintro _ ⟨x, rfl⟩
    apply ContDiffAt.contDiffWithinAt
    apply c2.contDiff.contDiffAt.comp
    have hx : (c4.symm (xCoord x)).1 ≠ 0 := by simpa [xCoord] using x.property.1
    exact (project_contDiffAt _ hx).comp (xCoord x) c4.symm.contDiff.contDiffAt
  have he : (c2 ∘ blow) = (fun z : Euclidean 4 => c2 (project (c4.symm z).1 (c4.symm z).2)) ∘ xCoord := by
    funext x
    simp [xCoord, blow]
  rw [he]
  exact h.comp_contMDiff (contMDiff_isOpenEmbedding (I := model 4) xCoord_open) (fun x => mem_range_self x)

private def blowMap : C(domain, ℂ) := ⟨blow, blow_smooth.continuous⟩

private abbrev closedBase : Set ℂ := {0}
private abbrev openBase : Set ℂ := {0}ᶜ
private abbrev closedSource : Set domain := blowMap ⁻¹' closedBase
private abbrev openSource : Set domain := blowMap ⁻¹' openBase

private def openBaseOpens : TopologicalSpace.Opens ℂ :=
  ⟨openBase, isClosed_singleton.isOpen_compl⟩

private def openSourceOpens : TopologicalSpace.Opens domain :=
  ⟨openSource, openBaseOpens.isOpen.preimage blowMap.continuous⟩

private def normal (a : ℂ) : ℂ := (1 + phase a) * I

private theorem normal_ne_zero {a : ℂ} (ha : a ∈ slitPlane) : normal a ≠ 0 :=
  mul_ne_zero (fun h => phase_ne_neg_one ha (by linear_combination h)) I_ne_zero

private theorem normal_anti {a : ℂ} (ha : a ≠ 0) : phase a * conj (normal a) = -normal a := by
  simp only [normal, map_mul, map_add, map_one, conj_I]
  rw [← mul_assoc, mul_add, mul_one, phase_mul_conj ha]
  ring

private theorem closedSource_slit (x : closedSource) : x.val.val.1 ∈ slitPlane := by
  by_contra h
  have hw := x.val.property.2.resolve_left h
  have hp := phase_eq_neg_one x.val.property.1 h
  have hz : project x.val.val.1 x.val.val.2 = 0 := x.property
  rw [project, hp, neg_one_mul, ← sub_eq_add_neg, div_eq_zero_iff] at hz
  have hw' := congrArg Complex.im (sub_eq_zero.mp (hz.resolve_right (by norm_num)))
  simp only [conj_im] at hw'
  exact hw (by linarith)

private theorem fraction_real {w d : ℂ} (hd : d ≠ 0) {z : ℂ}
    (hw : z * conj w = -w) (hh : z * conj d = -d) :
    Complex.im (w / d) = 0 := by
  have hcross : conj w * d = w * conj d := by
    linear_combination (norm := ring) (conj w) * hh - (conj d) * hw
  have hq : conj (w / d) = w / d := by
    rw [map_div₀]
    exact (div_eq_div_iff ((map_ne_zero (starRingEnd ℂ)).2 hd) hd).2 hcross
  have hi := congrArg Complex.im hq
  simp only [conj_im] at hi
  linarith

private theorem project_zero_iff {a w : ℂ} (ha : a ∈ slitPlane) :
    project a w = 0 ↔ ∃ t : ℝ, w = (t : ℂ) * normal a := by
  constructor
  · intro h
    have hh : phase a * conj w = -w := by
      have he : w + phase a * conj w = 0 :=
        (div_eq_zero_iff.mp h).resolve_right (by norm_num)
      linear_combination he
    have hi := fraction_real (normal_ne_zero ha) hh (normal_anti (slitPlane_ne_zero ha))
    refine ⟨(w / normal a).re, ?_⟩
    have he : ((w / normal a).re : ℂ) = w / normal a := by
      apply Complex.ext <;> simp [hi]
    rw [he, div_mul_cancel₀ _ (normal_ne_zero ha)]
  · rintro ⟨t, rfl⟩
    unfold project
    simp only [map_mul, conj_ofReal]
    rw [← mul_left_comm, normal_anti (slitPlane_ne_zero ha)]
    ring

private def closedModel : TopologicalSpace.Opens (ℂ × ℝ) :=
  ⟨{p | p.1 ∈ slitPlane}, isOpen_slitPlane.preimage continuous_fst⟩

private def closedForward (x : closedSource) : closedModel :=
  ⟨(x.val.val.1, (x.val.val.2 / normal x.val.val.1).re), closedSource_slit x⟩

private def closedBackward (x : closedModel) : closedSource :=
  ⟨⟨(x.val.1, (x.val.2 : ℂ) * normal x.val.1), slitPlane_ne_zero x.property,
      Or.inl x.property⟩, (project_zero_iff x.property).2 ⟨_, rfl⟩⟩

private theorem phase_continuousAt {a : ℂ} (ha : a ≠ 0) : ContinuousAt phase a :=
  (phase_contDiffAt ha).continuousAt

private theorem normal_contDiffAt {a : ℂ} (ha : a ≠ 0) : ContDiffAt ℝ ∞ normal a :=
  (contDiffAt_const.add (phase_contDiffAt ha)).mul contDiffAt_const

private def closedEquiv : closedSource ≃ₜ closedModel where
  toFun := closedForward
  invFun := closedBackward
  left_inv x := by
    obtain ⟨t, ht⟩ := (project_zero_iff (closedSource_slit x)).1 x.property
    apply Subtype.ext
    apply Subtype.ext
    change (x.val.val.1, (((x.val.val.2 / normal x.val.val.1).re : ℝ) : ℂ) *
      normal x.val.val.1) = x.val.val
    conv_lhs => rw [ht, mul_div_cancel_right₀ _ (normal_ne_zero (closedSource_slit x)), ofReal_re]
    exact Prod.ext rfl ht.symm
  right_inv x := by
    apply Subtype.ext
    change (x.val.1, (((x.val.2 : ℂ) * normal x.val.1) / normal x.val.1).re) = x.val
    rw [mul_div_cancel_right₀ _ (normal_ne_zero x.property), ofReal_re]
  continuous_toFun := by
    apply Continuous.subtype_mk
    have ha : Continuous (fun x : closedSource => x.val.val.1) :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hw : Continuous (fun x : closedSource => x.val.val.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact ha.prodMk (continuous_re.comp (hw.div
      (continuous_iff_continuousAt.mpr fun x =>
        (normal_contDiffAt x.val.property.1).continuousAt.comp (f := fun x : closedSource => x.val.val.1) (g := normal) ha.continuousAt)
      (fun x => normal_ne_zero (closedSource_slit x))))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have ha : Continuous (fun x : closedModel => x.val.1) :=
      continuous_fst.comp continuous_subtype_val
    have ht : Continuous (fun x : closedModel => x.val.2) :=
      continuous_snd.comp continuous_subtype_val
    exact ha.prodMk ((continuous_ofReal.comp ht).mul
      (continuous_iff_continuousAt.mpr fun x =>
        (normal_contDiffAt (slitPlane_ne_zero x.property)).continuousAt.comp (f := fun x : closedModel => x.val.1) (g := normal) ha.continuousAt))

private def openModel : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨{p | 0 < p.1}, isOpen_lt continuous_const continuous_fst⟩

private def linePhase (v : ℂ) : ℂ := v / conj v

private theorem linePhase_norm {v : ℂ} (hv : v ≠ 0) : ‖linePhase v‖ = 1 := by
  rw [linePhase, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hv)]

private theorem positive_mul_phase {z : ℂ} (hz : ‖z‖ = 1) {r : ℝ} (hr : 0 < r) :
    phase ((r : ℂ) * z) = z := by
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [phase, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hz, mul_one]
  apply (div_eq_iff hn).2
  ring

private theorem phase_of_project {a w : ℂ} (ha : a ≠ 0) (hv : project a w ≠ 0) :
    phase a = linePhase (project a w) :=
  (eq_div_iff ((map_ne_zero (starRingEnd ℂ)).2 hv)).2 (project_fixed ha w)

private theorem project_phase_eq {a v : ℂ} (hv : v ≠ 0) (ha : phase a = linePhase v) (t : ℝ) :
    project a (v * (1 + (t : ℂ) * I)) = v := by
  have hcv : conj v ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hv
  simp only [project, ha, linePhase, map_mul, map_add, map_one, conj_I, conj_ofReal]
  field_simp
  ring

private theorem point_mem_domain {a w : ℂ} (ha : a ≠ 0) (h : project a w ≠ 0) :
    (a,w) ∈ domain := by
  refine ⟨ha, ?_⟩
  by_contra! hw
  apply h
  have hi : w.im = 0 := hw.2
  have hw' : conj w = w := by apply Complex.ext <;> simp [hi]
  rw [project, phase_eq_neg_one ha hw.1, hw']
  ring

private theorem normalized_re {a w : ℂ} (ha : a ≠ 0) (hv : project a w ≠ 0) :
    (w / project a w).re = 1 := by
  let v := project a w
  have he : (w + linePhase v * conj w) / 2 = v := by
    change (w + linePhase (project a w) * conj w) / 2 = project a w
    rw [← phase_of_project ha hv]
    rfl
  have hv' : v ≠ 0 := hv
  have hcv : conj v ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hv'
  have hq : w / v + conj (w / v) = 2 := by
    rw [map_div₀]
    have hh : w + v / conj v * conj w = v * 2 := (div_eq_iff (by norm_num)).mp he
    field_simp [hv', hcv] at hh ⊢
    linear_combination hh
  have hh := congrArg Complex.re hq
  simp only [add_re, conj_re] at hh
  norm_num at hh
  exact (show (w / v).re = 1 by linarith)

private def openForward (x : openSource) : openBase × openModel :=
  (⟨blow x.val, x.property⟩,
    ⟨(‖x.val.val.1‖, (x.val.val.2 / blow x.val).im), norm_pos_iff.mpr x.val.property.1⟩)

private def openBackward (x : openBase × openModel) : openSource := by
  have hv : x.1.val ≠ 0 := x.1.property
  let a := (x.2.val.1 : ℂ) * linePhase x.1.val
  let w := x.1.val * (1 + (x.2.val.2 : ℂ) * I)
  have h : project a w = x.1.val :=
    project_phase_eq hv (positive_mul_phase (linePhase_norm hv) x.2.property) _
  have ha : a ≠ 0 := mul_ne_zero (by exact_mod_cast (show 0 < x.2.val.1 from x.2.property).ne')
    (div_ne_zero hv ((map_ne_zero (starRingEnd ℂ)).2 hv))
  exact ⟨⟨(a, w), point_mem_domain ha (h ▸ hv)⟩, show project a w ≠ 0 by rwa [h]⟩

private theorem openBackward_project (x : openBase × openModel) :
    blow (openBackward x).val = x.1.val :=
  project_phase_eq x.1.property (positive_mul_phase (linePhase_norm x.1.property) x.2.property) _

private def openEquiv : openSource ≃ₜ openBase × openModel where
  toFun := openForward
  invFun := openBackward
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · change (‖x.val.val.1‖ : ℂ) * linePhase (blow x.val) = x.val.val.1
      change (‖x.val.val.1‖ : ℂ) * linePhase (project x.val.val.1 x.val.val.2) = x.val.val.1
      rw [← phase_of_project x.val.property.1 x.property, phase]
      have hn : (‖x.val.val.1‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr x.val.property.1
      field_simp
    · let v := blow x.val
      let w := x.val.val.2
      change v * (1 + ((w / v).im : ℂ) * I) = w
      have he : 1 + ((w / v).im : ℂ) * I = w / v := by
        have hr := normalized_re x.val.property.1 x.property
        apply Complex.ext <;> simp [show (w / v).re = 1 from hr]
      rw [he, mul_comm v, div_mul_cancel₀ _ (show v ≠ 0 from x.property)]
  right_inv x := by
    have hpr := openBackward_project x
    apply Prod.ext
    · exact Subtype.ext hpr
    · apply Subtype.ext
      apply Prod.ext
      · change ‖(x.2.val.1 : ℂ) * linePhase x.1.val‖ = x.2.val.1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 < x.2.val.1 from x.2.property).le,
          linePhase_norm x.1.property, mul_one]
      · change ((x.1.val * (1 + (x.2.val.2 : ℂ) * I)) / blow (openBackward x).val).im = x.2.val.2
        rw [hpr, mul_comm, mul_div_cancel_right₀ _ x.1.property]
        simp
  continuous_toFun := by
    have hf := blowMap.continuous.comp (continuous_subtype_val : Continuous (Subtype.val : openSource → domain))
    apply Continuous.prodMk
    · exact hf.subtype_mk _
    · apply Continuous.subtype_mk
      have hp : Continuous (fun x : openSource => x.val.val) :=
        continuous_subtype_val.comp continuous_subtype_val
      exact ((continuous_norm.comp (continuous_fst.comp hp))).prodMk
        (continuous_im.comp ((continuous_snd.comp hp).div hf (fun x => x.property)))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hv : Continuous (fun x : openBase × openModel => x.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hrt : Continuous (fun x : openBase × openModel => x.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have hq := hv.div (Complex.continuous_conj.comp hv) (fun x => (map_ne_zero (starRingEnd ℂ)).2 (show x.1.val ≠ 0 from x.1.property))
    exact ((continuous_ofReal.comp (continuous_fst.comp hrt)).mul hq).prodMk
      (hv.mul (continuous_const.add ((continuous_ofReal.comp (continuous_snd.comp hrt)).mul continuous_const)))


private abbrev homology (n : ℕ) := (singularHomologyFunctor Ab.{u} n).obj Coeff.{u}

private theorem map_homotopic {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {p q : C(A, B)} (h : p.Homotopic q) (n : ℕ) :
    (homology n).map (TopCat.ofHom p) = (homology n).map (TopCat.ofHom q) := by
  obtain ⟨H⟩ := h
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (show TopCat.Homotopy (TopCat.ofHom p) (TopCat.ofHom q) from H) Coeff.{u} n

private theorem homologyIso_of_inverse {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (p : C(A, B)) (q : C(B, A))
    (hA : (q.comp p).Homotopic (ContinuousMap.id A))
    (hB : (p.comp q).Homotopic (ContinuousMap.id B)) :
    IntegralHomologyIso p := by
  intro n
  change IsIso ((homology n).map (TopCat.ofHom p))
  refine ⟨⟨(homology n).map (TopCat.ofHom q), ?_, ?_⟩⟩
  · rw [← Functor.map_comp]
    exact (map_homotopic hA n).trans ((homology n).map_id (TopCat.of A))
  · rw [← Functor.map_comp]
    exact (map_homotopic hB n).trans ((homology n).map_id (TopCat.of B))

private def homeomorphMap {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) : C(A, B) := ⟨e, e.continuous⟩

private theorem homologyIso_of_homeomorph {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) : IntegralHomologyIso (homeomorphMap e) :=
  homologyIso_of_inverse (homeomorphMap e) (homeomorphMap e.symm)
    e.toHomotopyEquiv.left_inv e.toHomotopyEquiv.right_inv

private theorem homologyIso_fst (A F : Type u) [TopologicalSpace A] [TopologicalSpace F]
    [ContractibleSpace F] : IntegralHomologyIso (ContinuousMap.fst : C(A × F, A)) := by
  obtain ⟨c, ⟨H⟩⟩ := id_nullhomotopic F
  let q : C(A, A × F) := (ContinuousMap.id A).prodMk (ContinuousMap.const A c)
  apply homologyIso_of_inverse _ q
  · refine ⟨?_⟩
    have h := ContinuousMap.Homotopy.prodMk
      (ContinuousMap.Homotopy.refl (ContinuousMap.fst : C(A × F, A)))
      (H.symm.compContinuousMap (ContinuousMap.snd : C(A × F, F)))
    have h₁ : (ContinuousMap.fst : C(A × F, A)).prodMk
        ((ContinuousMap.const F c).comp ContinuousMap.snd) =
        q.comp ContinuousMap.fst := rfl
    have h₂ : (ContinuousMap.fst : C(A × F, A)).prodMk
        ((ContinuousMap.id F).comp ContinuousMap.snd) =
        ContinuousMap.id (A × F) := rfl
    exact h₁ ▸ h₂ ▸ h
  · exact ContinuousMap.Homotopic.refl _

private theorem homologyIso_comp {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (p : C(A, B)) (q : C(B, C))
    (hp : IntegralHomologyIso p) (hq : IntegralHomologyIso q) :
    IntegralHomologyIso (q.comp p) := by
  intro n
  letI := hp n
  letI := hq n
  change IsIso ((homology n).map (TopCat.ofHom p ≫ TopCat.ofHom q))
  rw [Functor.map_comp]
  infer_instance

private theorem contractible_homology_zero (B : Type u) [TopologicalSpace B] [ContractibleSpace B] :
    IsZero ((homology 1).obj (TopCat.of B)) := by
  obtain ⟨h⟩ := ContractibleSpace.hequiv_unit B
  let e := h.trans ((Homeomorph.ulift.symm : Unit ≃ₜ ULift.{u} Unit).toHomotopyEquiv)
  haveI hh : IsIso ((homology 1).map (TopCat.ofHom e.toFun)) :=
    homologyIso_of_inverse _ _ e.left_inv e.right_inv 1
  exact (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace Ab.{u}
    1 Coeff.{u} (TopCat.of (ULift.{u} Unit)) (by decide)).of_iso (asIso ((homology 1).map (TopCat.ofHom e.toFun)))

private theorem isZero_of_continuous_retract {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (i : C(A, B)) (r : C(B, A)) (h : r.comp i = ContinuousMap.id A)
    (hz : IsZero ((homology 1).obj (TopCat.of B))) :
    IsZero ((homology 1).obj (TopCat.of A)) := by
  let F := homology 1
  have h' : F.map (TopCat.ofHom i) ≫ F.map (TopCat.ofHom r) = 𝟙 _ := by
    rw [← Functor.map_comp]
    exact (congrArg (fun f => F.map (TopCat.ofHom f)) h).trans (F.map_id (TopCat.of A))
  have hz' : 𝟙 (F.obj (TopCat.of A)) = 0 := by
    rw [← h', hz.eq_of_tgt (F.map (TopCat.ofHom i)) 0, zero_comp]
  exact (IsZero.iff_id_eq_zero _).2 hz'

private theorem one_slit : (1 : ℂ) ∈ slitPlane := by simp [mem_slitPlane_iff]

private instance : ContractibleSpace closedModel := by
  change ContractibleSpace ((Prod.fst : ℂ × ℝ → ℂ) ⁻¹' slitPlane : Set (ℂ × ℝ))
  have he : (Prod.fst : ℂ × ℝ → ℂ) ⁻¹' slitPlane = slitPlane ×ˢ (univ : Set ℝ) := by ext p; simp
  rw [he]
  exact (Complex.starConvex_one_slitPlane.prod
    (convex_univ.starConvex (mem_univ (0 : ℝ)))).contractibleSpace
      ⟨(1, 0), one_slit, mem_univ _⟩

private instance : ContractibleSpace openModel := by
  change ContractibleSpace ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Set.Ioi 0 : Set (ℝ × ℝ))
  have h : IsLinearMap ℝ (Prod.fst : ℝ × ℝ → ℝ) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact (convex_halfSpace_gt h 0).contractibleSpace ⟨(1, 0), by norm_num⟩

private instance : ConnectedSpace domain := by
  let s : Set (ℂ × ℂ) := slitPlane ×ˢ univ
  have hs : s ⊆ (domain : Set (ℂ × ℂ)) :=
    fun _ x => ⟨slitPlane_ne_zero x.1, Or.inl x.1⟩
  have hd : Dense (slitPlane : Set ℂ) :=
    ((dense_compl_singleton (0 : ℝ)).preimage Complex.isOpenMap_im).mono
      (fun x hx => mem_slitPlane_iff.mpr (Or.inr hx))
  have hd' : Dense (((↑) : domain → ℂ × ℂ) ⁻¹' s) :=
    (hd.prod dense_univ).preimage (IsOpen.isOpenEmbedding_subtypeVal domain.isOpen).isOpenMap
  have hc : IsConnected s :=
    (Complex.starConvex_one_slitPlane.isPathConnected one_slit).isConnected.prod
      isConnected_univ
  have hi : IsInducing ((↑) : domain → ℂ × ℂ) := IsInducing.subtypeVal
  have he : ((↑) : domain → ℂ × ℂ) '' (((↑) : domain → ℂ × ℂ) ⁻¹' s) = s := by
    exact image_preimage_eq_of_subset (by simpa using hs)
  have hc' : IsPreconnected (((↑) : domain → ℂ × ℂ) ⁻¹' s) :=
    hi.isPreconnected_image.mp (by rw [he]; exact hc.isPreconnected)
  exact { toNonempty := domain_nonempty
          isPreconnected_univ := hd'.closure_eq ▸ hc'.closure }

private theorem circleIn_mem (z : Circle) : ((z : ℂ), I) ∈ domain := by
  refine ⟨?_, Or.inr (by simp)⟩
  have hz := Circle.norm_coe z
  intro h
  change (z : ℂ) = 0 at h
  rw [h, norm_zero] at hz
  exact zero_ne_one hz

private def circleIn : C(Circle, domain) :=
  ⟨fun z => ⟨(z.val, I), circleIn_mem z⟩,
    (continuous_subtype_val.prodMk continuous_const).subtype_mk circleIn_mem⟩

private theorem circleOut_mem (x : domain) : phase x.val.1 ∈ Submonoid.unitSphere ℂ :=
  mem_sphere_zero_iff_norm.mpr (phase_norm x.property.1)

private def circleOut : C(domain, Circle) :=
  ⟨fun x => ⟨phase x.val.1, circleOut_mem x⟩,
    (continuous_iff_continuousAt.mpr fun x =>
      (phase_continuousAt x.property.1).comp
        (continuous_fst.comp (continuous_subtype_val : Continuous ((↑) : domain → ℂ × ℂ))).continuousAt).subtype_mk
        circleOut_mem⟩

private theorem circle_retract : circleOut.comp circleIn = ContinuousMap.id Circle := by
  ext x
  change phase x.val = x.val
  simp [phase, Circle.norm_coe]

private instance : Unique closedBase :=
  ⟨⟨0, rfl⟩, fun x => Subtype.ext x.property⟩

private def closedProduct : closedSource ≃ₜ closedBase × closedModel :=
  closedEquiv.trans (Homeomorph.prodUnique closedModel closedBase).symm |>.trans
    (Homeomorph.prodComm closedModel closedBase)

private theorem closed_homology : IntegralHomologyIso (blowMap.restrictPreimage closedBase) := by
  have h : blowMap.restrictPreimage closedBase =
      ContinuousMap.fst.comp (homeomorphMap closedProduct) := by
    apply ContinuousMap.ext
    intro x
    exact Subsingleton.elim _ _
  rw [h]
  exact homologyIso_comp _ _ (homologyIso_of_homeomorph closedProduct) (homologyIso_fst _ _)

private theorem open_homology : IntegralHomologyIso (blowMap.restrictPreimage openBase) := by
  change IntegralHomologyIso (ContinuousMap.fst.comp (homeomorphMap openEquiv))
  exact homologyIso_comp _ _ (homologyIso_of_homeomorph openEquiv) (homologyIso_fst _ _)

private def liftMap {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (p : C(A, B)) : C(ULift.{u} A, ULift.{u} B) :=
  ⟨fun x => ⟨p x.down⟩, continuous_uliftUp.comp (p.continuous.comp continuous_uliftDown)⟩

private theorem lift_blow_homology_fails : ¬ IntegralHomologyIso (liftMap.{u} blowMap) := by
  intro h
  haveI := h 1
  letI : ContractibleSpace (ULift.{u} ℂ) :=
    (Homeomorph.ulift : ULift.{u} ℂ ≃ₜ ℂ).contractibleSpace
  have hz : IsZero ((homology 1).obj (TopCat.of (ULift.{u} domain))) :=
    (contractible_homology_zero (ULift.{u} ℂ)).of_iso
      (asIso ((homology 1).map (TopCat.ofHom (liftMap.{u} blowMap))))
  have hr : (liftMap.{u} circleOut).comp (liftMap.{u} circleIn) =
      ContinuousMap.id (ULift.{u} Circle) := by
    apply ContinuousMap.ext
    intro x
    apply ULift.ext
    exact DFunLike.congr_fun circle_retract x.down
  exact circle_homology_nonzero.{u}
    (isZero_of_continuous_retract (liftMap.{u} circleIn) (liftMap.{u} circleOut) hr hz)


private def topDiffeo {A : Type u} [TopologicalSpace A] {d : ℕ}
    [ChartedSpace (Euclidean d) A] (U : TopologicalSpace.Opens A)
    (hU : ∀ x : A, x ∈ U) : U ≃ₘ⟮model d, model d⟯ A where
  toEquiv := ⟨Subtype.val, fun x => ⟨x, hU x⟩, fun _ => rfl, fun _ => rfl⟩
  contMDiff_toFun := contMDiff_subtype_val
  contMDiff_invFun :=
    (ContMDiff.subtypeVal_comp_iff U (fun x => ⟨x, hU x⟩)).mp contMDiff_id

private theorem bundle_of_diffeo {A B F : Type u}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace F]
    {a b d : ℕ} [ChartedSpace (Euclidean a) A] [ChartedSpace (Euclidean b) B]
    [ChartedSpace (Euclidean d) F] [T2Space F] [SecondCountableTopology F] [Nonempty F]
    [IsManifold (model d) ∞ F] (p : C(A, B))
    (e : A ≃ₘ⟮model a, (model b).prod (model d)⟯ B × F)
    (he : ∀ x : A, (e x).1 = p x) : SmoothFiberBundle (a := a) (b := b) p := by
  refine ⟨F, d, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun y => ?_⟩
  let U : TopologicalSpace.Opens B := ⊤
  let V : TopologicalSpace.Opens A := ⟨p ⁻¹' (U : Set B), U.isOpen.preimage p.continuous⟩
  refine ⟨U, Set.mem_univ y, ?_⟩
  let eU := topDiffeo (d := b) U (fun _ => Set.mem_univ _)
  let eV := topDiffeo (d := a) V (fun _ => Set.mem_univ _)
  refine ⟨(eV.trans e).trans (eU.symm.prodCongr (Diffeomorph.refl (model d) F ∞)), ?_⟩
  intro x
  exact he x.val

private def openModelCoord (x : openModel) : Euclidean 2 := r2 x.val

private theorem openModelCoord_open : IsOpenEmbedding openModelCoord :=
  r2.toHomeomorph.isOpenEmbedding.comp (IsOpen.isOpenEmbedding_subtypeVal openModel.isOpen)

private local instance : Nonempty openModel := ⟨⟨(1, 0), show (0 : ℝ) < 1 by norm_num⟩⟩

private local instance : ChartedSpace (Euclidean 2) openModel :=
  openModelCoord_open.singletonChartedSpace

private local instance : IsManifold (model 2) ∞ openModel := openModelCoord_open.isManifold_singleton

private def closedModelCoord (x : closedModel) : Euclidean 3 := c3 x.val

private theorem closedModelCoord_open : IsOpenEmbedding closedModelCoord :=
  c3.toHomeomorph.isOpenEmbedding.comp (IsOpen.isOpenEmbedding_subtypeVal closedModel.isOpen)

private local instance : Nonempty closedModel := ⟨⟨(1, 0), one_slit⟩⟩

private local instance : ChartedSpace (Euclidean 3) closedModel :=
  closedModelCoord_open.singletonChartedSpace

private local instance : IsManifold (model 3) ∞ closedModel :=
  closedModelCoord_open.isManifold_singleton

private def closedSourceCoord (x : closedSource) : Euclidean 3 := closedModelCoord (closedEquiv x)

private theorem closedSourceCoord_open : IsOpenEmbedding closedSourceCoord :=
  closedModelCoord_open.comp closedEquiv.isOpenEmbedding

private local instance : Nonempty closedSource := ⟨closedBackward ⟨(1, 0), one_slit⟩⟩

private local instance : ChartedSpace (Euclidean 3) closedSource :=
  closedSourceCoord_open.singletonChartedSpace

private local instance : IsManifold (model 3) ∞ closedSource :=
  closedSourceCoord_open.isManifold_singleton

private local instance : Subsingleton (Euclidean 0) := inferInstance

private local instance : Unique (Euclidean 0) := uniqueOfSubsingleton 0

private def closedBaseCoord : closedBase ≃ₜ Euclidean 0 := Homeomorph.homeomorphOfUnique closedBase (Euclidean 0)

private local instance : ChartedSpace (Euclidean 0) closedBase :=
  closedBaseCoord.isOpenEmbedding.singletonChartedSpace

private local instance : IsManifold (model 0) ∞ closedBase :=
  closedBaseCoord.isOpenEmbedding.isManifold_singleton

private def closedDiffeo :
    closedSource ≃ₘ⟮model 3, (model 0).prod (model 3)⟯ closedBase × closedModel where
  toEquiv := closedProduct.toEquiv
  contMDiff_toFun := by
    change ContMDiff _ _ _ (fun x => ((default : closedBase), closedEquiv x))
    apply contMDiff_const.prodMk
    apply ContMDiff.of_comp_isOpenEmbedding closedModelCoord_open
    exact contMDiff_isOpenEmbedding closedSourceCoord_open
  contMDiff_invFun := by
    apply ContMDiff.of_comp_isOpenEmbedding closedSourceCoord_open
    have hc : closedSourceCoord ∘ ⇑closedProduct.symm =
        closedModelCoord ∘ (Prod.snd : closedBase × closedModel → closedModel) := by
      funext x
      change closedModelCoord (closedEquiv (closedEquiv.symm x.2)) = closedModelCoord x.2
      simp
    change ContMDiff _ _ _ (closedSourceCoord ∘ ⇑closedProduct.symm)
    rw [hc]
    exact (contMDiff_isOpenEmbedding closedModelCoord_open).comp contMDiff_snd

private theorem closedBase_embedding : IsSmoothEmbedding (model 0) (model 2) ∞
    (Subtype.val : closedBase → ℂ) := by
  constructor
  · let e := closedBaseCoord.isOpenEmbedding.toOpenPartialHomeomorph closedBaseCoord
    let e' := yCoord_open.toOpenPartialHomeomorph c2
    have he : e ∈ IsManifold.maximalAtlas (model 0) ∞ closedBase :=
      IsManifold.subset_maximalAtlas (show e ∈ ({e} : Set _) from mem_singleton _)
    have he' : e' ∈ IsManifold.maximalAtlas (model 2) ∞ ℂ :=
      IsManifold.subset_maximalAtlas (show e' ∈ ({e'} : Set _) from mem_singleton _)
    refine ⟨Euclidean 2, inferInstance, inferInstance, fun x => ?_⟩
    let L : (Euclidean 0 × Euclidean 2) ≃L[ℝ] Euclidean 2 :=
      ContinuousLinearEquiv.uniqueProd ℝ (Euclidean 2) (Euclidean 0)
    apply IsImmersionAtOfComplement.mk_of_charts L e e' (by simp [e]) (by simp [e']) he he'
      (by simp [e'])
    intro z _
    have hz : z = 0 := Subsingleton.elim _ _
    have hv : ((e.extend (model 0)).symm z : ℂ) = 0 := ((e.extend (model 0)).symm z).property
    change c2 ((e.extend (model 0)).symm z : ℂ) = L (z, 0)
    rw [hv, hz, map_zero]
    exact (map_zero L).symm
  · exact IsEmbedding.subtypeVal

private theorem div_contDiffAt_real {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} {x : E} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hx : g x ≠ 0) : ContDiffAt ℝ ∞ (fun y => f y / g y) x := by
  have h := ((contDiffAt_inv ℂ hx (n := ∞)).restrict_scalars ℝ).comp x hg
  have he : (fun y => f y / g y) = (fun y => f y * (Inv.inv ∘ g) y) := by
    funext y
    exact div_eq_mul_inv _ _
  rw [he]
  exact hf.mul h

private theorem domain_val_smooth :
    ContMDiff (model 4) 𝓘(ℝ, ℂ × ℂ) ∞ (Subtype.val : domain → ℂ × ℂ) := by
  have h := c4.symm.contDiff.contMDiff.comp
    (contMDiff_isOpenEmbedding (I := model 4) xCoord_open (n := ∞))
  exact h.congr (fun x => (c4.symm_apply_apply x.val).symm)

private theorem base_val_smooth :
    ContMDiff (model 2) 𝓘(ℝ, ℂ) ∞ (id : ℂ → ℂ) := by
  have h := c2.symm.contDiff.contMDiff.comp
    (contMDiff_isOpenEmbedding (I := model 2) yCoord_open (n := ∞))
  exact h.congr (fun x => (c2.symm_apply_apply x).symm)

private theorem openModel_val_smooth :
    ContMDiff (model 2) 𝓘(ℝ, ℝ × ℝ) ∞ (Subtype.val : openModel → ℝ × ℝ) := by
  have h := r2.symm.contDiff.contMDiff.comp
    (contMDiff_isOpenEmbedding (I := model 2) openModelCoord_open (n := ∞))
  exact h.congr (fun x => (r2.symm_apply_apply x.val).symm)

private local instance : ChartedSpace (Euclidean 4) openSource :=
  inferInstanceAs (ChartedSpace (Euclidean 4) openSourceOpens)

private local instance : ChartedSpace (Euclidean 2) openBase :=
  inferInstanceAs (ChartedSpace (Euclidean 2) openBaseOpens)

private def openDiffeo :
    openSourceOpens ≃ₘ⟮model 4, (model 2).prod (model 2)⟯ openBaseOpens × openModel where
  toEquiv := openEquiv.toEquiv
  contMDiff_toFun := by
    change ContMDiff (model 4) ((model 2).prod (model 2)) ∞
      (openForward : openSourceOpens → openBaseOpens × openModel)
    apply ContMDiff.prodMk
    · apply (ContMDiff.subtypeVal_comp_iff openBaseOpens _).mp
      exact blow_smooth.comp (contMDiff_subtype_val (U := openSourceOpens))
    · apply ContMDiff.of_comp_isOpenEmbedding openModelCoord_open
      have hs : ContMDiff (model 4) 𝓘(ℝ, ℂ × ℂ) ∞
          (fun x : openSourceOpens => x.val.val) :=
        domain_val_smooth.comp (contMDiff_subtype_val (U := openSourceOpens))
      intro x
      have hn := (contDiffAt_norm (n := ∞) ℝ x.val.property.1).comp x.val.val contDiffAt_fst
      have hd := div_contDiffAt_real (contDiffAt_snd (𝕜 := ℝ))
        (project_contDiffAt x.val.val x.val.property.1) x.property
      have hi := Complex.imCLM.contDiff.contDiffAt.comp x.val.val hd
      have hr := r2.contDiff.contDiffAt.comp x.val.val (hn.prodMk hi)
      have hh := hr.contMDiffAt.comp x (hs x)
      exact hh
  contMDiff_invFun := by
    change ContMDiff _ _ _ (openBackward : openBaseOpens × openModel → openSourceOpens)
    apply (ContMDiff.subtypeVal_comp_iff openSourceOpens _).mp
    apply ContMDiff.of_comp_isOpenEmbedding xCoord_open
    have hv : ContMDiff ((model 2).prod (model 2)) 𝓘(ℝ, ℂ) ∞
        (fun x : openBaseOpens × openModel => x.1.val) :=
      base_val_smooth.comp ((contMDiff_subtype_val (U := openBaseOpens)).comp contMDiff_fst)
    have hf : ContMDiff ((model 2).prod (model 2)) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun x : openBaseOpens × openModel => x.2.val) :=
      openModel_val_smooth.comp contMDiff_snd
    have hp := hv.prodMk_space hf
    intro x
    let z := (x.1.val, x.2.val)
    have hcv : conj z.1 ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 x.1.property
    have hq := div_contDiffAt_real (contDiffAt_fst (𝕜 := ℝ))
      (Complex.conjCLE.contDiff.contDiffAt.comp z contDiffAt_fst) hcv
    have h₁ : ContDiffAt ℝ ∞ (fun t : ℂ × (ℝ × ℝ) =>
        (t.2.1 : ℂ) * linePhase t.1) z := by
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z
        (contDiffAt_fst.comp z contDiffAt_snd)).mul hq
    have h₂ : ContDiffAt ℝ ∞ (fun t : ℂ × (ℝ × ℝ) =>
        t.1 * (1 + (t.2.2 : ℂ) * I)) z :=
      contDiffAt_fst.mul (contDiffAt_const.add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp z
          (contDiffAt_snd.comp z contDiffAt_snd)).mul contDiffAt_const))
    have h := c4.contDiff.contDiffAt.comp z (h₁.prodMk h₂)
    have hh := h.contMDiffAt.comp x (hp x)
    exact hh


private def flattenSource : Set domain := {x | x.val.1 ∈ slitPlane}

private def flattenTarget : Set (Euclidean 4) := {z | (c4.symm z).1 ∈ slitPlane}

private def flatten (x : domain) : Euclidean 4 :=
  c4 (x.val.1, x.val.2 / normal x.val.1)

private def unflattenRaw (z : Euclidean 4) : ℂ × ℂ :=
  ((c4.symm z).1, (c4.symm z).2 * normal (c4.symm z).1)

private def unflatten (z : Euclidean 4) : domain := by
  classical
  exact if h : z ∈ flattenTarget then
    ⟨unflattenRaw z, slitPlane_ne_zero h, Or.inl h⟩
  else ⟨(1, 0), one_ne_zero, Or.inl one_slit⟩

private theorem unflatten_val {z : Euclidean 4} (hz : z ∈ flattenTarget) :
    (unflatten z).val = unflattenRaw z := by simp [unflatten, hz]

private theorem flatten_smooth :
    ContMDiffOn (model 4) (model 4) ∞ flatten flattenSource := by
  intro x hx
  have h := div_contDiffAt_real (contDiffAt_snd (𝕜 := ℝ))
    ((normal_contDiffAt x.property.1).comp x.val contDiffAt_fst) (normal_ne_zero hx)
  have h' := c4.contDiff.contDiffAt.comp x.val (contDiffAt_fst.prodMk h)
  exact (h'.contMDiffAt.comp x (domain_val_smooth x)).contMDiffWithinAt

private theorem unflatten_smooth :
    ContMDiffOn (model 4) (model 4) ∞ unflatten flattenTarget := by
  let e := xCoord_open.toOpenPartialHomeomorph xCoord
  have h : ContMDiffOn (model 4) (model 4) ∞ (c4 ∘ unflattenRaw) flattenTarget := by
    apply ContDiffOn.contMDiffOn
    intro z hz
    have h₁ := (contDiffAt_fst (n := ∞)).comp z c4.symm.contDiff.contDiffAt
    have h₂ := (contDiffAt_snd (n := ∞)).comp z c4.symm.contDiff.contDiffAt
    exact (c4.contDiff.contDiffAt.comp z (h₁.prodMk
      (h₂.mul ((normal_contDiffAt (slitPlane_ne_zero hz)).comp z h₁)))).contDiffWithinAt
  have hr : MapsTo (c4 ∘ unflattenRaw) flattenTarget (range xCoord) := by
    intro z hz
    exact ⟨unflatten z, congrArg c4 (unflatten_val hz)⟩
  have h' := (contMDiffOn_isOpenEmbedding_symm (I := model 4) xCoord_open (n := ∞)).comp h hr
  apply h'.congr
  intro z hz
  have hs : c4 (unflattenRaw z) = xCoord (unflatten z) := (congrArg c4 (unflatten_val hz)).symm
  exact ((congrArg e.symm hs).trans
    (xCoord_open.toOpenPartialHomeomorph_left_inv xCoord (x := unflatten z))).symm

private def flattenChart : OpenPartialHomeomorph domain (Euclidean 4) where
  toFun := flatten
  invFun := unflatten
  source := flattenSource
  target := flattenTarget
  map_source' := by
    intro x hx
    change (c4.symm (c4 (x.val.1, x.val.2 / normal x.val.1))).1 ∈ slitPlane
    rwa [c4.symm_apply_apply]
  map_target' := by intro z hz; change (unflatten z).val.1 ∈ slitPlane; rw [unflatten_val hz]; exact hz
  left_inv' := by
    intro x hx
    have hz : flatten x ∈ flattenTarget := by
      change (c4.symm (c4 (x.val.1, x.val.2 / normal x.val.1))).1 ∈ slitPlane
      rwa [c4.symm_apply_apply]
    apply Subtype.ext
    rw [unflatten_val hz]
    unfold unflattenRaw flatten
    rw [c4.symm_apply_apply, div_mul_cancel₀ _ (normal_ne_zero hx)]
  right_inv' := by
    intro z hz
    unfold flatten
    rw [unflatten_val hz]
    unfold unflattenRaw
    rw [mul_div_cancel_right₀ _ (normal_ne_zero hz)]
    change c4 (c4.symm z) = z
    exact c4.apply_symm_apply z
  continuousOn_toFun := flatten_smooth.continuousOn
  continuousOn_invFun := unflatten_smooth.continuousOn
  open_source := isOpen_slitPlane.preimage (continuous_fst.comp continuous_subtype_val)
  open_target := isOpen_slitPlane.preimage (continuous_fst.comp c4.symm.continuous)

private def flattenLinear : (Euclidean 3 × ℝ) ≃L[ℝ] Euclidean 4 :=
  ((((c3.symm.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans
    (ContinuousLinearEquiv.prodAssoc ℝ ℂ ℝ ℝ)).trans
    ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr Complex.equivRealProdCLM.symm)).trans c4)

private theorem flattenLinear_apply (a : ℂ) (t : ℝ) :
    flattenLinear (c3 (a, t), 0) = c4 (a, (t : ℂ)) := by
  change c4 ((c3.symm (c3 (a, t))).1, Complex.equivRealProdCLM.symm
    ((c3.symm (c3 (a, t))).2, 0)) = _
  simp [Complex.equivRealProdCLM_symm_apply]

private theorem closedSource_embedding : IsSmoothEmbedding (model 3) (model 4) ∞
    (Subtype.val : closedSource → domain) := by
  constructor
  · let e := closedSourceCoord_open.toOpenPartialHomeomorph closedSourceCoord
    have he : e ∈ IsManifold.maximalAtlas (model 3) ∞ closedSource :=
      IsManifold.subset_maximalAtlas (show e ∈ ({e} : Set _) from mem_singleton _)
    have hf : flattenChart ∈ IsManifold.maximalAtlas (model 4) ∞ domain :=
      flattenChart.mem_maximalAtlas_of_contMDiffOn flatten_smooth unflatten_smooth
    refine ⟨ℝ, inferInstance, inferInstance, fun x => ?_⟩
    apply IsImmersionAtOfComplement.mk_of_charts flattenLinear e flattenChart
      (by simp [e]) (closedSource_slit x) he hf (fun x _ => closedSource_slit x)
    intro z hz
    have hz' : z ∈ e.target := by
      simpa [OpenPartialHomeomorph.extend_target, model] using hz
    let x : closedSource := e.symm z
    have hx : closedSourceCoord x = z := e.right_inv hz'
    change flatten x.val = flattenLinear (z, 0)
    rw [← hx]
    change c4 (x.val.val.1, x.val.val.2 / normal x.val.val.1) =
      flattenLinear (c3 (x.val.val.1, (x.val.val.2 / normal x.val.val.1).re), 0)
    rw [flattenLinear_apply]
    obtain ⟨t, ht⟩ := (project_zero_iff (closedSource_slit x)).1 x.property
    rw [ht, mul_div_cancel_right₀ _ (normal_ne_zero (closedSource_slit x)), ofReal_re]
  · exact IsEmbedding.subtypeVal
private theorem closed_bundle : HasSmoothBundleRestriction (dx := 4) (dy := 2) blowMap closedBase := by
  refine ⟨3, 0, inferInstance, inferInstance, ?_⟩
  exact ⟨inferInstance, inferInstance, closedSource_embedding, closedBase_embedding,
    bundle_of_diffeo _ closedDiffeo (fun _ => Subsingleton.elim _ _)⟩

private theorem open_bundle : HasSmoothBundleRestriction (dx := 4) (dy := 2) blowMap openBase := by
  refine ⟨4, 2, inferInstanceAs (ChartedSpace (Euclidean 4) openSourceOpens),
    inferInstanceAs (ChartedSpace (Euclidean 2) openBaseOpens), ?_⟩
  exact ⟨inferInstanceAs (IsManifold (model 4) ∞ openSourceOpens),
    inferInstanceAs (IsManifold (model 2) ∞ openBaseOpens),
    IsSmoothEmbedding.of_opens openSourceOpens, IsSmoothEmbedding.of_opens openBaseOpens,
    bundle_of_diffeo _ openDiffeo (fun _ => rfl)⟩

private def pieces : Fin 2 → Set ℂ := Fin.cases closedBase (fun _ => openBase)

private theorem pieces_cover : ⋃ i, pieces i = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  by_cases hy : y = 0
  · exact mem_iUnion.mpr ⟨0, hy⟩
  · exact mem_iUnion.mpr ⟨1, hy⟩

private theorem pieces_disjoint : Pairwise (fun i j => Disjoint (pieces i) (pieces j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact disjoint_compl_right
  · exact disjoint_compl_left
  · exact (hij rfl).elim

private theorem pieces_locallyClosed (i : Fin 2) : IsLocallyClosed (pieces i) := by
  fin_cases i
  · exact (isClosed_singleton (x := (0 : ℂ))).isLocallyClosed
  · exact openBaseOpens.isOpen.isLocallyClosed

private theorem pieces_bundles (i : Fin 2) :
    HasSmoothBundleRestriction (dx := 4) (dy := 2) blowMap (pieces i) := by
  fin_cases i
  · exact closed_bundle
  · exact open_bundle

private theorem pieces_homology (i : Fin 2) :
    IntegralHomologyIso (blowMap.restrictPreimage (pieces i)) := by
  fin_cases i
  · exact closed_homology
  · exact open_homology

private def liftPieces (i : Fin 2) : Set (ULift.{u} ℂ) := ULift.down ⁻¹' pieces i

private theorem liftPieces_cover : ⋃ i, liftPieces.{u} i = Set.univ := by
  rw [show (⋃ i, liftPieces.{u} i) = ULift.down ⁻¹' ⋃ i, pieces i from
    Set.preimage_iUnion.symm, pieces_cover, preimage_univ]

private theorem liftPieces_disjoint : Pairwise (fun i j => Disjoint (liftPieces.{u} i) (liftPieces.{u} j)) :=
  fun _ _ hij => (pieces_disjoint hij).preimage ULift.down

private theorem liftPieces_locallyClosed (i : Fin 2) : IsLocallyClosed (liftPieces.{u} i) :=
  (pieces_locallyClosed i).preimage continuous_uliftDown

private def liftProd {A F : Type} [TopologicalSpace A] [TopologicalSpace F] :
    ULift.{u} (A × F) ≃ₜ ULift.{u} A × ULift.{u} F :=
  (Homeomorph.ulift : ULift.{u} (A × F) ≃ₜ A × F).trans
    (Homeomorph.ulift.symm.prodCongr Homeomorph.ulift.symm)

private theorem lift_restriction_homology (s : Set ℂ) (F : Type) [TopologicalSpace F]
    [ContractibleSpace F] (e : (blowMap ⁻¹' s) ≃ₜ s × F)
    (he : ∀ x, (e x).1 = blowMap.restrictPreimage s x) :
    IntegralHomologyIso ((liftMap.{u} blowMap).restrictPreimage (ULift.down ⁻¹' s)) := by
  let a : ((liftMap.{u} blowMap) ⁻¹' (ULift.down ⁻¹' s : Set (ULift.{u} ℂ))) ≃ₜ
      (blowMap ⁻¹' s : Set domain) := Homeomorph.ulift.subtype (fun _ => Iff.rfl)
  let b : (ULift.down ⁻¹' s : Set (ULift.{u} ℂ)) ≃ₜ s :=
    Homeomorph.ulift.subtype (fun _ => Iff.rfl)
  let ee := (a.trans e).trans
    (Homeomorph.ulift.symm : s × F ≃ₜ ULift.{u} (s × F)) |>.trans liftProd.{u}
  let bb : ULift.{u} s ≃ₜ (ULift.down ⁻¹' s : Set (ULift.{u} ℂ)) :=
    Homeomorph.ulift.trans b.symm
  letI : ContractibleSpace (ULift.{u} F) :=
    (Homeomorph.ulift : ULift.{u} F ≃ₜ F).contractibleSpace
  have h : (liftMap.{u} blowMap).restrictPreimage (ULift.down ⁻¹' s) =
      (homeomorphMap bb).comp (ContinuousMap.fst.comp (homeomorphMap ee)) := by
    apply ContinuousMap.ext
    intro x
    change b.symm (blowMap.restrictPreimage s (a x)) = b.symm ((e (a x)).1)
    rw [he]
  rw [h]
  exact homologyIso_comp _ _
    (homologyIso_comp _ _ (homologyIso_of_homeomorph ee) (homologyIso_fst _ _))
    (homologyIso_of_homeomorph bb)

private theorem liftPieces_homology (i : Fin 2) :
    IntegralHomologyIso ((liftMap.{u} blowMap).restrictPreimage (liftPieces.{u} i)) := by
  fin_cases i
  · change IntegralHomologyIso ((liftMap.{u} blowMap).restrictPreimage (ULift.down ⁻¹' closedBase))
    exact lift_restriction_homology closedBase _ closedProduct (fun _ => Subsingleton.elim _ _)
  · change IntegralHomologyIso ((liftMap.{u} blowMap).restrictPreimage (ULift.down ⁻¹' openBase))
    exact lift_restriction_homology openBase _ openEquiv (fun _ => rfl)


scoped instance : ChartedSpace (Euclidean 4) (ULift.{u} domain) :=
  pulledCharts (Homeomorph.ulift : ULift.{u} domain ≃ₜ domain)

scoped instance : ChartedSpace (Euclidean 2) (ULift.{u} ℂ) :=
  pulledCharts (Homeomorph.ulift : ULift.{u} ℂ ≃ₜ ℂ)

scoped instance : IsManifold (model 4) ∞ (ULift.{u} domain) :=
  pulledManifold (Homeomorph.ulift : ULift.{u} domain ≃ₜ domain)

scoped instance : IsManifold (model 2) ∞ (ULift.{u} ℂ) :=
  pulledManifold (Homeomorph.ulift : ULift.{u} ℂ ≃ₜ ℂ)

scoped instance : ConnectedSpace (ULift.{u} domain) :=
  (Homeomorph.ulift : ULift.{u} domain ≃ₜ domain).connectedSpace_iff.mpr inferInstance

scoped instance : ConnectedSpace (ULift.{u} ℂ) :=
  (Homeomorph.ulift : ULift.{u} ℂ ≃ₜ ℂ).connectedSpace_iff.mpr inferInstance

scoped instance : SecondCountableTopology (ULift.{u} domain) :=
  (Homeomorph.ulift : ULift.{u} domain ≃ₜ domain).secondCountableTopology

scoped instance : SecondCountableTopology (ULift.{u} ℂ) :=
  (Homeomorph.ulift : ULift.{u} ℂ ≃ₜ ℂ).secondCountableTopology

private theorem lift_blow_smooth :
    ContMDiff (model 4) (model 2) ∞ (liftMap.{u} blowMap) := by
  let hx := pulledDiffeo (d := 4) (Homeomorph.ulift : ULift.{u} domain ≃ₜ domain)
  let hy := pulledDiffeo (d := 2) (Homeomorph.ulift : ULift.{u} ℂ ≃ₜ ℂ)
  exact hy.symm.contMDiff.comp (blow_smooth.comp hx.contMDiff)

private theorem lift_restriction_bundle (s : Set ℂ) (F : Type) [TopologicalSpace F]
    {a b d : ℕ} [ChartedSpace (Euclidean a) (blowMap ⁻¹' s : Set domain)]
    [ChartedSpace (Euclidean b) s] [ChartedSpace (Euclidean d) F]
    [IsManifold (model a) ∞ (blowMap ⁻¹' s : Set domain)] [IsManifold (model b) ∞ s]
    [IsManifold (model d) ∞ F] [T2Space F] [SecondCountableTopology F] [Nonempty F]
    (ha : IsSmoothEmbedding (model a) (model 4) ∞ (Subtype.val : (blowMap ⁻¹' s : Set domain) → domain))
    (hb : IsSmoothEmbedding (model b) (model 2) ∞ (Subtype.val : s → ℂ))
    (e : (blowMap ⁻¹' s : Set domain) ≃ₘ⟮model a, (model b).prod (model d)⟯ s × F)
    (he : ∀ x, (e x).1 = blowMap.restrictPreimage s x) :
    HasSmoothBundleRestriction (dx := 4) (dy := 2) (liftMap.{u} blowMap) (ULift.down ⁻¹' s) := by
  let ea : ((liftMap.{u} blowMap) ⁻¹' (ULift.down ⁻¹' s : Set (ULift.{u} ℂ))) ≃ₜ
      (blowMap ⁻¹' s : Set domain) := Homeomorph.ulift.subtype (fun _ => Iff.rfl)
  let eb : (ULift.down ⁻¹' s : Set (ULift.{u} ℂ)) ≃ₜ s :=
    Homeomorph.ulift.subtype (fun _ => Iff.rfl)
  let ef : ULift.{u} F ≃ₜ F := Homeomorph.ulift
  letI := pulledCharts (H := Euclidean a) ea
  letI := pulledCharts (H := Euclidean b) eb
  letI := pulledCharts (H := Euclidean d) ef
  letI := pulledManifold (d := d) ef
  letI : SecondCountableTopology (ULift.{u} F) := ef.secondCountableTopology
  refine ⟨a, b, inferInstance, inferInstance, pulledManifold ea, pulledManifold eb, ?_, ?_, ?_⟩
  · exact pulledEmbedding ea Homeomorph.ulift ha (g := Subtype.val) (fun _ => rfl)
  · exact pulledEmbedding eb Homeomorph.ulift hb (g := Subtype.val) (fun _ => rfl)
  · let de := ((pulledDiffeo (d := a) ea).trans e).trans
      ((pulledDiffeo (d := b) eb).symm.prodCongr (pulledDiffeo (d := d) ef).symm)
    apply bundle_of_diffeo _ de
    intro x
    change eb.symm (e (ea x)).1 = (liftMap.{u} blowMap).restrictPreimage (ULift.down ⁻¹' s) x
    rw [he]
    apply Subtype.ext
    rfl

private theorem liftPieces_bundles (i : Fin 2) :
    HasSmoothBundleRestriction (dx := 4) (dy := 2) (liftMap.{u} blowMap) (liftPieces.{u} i) := by
  fin_cases i
  · exact lift_restriction_bundle closedBase closedModel
      closedSource_embedding closedBase_embedding closedDiffeo (fun _ => Subsingleton.elim _ _)
  · exact @lift_restriction_bundle.{u} openBase openModel inferInstance 4 2 2
      (inferInstanceAs (ChartedSpace (Euclidean 4) openSourceOpens))
      (inferInstanceAs (ChartedSpace (Euclidean 2) openBaseOpens)) inferInstance
      (inferInstanceAs (IsManifold (model 4) ∞ openSourceOpens))
      (inferInstanceAs (IsManifold (model 2) ∞ openBaseOpens))
      inferInstance inferInstance inferInstance inferInstance
      (IsSmoothEmbedding.of_opens openSourceOpens) (IsSmoothEmbedding.of_opens openBaseOpens)
      openDiffeo (fun _ => rfl)

end

end OMA.Mo416593

set_option maxHeartbeats 500000 in
open OMA.Mo416593 in
open scoped OMA.Mo416593 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416593.main) := by
  intro h
  exact lift_blow_homology_fails
    (h (X := ULift domain) (Y := ULift ℂ) (dx := 4) (dy := 2)
      (liftMap blowMap) lift_blow_smooth 2 liftPieces liftPieces_cover liftPieces_disjoint
      liftPieces_locallyClosed liftPieces_bundles liftPieces_homology)
