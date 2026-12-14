import OMAStatements.S_mo_116390

-- The universe-transport crux is the following. For every pair of universe levels u and v,
-- every n : ℕ, every pair of types H and M in Type with topologies, every model with corners
-- I : ModelWithCorners ℝ (Coordinates n) H, every ChartedSpace H M, and every
-- IsManifold I ∞ M, give ULift.{v} M the lifted charts into ULift.{u} H and lift I by
-- precomposing with ULift.down. For every smooth metric g on M, there is a smooth metric G
-- in the lifted atlas such that for every x : ULift.{v} M and every s, t : Coordinates n,
-- G.inner x s t = g.inner x.down s t.

open Set Filter Function Complex
open scoped Topology Manifold ContDiff
open Complex.HadamardThreeLines

private theorem strip_exp_bound (G : ℂ → ℂ)
    (hG : DiffContOnCl ℂ G (verticalStrip 0 1))
    (hbound : ∃ K : ℝ, ∀ z ∈ verticalClosedStrip 0 1, (G z).re ≤ K)
    (hedge : ∀ z : ℂ, z.re = 0 ∨ z.re = 1 → (G z).re = 0)
    {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    (G z).re ≤ 0 := by
  let E : ℂ → ℂ := fun z ↦ Complex.exp (G z)
  have hE : DiffContOnCl ℂ E (verticalStrip 0 1) :=
    ⟨Complex.differentiable_exp.differentiableOn.comp hG.differentiableOn (mapsTo_univ _ _),
      Complex.continuous_exp.comp_continuousOn hG.continuousOn⟩
  have hB : BddAbove ((norm ∘ E) '' verticalClosedStrip 0 1) := by
    obtain ⟨K, hK⟩ := hbound
    refine ⟨Real.exp K, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (Complex.norm_exp (G z)).le.trans (Real.exp_le_exp.mpr (hK z hz))
  have hle : ‖E z‖ ≤ 1 := by
    simpa only [Real.one_rpow, mul_one] using
      norm_le_interp_of_mem_verticalClosedStrip₀₁' E hz hE hB
        (a := 1) (b := 1)
        (fun w hw ↦ by
          change w.re = 0 at hw
          simp [E, Complex.norm_exp, hedge w (Or.inl hw)])
        (fun w hw ↦ by
          change w.re = 1 at hw
          simp [E, Complex.norm_exp, hedge w (Or.inr hw)])
  exact Real.exp_le_one_iff.mp (by simpa [E, Complex.norm_exp] using hle)

-- For every F : ℂ → ℂ, if F is continuous and bounded on the strip 0 ≤ re z ≤ 1,
-- holomorphic on 0 < re z < 1, and for every z with re z = 0 or re z = 1 either
-- (F z).re = 0 or (F z).im = 0, and there exist z₀, z₁ in the closed strip with
-- (F z₀).re = 0 and (F z₁).im = 0, then for every z in the closed strip F z = 0.
-- For mixed harmonic forms on a flat cylinder, the coefficients lift to such an F.
private theorem mixed_strip_vanishes (F : ℂ → ℂ)
    (hF : DiffContOnCl ℂ F (verticalStrip 0 1))
    (hbound : ∃ K : ℝ, ∀ z ∈ verticalClosedStrip 0 1, ‖F z‖ ≤ K)
    (hedge : ∀ z : ℂ, z.re = 0 ∨ z.re = 1 → (F z).re = 0 ∨ (F z).im = 0)
    (ha : ∃ z ∈ verticalClosedStrip 0 1, (F z).re = 0)
    (hb : ∃ z ∈ verticalClosedStrip 0 1, (F z).im = 0) :
    ∀ z ∈ verticalClosedStrip 0 1, F z = 0 := by
  let P : ℂ → ℂ := fun z ↦ F z * F z
  have hP : DiffContOnCl ℂ P (verticalStrip 0 1) :=
    ⟨hF.differentiableOn.mul hF.differentiableOn, hF.continuousOn.mul hF.continuousOn⟩
  have hrot (a : ℂ) : DiffContOnCl ℂ (fun z ↦ a * P z) (verticalStrip 0 1) :=
    ⟨hP.differentiableOn.const_mul a, hP.continuousOn.const_mul a⟩
  obtain ⟨K, hK⟩ := hbound
  have hrotB (a : ℂ) : ∃ C : ℝ, ∀ z ∈ verticalClosedStrip 0 1, (a * P z).re ≤ C := by
    refine ⟨‖a‖ * (K * K), fun z hz ↦ ?_⟩
    calc
      (a * P z).re ≤ ‖a * P z‖ := Complex.re_le_norm _
      _ = ‖a‖ * (‖F z‖ * ‖F z‖) := by simp [P, norm_mul]
      _ ≤ ‖a‖ * (K * K) :=
        mul_le_mul_of_nonneg_left (mul_self_le_mul_self (norm_nonneg _) (hK z hz)) (norm_nonneg _)
  have hPe (z : ℂ) (hz : z.re = 0 ∨ z.re = 1) : (P z).im = 0 := by
    rcases hedge z hz with h | h <;> simp [P, Complex.mul_im, h]
  have hPi (z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) : (P z).im = 0 := by
    have h₁ := strip_exp_bound _ (hrot I) (hrotB I)
      (fun w hw ↦ by simp [Complex.mul_re, hPe w hw]) hz
    have h₂ := strip_exp_bound _ (hrot (-I)) (hrotB (-I))
      (fun w hw ↦ by simp [Complex.mul_re, hPe w hw]) hz
    simp [Complex.mul_re] at h₁ h₂
    linarith
  have hopen : IsOpen (verticalStrip 0 1) := isOpen_Ioo.preimage Complex.continuous_re
  have hsubset : verticalStrip 0 1 ⊆ verticalClosedStrip 0 1 :=
    preimage_mono Ioo_subset_Icc_self
  have hclosure : closure (verticalStrip 0 1) = verticalClosedStrip 0 1 := by
    rw [verticalStrip, verticalClosedStrip, Complex.closure_preimage_re, closure_Ioo zero_ne_one]
  have hconn : IsConnected (verticalStrip 0 1) := by
    refine ⟨⟨(1 / 2 : ℝ), by norm_num [verticalStrip]⟩, ?_⟩
    exact ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  obtain ⟨c, hc⟩ := (hP.differentiableOn.analyticOnNhd hopen).eq_const_of_im_eq_const
    (fun z hz ↦ hPi z (hsubset hz)) hopen hconn
  have hconst : EqOn P (fun _ ↦ c) (verticalClosedStrip 0 1) := by
    rw [← hclosure]
    exact (show EqOn P (fun _ ↦ c) (verticalStrip 0 1) from hc).of_subset_closure
      hP.continuousOn continuousOn_const subset_closure Subset.rfl
  obtain ⟨a, ha, har⟩ := ha
  obtain ⟨b, hb, hbi⟩ := hb
  have hca : c.re ≤ 0 := by
    calc
      c.re = (P a).re := congrArg Complex.re (hconst ha).symm
      _ ≤ 0 := by simp [P, Complex.mul_re, har, mul_self_nonneg]
  have hcb : 0 ≤ c.re := by
    calc
      0 ≤ (P b).re := by simp [P, Complex.mul_re, hbi, mul_self_nonneg]
      _ = c.re := congrArg Complex.re (hconst hb)
  have hcz : c = 0 := by
    apply Complex.ext
    · simpa using le_antisymm hca hcb
    · exact (congrArg Complex.im (hconst ha).symm).trans (hPi a ha)
  intro z hz
  exact mul_self_eq_zero.mp ((hconst hz).trans hcz)

open Set Filter Function
open scoped Topology Manifold ContDiff
open OMA.S_mo_116390

namespace MixedRelative

section
variable {n m p : ℕ} {H K M S : Type*}
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace S]
  (I : ModelWithCorners ℝ (Coordinates n) H) (J : ModelWithCorners ℝ (Coordinates m) K)
  [ChartedSpace H M] [ChartedSpace K S] [IsManifold I ∞ M]
  {i : S → M}

theorem chart_zero (x : M) : formInChart I (0 : Form n p M) x = 0 := by
  funext y
  ext e
  rfl

theorem chart_add (u v : Form n p M) (x : M) :
    formInChart I (u + v) x = formInChart I u x + formInChart I v x := by
  funext y
  ext e
  rfl

theorem chart_neg (u : Form n p M) (x : M) :
    formInChart I (-u) x = -formInChart I u x := by
  funext y
  ext e
  rfl

theorem deriv_zero : exteriorDerivative I (0 : Form n p M) = 0 := by
  funext x
  ext e
  simp [exteriorDerivative, chart_zero, extDerivWithin,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]

theorem deriv_add {u v : Form n p M} (hu : IsSmoothForm I u) (hv : IsSmoothForm I v) :
    exteriorDerivative I (u + v) = exteriorDerivative I u + exteriorDerivative I v := by
  funext x
  simp only [exteriorDerivative, Pi.add_apply, chart_add]
  refine extDerivWithin_add (uniqueDiffWithinAt_extChartAt_target x) ?_ ?_
  · exact (hu x _ (mem_extChartAt_target x)).differentiableWithinAt (by simp)
  · exact (hv x _ (mem_extChartAt_target x)).differentiableWithinAt (by simp)

theorem deriv_neg (u : Form n p M) :
    exteriorDerivative I (-u) = -exteriorDerivative I u := by
  funext x
  simp only [exteriorDerivative, Pi.neg_apply, chart_neg]
  rw [← neg_one_smul ℝ (formInChart I u x),
    extDerivWithin_smul _ _ (uniqueDiffWithinAt_extChartAt_target x), neg_one_smul]

def zero_cocycle (i : S → M) (p : ℕ) : RelativeCocycle I J i p :=
  ⟨0, fun x ↦ by rw [chart_zero]; exact contDiffOn_const,
    fun _ ↦ by ext e; rfl, deriv_zero I⟩

theorem quot_one_exact {u v : RelativeCocycle I J i 1}
    (h : (Quot.mk _ u : RelativeDeRham I J i 1) = Quot.mk _ v) :
    ∃ η : Form n 0 M, IsSmoothForm I η ∧ PullbackVanishes I J i η ∧
      exteriorDerivative I η = u.val - v.val := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ hr => exact hr
  | refl w =>
      exact ⟨0, (zero_cocycle I J i 0).prop.1,
        (zero_cocycle I J i 0).prop.2.1, by rw [deriv_zero, sub_self]⟩
  | symm w₁ w₂ _ ih =>
      obtain ⟨η, hs, hb, hd⟩ := ih
      refine ⟨-η, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
      · rw [chart_neg]
        exact (hs x).neg
      · ext e
        have he := congrArg (fun f : Coordinates m [⋀^Fin 0]→L[ℝ] ℝ ↦ f e) (hb x)
        exact neg_eq_zero.mpr he
      · rw [deriv_neg, hd, neg_sub]
  | trans w₁ w₂ w₃ _ _ ih₁ ih₂ =>
      obtain ⟨η, hη, hbη, hdη⟩ := ih₁
      obtain ⟨ξ, hξ, hbξ, hdξ⟩ := ih₂
      refine ⟨η + ξ, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
      · rw [chart_add]
        exact (hη x).add (hξ x)
      · ext e
        have he := congrArg (fun f : Coordinates m [⋀^Fin 0]→L[ℝ] ℝ ↦ f e) (hbη x)
        have hf := congrArg (fun f : Coordinates m [⋀^Fin 0]→L[ℝ] ℝ ↦ f e) (hbξ x)
        exact (congrArg₂ (· + ·) he hf).trans (zero_add 0)
      · rw [deriv_add I hη hξ, hdη, hdξ, sub_add_sub_cancel]

end
end MixedRelative


namespace MixedAnalytic

abbrev OneForm := ℂ → (ℂ [⋀^Fin 1]→L[ℝ] ℝ)

noncomputable def realCoefficient (α : OneForm) (z : ℂ) : ℝ := α z ![1]

noncomputable def imagCoefficient (α : OneForm) (z : ℂ) : ℝ := α z ![I]

noncomputable def complexCoefficient (α : OneForm) (z : ℂ) : ℂ :=
  Complex.equivRealProdCLM.symm (realCoefficient α z, -imagCoefficient α z)

theorem closed_components {α : OneForm} {z : ℂ} (hα : DifferentiableAt ℝ α z)
    (hd : extDeriv α z = 0) :
    fderiv ℝ (imagCoefficient α) z 1 = fderiv ℝ (realCoefficient α) z I := by
  have h := congrArg (fun w : ℂ [⋀^Fin 2]→L[ℝ] ℝ ↦ w ![1, I]) hd
  simp only [extDeriv_apply hα, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_one, pow_zero,
    pow_one, one_smul, neg_smul] at h
  have h0 : (0 : Fin 2).removeNth (![1, I] : Fin 2 → ℂ) = ![I] := by
    funext j
    fin_cases j
    rfl
  have h1 : (1 : Fin 2).removeNth (![1, I] : Fin 2 → ℂ) = ![1] := by
    funext j
    fin_cases j
    rfl
  have h1' : (Fin.succ (0 : Fin 1)).removeNth (![1, I] : Fin 2 → ℂ) = ![1] := h1
  rw [h0, h1'] at h
  norm_num at h
  change fderiv ℝ (imagCoefficient α) z 1 + -fderiv ℝ (realCoefficient α) z I = 0 at h
  linarith

theorem complexCoefficient_differentiable {α β : OneForm} {z : ℂ}
    (hα : DifferentiableAt ℝ α z) (hβ : DifferentiableAt ℝ β z)
    (hdα : extDeriv α z = 0) (hdβ : extDeriv β z = 0)
    (hstar₀ : imagCoefficient β =ᶠ[𝓝 z] realCoefficient α)
    (hstar₁ : realCoefficient β =ᶠ[𝓝 z] -imagCoefficient α) :
    DifferentiableAt ℂ (complexCoefficient α) z := by
  have hu := hα.continuousAlternatingMap_apply_const ![1]
  have hv := hα.continuousAlternatingMap_apply_const ![I]
  have hD := Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp z
    (hu.hasFDerivAt.prodMk hv.hasFDerivAt.neg)
  have hβ' := closed_components hβ hdβ
  rw [hstar₀.fderiv_eq, hstar₁.fderiv_eq, fderiv_neg] at hβ'
  have hR := closed_components hα hdα
  apply (hD.complexOfReal_hasFDerivAt ?_).differentiableAt
  apply Complex.ext
  · simpa [realCoefficient, imagCoefficient, Complex.equivRealProdCLM_symm_apply,
      Complex.mul_re, smul_eq_mul] using (show fderiv ℝ (fun w ↦ α w ![1]) z I =
        fderiv ℝ (fun w ↦ α w ![I]) z 1 from hR.symm)
  · simpa [realCoefficient, imagCoefficient, Complex.equivRealProdCLM_symm_apply,
      Complex.mul_im, smul_eq_mul] using (show -(fderiv ℝ (fun w ↦ α w ![I]) z I) =
        fderiv ℝ (fun w ↦ α w ![1]) z 1 from hβ'.symm)

theorem complexCoefficient_continuousOn {α : OneForm} {s : Set ℂ}
    (hα : ContinuousOn α s) : ContinuousOn (complexCoefficient α) s := by
  have hu : ContinuousOn (realCoefficient α) s :=
    (ContinuousAlternatingMap.apply ℝ ℂ ℝ ![1]).continuous.comp_continuousOn hα
  have hv : ContinuousOn (imagCoefficient α) s :=
    (ContinuousAlternatingMap.apply ℝ ℂ ℝ ![I]).continuous.comp_continuousOn hα
  exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (hu.prodMk hv.neg)

end MixedAnalytic

open Set Filter Function
open scoped Topology Manifold ContDiff
open OMA.S_mo_116390

namespace MixedUniverse

universe u v u' v'

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M]

noncomputable def liftModel (I : ModelWithCorners ℝ E H) : ModelWithCorners ℝ E (ULift.{u} H) :=
  ModelWithCorners.ofConvexRange
    { toFun := fun x ↦ I x.down
      invFun := fun y ↦ ULift.up (I.symm y)
      source := univ
      target := I.target
      map_source' := fun {_} _ ↦ I.map_source' (I.source_eq.symm ▸ mem_univ _)
      map_target' := fun {_} _ ↦ mem_univ _
      left_inv' := fun {_} _ ↦ congrArg ULift.up (I.left_inv _)
      right_inv' := I.right_inv' }
    rfl (I.range_eq_target ▸ I.convex_range)
    (I.continuous.comp Homeomorph.ulift.continuous)
    (Homeomorph.ulift.symm.continuous.comp I.continuous_symm)
    (I.range_eq_target ▸ I.nonempty_interior)

theorem liftModel_range (I : ModelWithCorners ℝ E H) :
    range (liftModel.{v} I) = range I :=
  (show Surjective (ULift.down : ULift.{v} H → H) from fun x ↦ ⟨ULift.up x, rfl⟩).range_comp I

variable [ChartedSpace H M]

def liftChart (c : OpenPartialHomeomorph M H) : OpenPartialHomeomorph (ULift.{u} M) (ULift.{v} H) where
  toFun x := ULift.up (c x.down)
  invFun y := ULift.up (c.symm y.down)
  source := ULift.down ⁻¹' c.source
  target := ULift.down ⁻¹' c.target
  map_source' {_} hx := c.map_source hx
  map_target' {_} hy := c.map_target hy
  left_inv' {_} hx := congrArg ULift.up (c.left_inv hx)
  right_inv' {_} hy := congrArg ULift.up (c.right_inv hy)
  continuousOn_toFun :=
    Homeomorph.ulift.symm.continuous.comp_continuousOn
      (c.continuousOn.comp Homeomorph.ulift.continuous.continuousOn (mapsTo_preimage _ _))
  continuousOn_invFun :=
    Homeomorph.ulift.symm.continuous.comp_continuousOn
      (c.symm.continuousOn.comp Homeomorph.ulift.continuous.continuousOn (mapsTo_preimage _ _))
  open_source := c.open_source.preimage Homeomorph.ulift.continuous
  open_target := c.open_target.preimage Homeomorph.ulift.continuous

scoped instance liftChartedSpace : ChartedSpace (ULift.{v} H) (ULift.{u} M) where
  atlas := liftChart '' atlas H M
  chartAt x := liftChart (chartAt H x.down)
  mem_chart_source x := mem_chart_source H x.down
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas H x.down)

theorem liftExtChart_target (I : ModelWithCorners ℝ E H) (x : ULift.{u} M) :
    (extChartAt (liftModel.{v} I) x).target = (extChartAt I x.down).target := by
  rw [extChartAt_target, extChartAt_target, liftModel_range]
  rfl

theorem liftExtChart_source (I : ModelWithCorners ℝ E H) (x : ULift.{u} M) :
    (extChartAt (liftModel.{v} I) x).source = ULift.down ⁻¹' (extChartAt I x.down).source := by
  rw [extChartAt_source, extChartAt_source]
  rfl

scoped instance liftManifold (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] :
    IsManifold (liftModel.{v} I) ∞ (ULift.{u} M) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
  have h := (mem_groupoid_of_pregroupoid.mp
    ((contDiffGroupoid ∞ I).compatible he hf)).1
  rw [liftModel_range]
  exact h

theorem liftBoundary (I : ModelWithCorners ℝ E H) :
    (liftModel.{v} I).boundary (ULift.{u} M) = ULift.down ⁻¹' I.boundary M := by
  ext x
  change extChartAt (liftModel.{v} I) x x ∈ frontier (range (liftModel.{v} I)) ↔
    extChartAt I x.down x.down ∈ frontier (range I)
  rw [liftModel_range]
  rfl

section Maps

variable {E' H' M' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')

def liftMap (f : M → M') (x : ULift.{u} M) : ULift.{u'} M' := ULift.up (f x.down)

theorem liftMap_smooth {f : M → M'} (hf : ContMDiff I J ∞ f) :
    ContMDiff (liftModel.{v} I) (liftModel.{v'} J) ∞ (liftMap.{u,u'} f) := by
  intro x
  rw [contMDiffAt_iff, liftModel_range]
  refine ⟨?_, (contMDiffAt_iff.mp (hf x.down)).2⟩
  exact Homeomorph.ulift.symm.continuous.continuousAt.comp
    ((hf x.down).continuousAt.comp Homeomorph.ulift.continuous.continuousAt)

theorem liftMap_mfderiv {f : M → M'} (hf : ContMDiff I J ∞ f) (x : ULift.{u} M) :
    (mfderiv (liftModel.{v} I) (liftModel.{v'} J) (liftMap.{u,u'} f) x : E →L[ℝ] E') =
      (mfderiv I J f x.down : E →L[ℝ] E') := by
  have h : MDifferentiableAt (liftModel.{v} I) (liftModel.{v'} J) (liftMap.{u,u'} f) x :=
    (liftMap_smooth I J hf x).mdifferentiableAt (by simp)
  have h' := (hf x.down).mdifferentiableAt (by simp)
  simp only [mfderiv, h, h', if_pos, liftModel_range] <;> rfl

end Maps

section Forms

variable {n p : ℕ} (I : ModelWithCorners ℝ (Coordinates n) H) [IsManifold I ∞ M]

theorem liftCoordChange (x y z : ULift.{u} M) :
    tangentCoordChange (liftModel.{v} I) x y z = tangentCoordChange I x.down y.down z.down := by
  rw [tangentCoordChange_def, tangentCoordChange_def, liftModel_range]
  rfl

theorem liftForm_chart (w : Form n p (ULift.{u} M)) (x : ULift.{u} M) :
    formInChart (liftModel.{v} I) w x = formInChart I (fun y ↦ w (ULift.up y)) x.down := by
  funext y
  dsimp only [formInChart]
  rw [liftCoordChange]
  rfl

theorem liftForm_smooth (w : Form n p (ULift.{u} M)) :
    IsSmoothForm (liftModel.{v} I) w ↔ IsSmoothForm I (fun y ↦ w (ULift.up y)) := by
  constructor
  · intro hs x
    simpa only [liftForm_chart, liftExtChart_target] using hs (ULift.up x)
  · intro hs x
    simpa only [liftForm_chart, liftExtChart_target] using hs x.down

theorem liftForm_derivative (w : Form n p (ULift.{u} M)) (x : ULift.{u} M) :
    exteriorDerivative (liftModel.{v} I) w x =
      exteriorDerivative I (fun y ↦ w (ULift.up y)) x.down := by
  unfold exteriorDerivative
  rw [liftForm_chart, liftExtChart_target]
  rfl

theorem liftForm_closed (w : Form n p (ULift.{u} M)) :
    exteriorDerivative (liftModel.{v} I) w = 0 ↔
      exteriorDerivative I (fun y ↦ w (ULift.up y)) = 0 := by
  constructor
  · intro h
    funext x
    simpa only [liftForm_derivative, Pi.zero_apply] using congrFun h (ULift.up x)
  · intro h
    funext x
    rw [liftForm_derivative]
    exact congrFun h x.down

end Forms


section Embeddings

variable {n m p : ℕ} {K S : Type} [TopologicalSpace K] [TopologicalSpace S]
    [ChartedSpace K S] (I : ModelWithCorners ℝ (Coordinates n) H)
    (J : ModelWithCorners ℝ (Coordinates m) K)

theorem liftEmbedding {f : S → M} (hf : IsSmoothEmbedding I J f) :
    IsSmoothEmbedding (liftModel.{v} I) (liftModel.{v'} J) (liftMap.{u',u} f) := by
  refine ⟨Homeomorph.ulift.symm.isEmbedding.comp (hf.1.comp Homeomorph.ulift.isEmbedding),
    liftMap_smooth J I hf.2.1, fun x ↦ ?_⟩
  rw [liftMap_mfderiv J I hf.2.1]
  exact hf.2.2 x.down

theorem liftForm_pullback {f : S → M} (hf : ContMDiff J I ∞ f)
    (w : Form n p (ULift.{u} M)) :
    PullbackVanishes (liftModel.{v} I) (liftModel.{v'} J) (liftMap.{u',u} f) w ↔
      PullbackVanishes I J f (fun y ↦ w (ULift.up y)) := by
  unfold PullbackVanishes
  simp only [liftMap_mfderiv J I hf, liftMap]
  exact ⟨fun h x ↦ h (ULift.up x), fun h x ↦ h x.down⟩

end Embeddings

theorem liftImage {S : Type} (f : S → M) (s : Set S) :
    liftMap.{u',u} f '' (ULift.down ⁻¹' s) = ULift.down ⁻¹' (f '' s) := by
  ext ⟨x⟩
  constructor
  · rintro ⟨⟨y⟩, hy, h⟩
    exact ⟨y, hy, congrArg ULift.down h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨ULift.up y, hy, congrArg ULift.up h⟩

theorem liftRange {S : Type} (f : S → M) :
    range (liftMap.{u',u} f) = ULift.down ⁻¹' range f := by
  simpa only [preimage_univ, image_univ] using liftImage.{u,u'} f univ

theorem liftBoundaryModel {n : ℕ} {I : ModelWithCorners ℝ (Coordinates n) H} (h : IsBoundaryModel I) :
    IsBoundaryModel (liftModel.{v} I) := by
  unfold IsBoundaryModel at *
  rwa [liftModel_range]

section Metric

open Bundle

theorem inner_trivialization
    {n : ℕ} {H₀ M₀ : Type*} [TopologicalSpace H₀] [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    (I : ModelWithCorners ℝ (Coordinates n) H₀) [IsManifold I ∞ M₀]
    (g : ∀ y : M₀, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (x y : M₀) (hy : y ∈ (extChartAt I x).source) (v w : Coordinates n) :
    (trivializationAt (Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ)
      (fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x
      ⟨y, g y⟩).2 v w =
        g y (tangentCoordChange I x y y v) (tangentCoordChange I x y y w) := by
  rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    hom_trivializationAt, Trivialization.continuousLinearMap_apply]
  let eT := trivializationAt (Coordinates n) (TangentSpace I) x
  let eR := trivializationAt ℝ (fun _ : M₀ ↦ ℝ) x
  have hR : eR.baseSet = univ := rfl
  have hT : y ∈ eT.baseSet := by
    simpa only [eT, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
  have hmem : y ∈ (eT.continuousLinearMap (RingHom.id ℝ) eR).baseSet :=
    ⟨hT, hR.symm ▸ mem_univ y⟩
  have hR_id (d : ℝ) : eR.continuousLinearMapAt ℝ y d = d := by
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ eR (hR.symm ▸ mem_univ y)]
    rfl
  let W : TangentSpace I y →L[ℝ] ℝ := g y (eT.symmL ℝ y v)
  have hh := Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (eT.continuousLinearMap (RingHom.id ℝ) eR) hmem W
  have hvw := congrArg (fun f : Coordinates n →L[ℝ] ℝ ↦ f w) hh
  change ((eT.continuousLinearMap (RingHom.id ℝ) eR).continuousLinearMapAt ℝ y W) w = _
  refine hvw.trans ?_
  simp only [Trivialization.continuousLinearMap_apply, ContinuousLinearMap.comp_apply, hR_id]
  change g y (eT.symmL ℝ y v) (eT.symmL ℝ y w) = _
  have ht : eT.symmL ℝ y = tangentCoordChange I x y y :=
    TangentBundle.symmL_trivializationAt_eq_core (by simpa only [extChartAt_source] using hy)
  rw [ht]
  rfl

variable {n : ℕ} (I : ModelWithCorners ℝ (Coordinates n) H) [IsManifold I ∞ M]

noncomputable def liftMetric (g : SmoothMetric I M) :
    SmoothMetric (liftModel.{v} I) (ULift.{u} M) where
  inner x := g.inner x.down
  symm x := g.symm x.down
  pos x := g.pos x.down
  isVonNBounded x := g.isVonNBounded x.down
  contMDiff := by
    intro x
    let F := Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ
    let B := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ
    let BL := fun y : ULift.{u} M ↦
      TangentSpace (liftModel.{v} I) y →L[ℝ] TangentSpace (liftModel.{v} I) y →L[ℝ] ℝ
    have h := (contMDiffAt_section (IB := I) (n := ∞) (F := F) (E := B)
      (s := g.inner) x.down).1 (g.contMDiff x.down)
    refine (contMDiffAt_section (IB := liftModel.{v} I) (n := ∞) (F := F) (E := BL)
      (s := fun y ↦ g.inner y.down) x).2 ?_
    let f : M → F := fun y ↦ (trivializationAt F B x.down ⟨y, g.inner y⟩).2
    have hs : ContMDiffAt (liftModel.{v} I) 𝓘(ℝ, F) ∞ (f ∘ ULift.down) x := by
      rw [contMDiffAt_iff, liftModel_range]
      refine ⟨h.continuousAt.comp Homeomorph.ulift.continuous.continuousAt, ?_⟩
      exact (contMDiffAt_iff.mp h).2
    apply hs.congr_of_eventuallyEq
    filter_upwards [extChartAt_source_mem_nhds (I := liftModel.{v} I) x] with y hy
    have hy' : y.down ∈ (extChartAt I x.down).source := by rwa [liftExtChart_source] at hy
    ext v w
    change (trivializationAt F BL x ⟨y, g.inner y.down⟩).2 v w =
      (trivializationAt F B x.down ⟨y.down, g.inner y.down⟩).2 v w
    rw [inner_trivialization (liftModel.{v} I) (fun y ↦ g.inner y.down) x y hy,
      inner_trivialization I g.inner x.down y.down hy', liftCoordChange]
    rfl

end Metric

end MixedUniverse

namespace FlatCylinder

noncomputable def expChart (t : ℝ) : OpenPartialHomeomorph ℝ Circle :=
  (isLocalHomeomorph_circleExp t).choose

theorem mem_expChart (t : ℝ) : t ∈ (expChart t).source :=
  (isLocalHomeomorph_circleExp t).choose_spec.1

theorem expChart_eq (t : ℝ) : ⇑(expChart t) = Circle.exp :=
  (isLocalHomeomorph_circleExp t).choose_spec.2.symm

noncomputable local instance circleChart : ChartedSpace ℝ Circle where
  atlas := {e | ⇑e.symm = Circle.exp}
  chartAt x := (expChart ((x : ℂ).arg)).symm
  mem_chart_source x := by
    change x ∈ (expChart ((x : ℂ).arg)).target
    have h := (expChart ((x : ℂ).arg)).map_source (mem_expChart ((x : ℂ).arg))
    rwa [expChart_eq, Circle.exp_arg] at h
  chart_mem_atlas x := expChart_eq ((x : ℂ).arg)

theorem exp_translate (t s : ℝ) (h : Circle.exp t = Circle.exp s) (u : ℝ) :
    Circle.exp (u + (t - s)) = Circle.exp u := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp h
  exact Circle.exp_eq_exp.mpr ⟨k, by linarith⟩

theorem inverse_exp_local_affine (e : OpenPartialHomeomorph Circle ℝ)
    (he : ⇑e.symm = Circle.exp) {t : ℝ} (ht : Circle.exp t ∈ e.source) :
    (fun u : ℝ ↦ e (Circle.exp u)) =ᶠ[𝓝 t] (fun u ↦ u + (e (Circle.exp t) - t)) := by
  have hc : Circle.exp (e (Circle.exp t)) = Circle.exp t := by
    simpa only [he] using e.left_inv ht
  have hmem : ∀ᶠ u in 𝓝 t, u + (e (Circle.exp t) - t) ∈ e.target := by
    apply (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
    apply e.open_target.mem_nhds
    change t + (e (Circle.exp t) - t) ∈ e.target
    rw [show t + (e (Circle.exp t) - t) = e (Circle.exp t) by ring]
    exact e.map_source ht
  filter_upwards [hmem] with u hu
  exact (congrArg e (exp_translate _ _ hc u).symm).trans (by
    simpa only [he] using e.right_inv hu)

local instance circleManifold : IsManifold 𝓘(ℝ, ℝ) ∞ Circle := by
  apply isManifold_of_contDiffOn
  intro e f he hf t ht
  have he' : ⇑e.symm = Circle.exp := he
  have hf' : ⇑f.symm = Circle.exp := hf
  have ht' : Circle.exp t ∈ f.source := by
    change t ∈ (e.symm ≫ₕ f).source ∩ range (𝓘(ℝ, ℝ)) at ht
    rw [← he']
    exact ht.1.2
  change ContDiffWithinAt ℝ ∞ (fun u : ℝ ↦ f (e.symm u)) _ t
  rw [he']
  exact (((contDiff_id.add contDiff_const).contDiffAt :
    ContDiffAt ℝ ∞ (fun u : ℝ ↦ u + (f (Circle.exp t) - t)) t).congr_of_eventuallyEq
      (inverse_exp_local_affine f hf' ht')).contDiffWithinAt

abbrev Cylinder := Icc (0 : ℝ) 1 × Circle

noncomputable def oneCoord : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ _).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

noncomputable def toTwo : (EuclideanSpace ℝ (Fin 1) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((oneCoord.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm).trans
    (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).symm

noncomputable abbrev cylProd :=
  (modelWithCornersEuclideanHalfSpace 1).prod 𝓘(ℝ, ℝ)

noncomputable abbrev cylModel : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2))
    (ModelProd (EuclideanHalfSpace 1) ℝ) := cylProd.transContinuousLinearEquiv toTwo

theorem pairToTwo_zero (v : Coordinates 1 × ℝ) : toTwo v 0 = v.1 0 := rfl

theorem halfSpace_model (n : ℕ) [NeZero n] :
    IsBoundaryModel (modelWithCornersEuclideanHalfSpace n) := by
  right
  rw [range_modelWithCornersEuclideanHalfSpace]
  ext v
  change 0 ≤ v 0 ↔ ∀ j : Fin n, j.val = 0 → 0 ≤ v j
  refine ⟨fun h j hj ↦ ?_, fun h ↦ h 0 ?_⟩
  · have : j = 0 := Fin.ext (hj.trans (Fin.val_zero _).symm)
    simpa [this] using h
  · exact Fin.val_zero _

theorem cylModel_isBoundaryModel : IsBoundaryModel cylModel := by
  have hr : range cylModel = {v : Coordinates 2 | 0 ≤ v 0} := by
    rw [ModelWithCorners.transContinuousLinearEquiv_range,
      ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace]
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu.1
    · intro hv
      refine ⟨toTwo.symm v, ⟨?_, ?_⟩, toTwo.apply_symm_apply v⟩
      · have he := congrArg (fun u : Coordinates 2 ↦ u 0) (toTwo.apply_symm_apply v)
        change (toTwo.symm v).1 0 = v 0 at he
        change 0 ≤ (toTwo.symm v).1 0
        rw [he]
        exact hv
      · simp
  have h : range cylModel = range (modelWithCornersEuclideanHalfSpace 2) := by
    rw [hr, range_modelWithCornersEuclideanHalfSpace]
  unfold IsBoundaryModel
  rw [h]
  exact halfSpace_model 2

open Complex.HadamardThreeLines

noncomputable def liftPoint (z : ℂ) : Cylinder :=
  (projIcc 0 1 zero_le_one z.re, Circle.exp z.im)

theorem liftPoint_continuous : Continuous liftPoint :=
  (continuous_projIcc.comp Complex.continuous_re).prodMk
    (Circle.exp.continuous.comp Complex.continuous_im)

theorem liftPoint_surj (x : Cylinder) :
    ∃ z ∈ verticalClosedStrip 0 1, liftPoint z = x := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective x.2
  refine ⟨⟨x.1.val, θ⟩, x.1.prop, Prod.ext ?_ hθ⟩
  exact Subtype.ext (by simp [liftPoint, Set.projIcc_of_mem zero_le_one x.1.prop])

noncomputable def pairToTwo : (ℝ × ℝ) ≃L[ℝ] Coordinates 2 :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).symm

theorem toTwo_apply (v : Coordinates 1 × ℝ) :
    toTwo v = pairToTwo (v.1 0, v.2) := rfl

noncomputable def normalSign (x : Cylinder) : ℝ ≃L[ℝ] ℝ :=
  if x.1.val < 1 then ContinuousLinearEquiv.refl ℝ ℝ else ContinuousLinearEquiv.neg ℝ

noncomputable def cylLinear (x : Cylinder) : ℂ ≃L[ℝ] Coordinates 2 :=
  (Complex.equivRealProdCLM.trans
    ((normalSign x).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))).trans pairToTwo

theorem exp_chartAt_eq (x : Circle) : ⇑(chartAt ℝ x).symm = Circle.exp :=
  chart_mem_atlas ℝ x

theorem chart_lift (x : Cylinder) {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    extChartAt cylModel x (liftPoint z) =
      pairToTwo (if x.1.val < 1 then z.re else 1 - z.re, chartAt ℝ x.2 (Circle.exp z.im)) := by
  rw [cylProd.coe_extChartAt_transContinuousLinearEquiv toTwo, extChartAt_prod]
  change toTwo (extChartAt (modelWithCornersEuclideanHalfSpace 1) x.1 (liftPoint z).1,
      extChartAt 𝓘(ℝ, ℝ) x.2 (liftPoint z).2) = _
  rw [toTwo_apply]
  apply congrArg pairToTwo
  apply Prod.ext
  · have hj : (liftPoint z).1.val = z.re := by
      simp [liftPoint, Set.projIcc_of_mem zero_le_one (show z.re ∈ Icc 0 1 from hz)]
    by_cases ht : x.1.val < 1
    · rw [if_pos ht, extChartAt, Icc_chartedSpaceChartAt_of_le_top ht]
      change (liftPoint z).1.val - 0 = z.re
      rw [hj, sub_zero]
    · rw [if_neg ht, extChartAt, Icc_chartedSpaceChartAt_of_top_le (le_of_not_gt ht)]
      change 1 - (liftPoint z).1.val = 1 - z.re
      rw [hj]
  · rfl

theorem chart_lift_source (x : Cylinder) {z : ℂ}
    (hz : liftPoint z ∈ (extChartAt cylModel x).source) :
    Circle.exp z.im ∈ (chartAt ℝ x.2).source := by
  rw [extChartAt_source, prodChartedSpace_chartAt] at hz
  exact hz.2

theorem chart_lift_affine (x : Cylinder) {z : ℂ}
    (hz : liftPoint z ∈ (extChartAt cylModel x).source) :
    ∃ d : Coordinates 2,
      (extChartAt cylModel x ∘ liftPoint) =ᶠ[𝓝[verticalClosedStrip 0 1] z]
        (fun u ↦ cylLinear x u + d) := by
  let e := chartAt ℝ x.2
  let c := e (Circle.exp z.im) - z.im
  refine ⟨pairToTwo (if x.1.val < 1 then 0 else 1, c), ?_⟩
  have hh := inverse_exp_local_affine e (exp_chartAt_eq x.2) (chart_lift_source x hz)
  have h := (Complex.continuous_im.continuousAt.tendsto (x := z)).eventually hh
  have h := h.filter_mono (nhdsWithin_le_nhds (s := verticalClosedStrip 0 1))
  filter_upwards [self_mem_nhdsWithin, h] with u hu h'
  rw [comp_apply, chart_lift x hu]
  change e (Circle.exp u.im) = u.im + c at h'
  rw [h']
  simp only [cylLinear, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply, ← map_add]
  change pairToTwo _ = pairToTwo ((normalSign x u.re, u.im) + _)
  congr 1
  by_cases ht : x.1.val < 1
  · simp [normalSign, ht]
  · simp [normalSign, ht, sub_eq_add_neg, add_comm]

theorem chart_lift_hasFDeriv (x : Cylinder) {z : ℂ}
    (hz : z ∈ verticalClosedStrip 0 1) (hx : liftPoint z ∈ (extChartAt cylModel x).source) :
    HasFDerivWithinAt (extChartAt cylModel x ∘ liftPoint) (cylLinear x).toContinuousLinearMap
      (verticalClosedStrip 0 1) z := by
  obtain ⟨d, hd⟩ := chart_lift_affine x hx
  exact ((cylLinear x).toContinuousLinearMap.hasFDerivWithinAt.add_const d).congr_of_eventuallyEq
    hd (hd.eq_of_nhdsWithin hz)

theorem cyl_coordChange (x y : Cylinder) {z : ℂ}
    (hz : z ∈ verticalClosedStrip 0 1)
    (hx : liftPoint z ∈ (extChartAt cylModel x).source)
    (hy : liftPoint z ∈ (extChartAt cylModel y).source) :
    (tangentCoordChange cylModel x y (liftPoint z)).comp (cylLinear x).toContinuousLinearMap =
      (cylLinear y).toContinuousLinearMap := by
  have h := (hasFDerivWithinAt_tangentCoordChange (I := cylModel) ⟨hx, hy⟩).comp z
    (chart_lift_hasFDeriv x hz hx) (t := range cylModel) (fun u _ ↦ mem_range_self _)
  have hev : ((extChartAt cylModel y ∘ (extChartAt cylModel x).symm) ∘
      (extChartAt cylModel x ∘ liftPoint)) =ᶠ[𝓝[verticalClosedStrip 0 1] z]
      (extChartAt cylModel y ∘ liftPoint) := by
    have hn := (liftPoint_continuous.continuousAt.tendsto (x := z)).eventually
      ((isOpen_extChartAt_source x).mem_nhds hx)
    have hn := hn.filter_mono (nhdsWithin_le_nhds (s := verticalClosedStrip 0 1))
    filter_upwards [hn] with u hu
    exact congrArg (extChartAt cylModel y) ((extChartAt cylModel x).left_inv hu)
  have h' : HasFDerivWithinAt (extChartAt cylModel y ∘ liftPoint)
      ((tangentCoordChange cylModel x y (liftPoint z)).comp (cylLinear x).toContinuousLinearMap)
      (verticalClosedStrip 0 1) z :=
    h.congr_of_eventuallyEq hev.symm (hev.eq_of_nhdsWithin hz).symm
  have hU : UniqueDiffWithinAt ℝ (verticalClosedStrip 0 1) z := by
    have hc : Convex ℝ (verticalClosedStrip 0 1) :=
      (convex_Icc (0 : ℝ) 1).linear_preimage Complex.reCLM.toLinearMap
    refine uniqueDiffOn_convex hc ?_ z hz
    have ho : IsOpen (verticalStrip 0 1) := isOpen_Ioo.preimage Complex.continuous_re
    exact ⟨(1 / 2 : ℝ), interior_maximal (preimage_mono Ioo_subset_Icc_self) ho
      (by norm_num [verticalStrip])⟩
  exact (h'.fderivWithin hU).symm.trans ((chart_lift_hasFDeriv y hz hy).fderivWithin hU)

theorem cyl_coordChange_inv (x y w : Cylinder)
    (hx : w ∈ (extChartAt cylModel x).source)
    (hy : w ∈ (extChartAt cylModel y).source) (v : Coordinates 2) :
    (cylLinear y).symm (tangentCoordChange cylModel x y w v) = (cylLinear x).symm v := by
  obtain ⟨z, hz, rfl⟩ := liftPoint_surj w
  have h := congrArg (fun f : ℂ →L[ℝ] Coordinates 2 ↦ f ((cylLinear x).symm v))
    (cyl_coordChange x y hz hx hy)
  apply (cylLinear y).injective
  simpa using h


theorem strip_open : IsOpen (verticalStrip 0 1) :=
  isOpen_Ioo.preimage Complex.continuous_re

theorem strip_subset : verticalStrip 0 1 ⊆ verticalClosedStrip 0 1 :=
  preimage_mono Ioo_subset_Icc_self

theorem strip_closure : closure (verticalStrip 0 1) = verticalClosedStrip 0 1 := by
  rw [verticalStrip, verticalClosedStrip, Complex.closure_preimage_re, closure_Ioo zero_ne_one]

theorem chart_lift_smooth (x : Cylinder) {z : ℂ}
    (hz : z ∈ verticalClosedStrip 0 1)
    (hx : liftPoint z ∈ (extChartAt cylModel x).source) :
    ContDiffWithinAt ℝ ∞ (extChartAt cylModel x ∘ liftPoint) (verticalClosedStrip 0 1) z := by
  obtain ⟨d, hd⟩ := chart_lift_affine x hx
  exact (((cylLinear x).toContinuousLinearMap.contDiff.add contDiff_const).contDiffWithinAt
    (x := z)).congr_of_eventuallyEq hd (hd.eq_of_nhdsWithin hz)

noncomputable def liftForm {p : ℕ} (w : Form 2 p Cylinder)
    (z : ℂ) : ℂ [⋀^Fin p]→L[ℝ] ℝ :=
  (w (liftPoint z)).compContinuousLinearMap (cylLinear (liftPoint z)).toContinuousLinearMap

noncomputable def transportForm {p : ℕ} (form : ℂ [⋀^Fin p]→L[ℝ] ℝ) : Form 2 p Cylinder :=
  fun x ↦ form.compContinuousLinearMap (cylLinear x).symm.toContinuousLinearMap

theorem liftForm_transport {p : ℕ} (form : ℂ [⋀^Fin p]→L[ℝ] ℝ) (z : ℂ) :
    liftForm (transportForm form) z = form := by
  ext v
  simp [liftForm, transportForm, Function.comp_def]

theorem transport_chart {p : ℕ} (form : ℂ [⋀^Fin p]→L[ℝ] ℝ) (x : Cylinder) :
    EqOn (formInChart cylModel (transportForm form) x)
      (fun _ ↦ form.compContinuousLinearMap (cylLinear x).symm.toContinuousLinearMap)
      (extChartAt cylModel x).target := by
  intro u hu
  let y := (extChartAt cylModel x).symm u
  have hx : y ∈ (extChartAt cylModel x).source := (extChartAt cylModel x).map_target hu
  have hy : y ∈ (extChartAt cylModel y).source := mem_extChartAt_source y
  ext v
  change form (fun i ↦ (cylLinear y).symm (tangentCoordChange cylModel x y y (v i))) =
    form (fun i ↦ (cylLinear x).symm (v i))
  simp only [cyl_coordChange_inv x y y hx hy]

theorem transport_smooth {p : ℕ} (form : ℂ [⋀^Fin p]→L[ℝ] ℝ) :
    IsSmoothForm cylModel (transportForm form) :=
  fun x ↦ contDiffOn_const.congr (transport_chart form x)

theorem transport_closed {p : ℕ} (form : ℂ [⋀^Fin p]→L[ℝ] ℝ) :
    exteriorDerivative cylModel (transportForm form) = 0 := by
  funext x
  unfold exteriorDerivative
  rw [extDerivWithin_congr' (transport_chart form x) (mem_extChartAt_target x)]
  ext v
  simp [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

theorem liftForm_in_chart {p : ℕ} (w : Form 2 p Cylinder) (x : Cylinder)
    {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1)
    (hx : liftPoint z ∈ (extChartAt cylModel x).source) :
    liftForm w z = (formInChart cylModel w x (extChartAt cylModel x (liftPoint z))).compContinuousLinearMap
      (cylLinear x).toContinuousLinearMap := by
  unfold formInChart
  rw [(extChartAt cylModel x).left_inv hx]
  ext v
  change w (liftPoint z) (fun i ↦ cylLinear (liftPoint z) (v i)) =
    w (liftPoint z) (fun i ↦ tangentCoordChange cylModel x (liftPoint z) (liftPoint z)
      (cylLinear x (v i)))
  have h := cyl_coordChange x (liftPoint z) hz hx (mem_extChartAt_source _)
  congr 1
  funext i
  exact (congrArg (fun f : ℂ →L[ℝ] Coordinates 2 ↦ f (v i)) h).symm

theorem liftForm_smooth {p : ℕ} {w : Form 2 p Cylinder}
    (hw : IsSmoothForm cylModel w) : ContDiffOn ℝ ∞ (liftForm w) (verticalClosedStrip 0 1) := by
  intro z hz
  let x := liftPoint z
  let S := verticalClosedStrip 0 1
  let U := liftPoint ⁻¹' (extChartAt cylModel x).source
  have hx : x ∈ (extChartAt cylModel x).source := mem_extChartAt_source _
  have hU : U ∈ 𝓝 z := (isOpen_extChartAt_source x).preimage liftPoint_continuous |>.mem_nhds hx
  have hm : MapsTo (extChartAt cylModel x ∘ liftPoint) (S ∩ U) (extChartAt cylModel x).target :=
    fun _ hu ↦ (extChartAt cylModel x).map_source hu.2
  have hD := (hw x _ (hm ⟨hz, hx⟩)).comp z ((chart_lift_smooth x hz hx).mono inter_subset_left) hm
  have hC := (ContinuousAlternatingMap.compContinuousLinearMapCLM
    (ι := Fin p) (F := ℝ) (cylLinear x).toContinuousLinearMap).contDiff.comp_contDiffWithinAt hD
  apply ContDiffWithinAt.congr_set (s := S ∩ U)
  · exact hC.congr (fun _ hu ↦ liftForm_in_chart w x hu.1 hu.2) (liftForm_in_chart w x hz hx)
  · filter_upwards [hU] with u hu
    exact propext (and_iff_left hu)

theorem liftForm_extDeriv {p : ℕ} {w : Form 2 p Cylinder}
    (hw : IsSmoothForm cylModel w) {z : ℂ} (hz : z ∈ verticalStrip 0 1) :
    extDeriv (liftForm w) z = liftForm (exteriorDerivative cylModel w) z := by
  let x := liftPoint z
  let S := verticalStrip 0 1
  let U := S ∩ liftPoint ⁻¹' (extChartAt cylModel x).source
  let f := extChartAt cylModel x ∘ liftPoint
  let form := formInChart cylModel w x
  have hx : x ∈ (extChartAt cylModel x).source := mem_extChartAt_source _
  have hU : IsOpen U := strip_open.inter ((isOpen_extChartAt_source x).preimage liftPoint_continuous)
  have hzU : z ∈ U := ⟨hz, hx⟩
  have hm : MapsTo f U (extChartAt cylModel x).target :=
    fun _ hu ↦ (extChartAt cylModel x).map_source hu.2
  have hdf (u : ℂ) (hu : u ∈ U) : fderivWithin ℝ f U u = (cylLinear x).toContinuousLinearMap :=
    ((chart_lift_hasFDeriv x (strip_subset hu.1) hu.2).mono
      (fun _ ht ↦ strip_subset ht.1)).fderivWithin (hU.uniqueDiffWithinAt hu)
  have he := extDerivWithin_pullback ((hw x _ (hm hzU)).differentiableWithinAt (by simp))
    ((chart_lift_smooth x (strip_subset hz) hx).mono (fun _ hu ↦ strip_subset hu.1))
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) hU.uniqueDiffOn
    (subset_closure (by simpa [hU.interior_eq] using hzU)) hzU hm
  have heq : EqOn (liftForm w) (fun u ↦ (form (f u)).compContinuousLinearMap (fderivWithin ℝ f U u))
      U := by
    intro u hu
    change liftForm w u = (form (f u)).compContinuousLinearMap (fderivWithin ℝ f U u)
    rw [hdf u hu]
    exact liftForm_in_chart w x (strip_subset hu.1) hu.2
  have hext : extDeriv (liftForm w) z = extDerivWithin (liftForm w) U z := by
    simp [extDeriv, extDerivWithin, fderivWithin_of_mem_nhds (hU.mem_nhds hzU)]
  rw [hext, extDerivWithin_congr' heq hzU, he, hdf z hzU]
  rfl


open Bundle Complex
open scoped ComplexConjugate

noncomputable def flatInner (x : Cylinder) : Coordinates 2 →L[ℝ] Coordinates 2 →L[ℝ] ℝ :=
  (innerSL ℝ (E := ℂ)).bilinearComp (cylLinear x).symm.toContinuousLinearMap
    (cylLinear x).symm.toContinuousLinearMap

theorem flatInner_apply (x : Cylinder) (v w : Coordinates 2) :
    flatInner x v w = inner ℝ ((cylLinear x).symm v) ((cylLinear x).symm w) := rfl

theorem flatInner_triv (x y : Cylinder) (hy : y ∈ (extChartAt cylModel x).source) :
    (trivializationAt (Coordinates 2 →L[ℝ] Coordinates 2 →L[ℝ] ℝ)
      (fun z ↦ TangentSpace cylModel z →L[ℝ] TangentSpace cylModel z →L[ℝ] ℝ) x
      ⟨y, flatInner y⟩).2 = flatInner x := by
  ext v w
  rw [MixedUniverse.inner_trivialization cylModel flatInner x y hy v w]
  change inner ℝ ((cylLinear y).symm (tangentCoordChange cylModel x y y v))
    ((cylLinear y).symm (tangentCoordChange cylModel x y y w)) = _
  rw [cyl_coordChange_inv x y y hy (mem_extChartAt_source y) v,
    cyl_coordChange_inv x y y hy (mem_extChartAt_source y) w]
  exact (flatInner_apply x v w).symm

noncomputable def flatMetric : SmoothMetric cylModel Cylinder where
  inner := flatInner
  symm x v w := by
    change flatInner x (v : Coordinates 2) (w : Coordinates 2) = flatInner x w v
    change inner ℝ ((cylLinear x).symm v) ((cylLinear x).symm w) =
      inner ℝ ((cylLinear x).symm w) ((cylLinear x).symm v)
    exact real_inner_comm _ _
  pos x v hv := by
    change 0 < flatInner x (v : Coordinates 2) v
    exact real_inner_self_pos.mpr (fun h ↦ hv ((cylLinear x).symm.injective (h.trans (map_zero _).symm)))
  isVonNBounded x := by
    change Bornology.IsVonNBounded ℝ {v : Coordinates 2 | flatInner x v v < 1}
    refine Bornology.IsVonNBounded.subset ?_ ((NormedSpace.isVonNBounded_ball ℝ ℂ 1).image
      (cylLinear x).toContinuousLinearMap)
    intro v hv
    refine ⟨(cylLinear x).symm v, ?_, (cylLinear x).apply_symm_apply v⟩
    change flatInner x v v < 1 at hv
    rw [flatInner_apply, real_inner_self_eq_norm_sq] at hv
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg ((cylLinear x).symm v)]
  contMDiff := by
    intro x
    refine (contMDiffAt_section (IB := cylModel) (n := ∞)
      (F := Coordinates 2 →L[ℝ] Coordinates 2 →L[ℝ] ℝ)
      (E := fun y : Cylinder ↦ TangentSpace cylModel y →L[ℝ] TangentSpace cylModel y →L[ℝ] ℝ)
      (s := fun y ↦ (flatInner y :
        TangentSpace cylModel y →L[ℝ] TangentSpace cylModel y →L[ℝ] ℝ)) x).2 ?_
    apply (contMDiffAt_const (c := flatInner x)).congr_of_eventuallyEq
    filter_upwards [extChartAt_source_mem_nhds (I := cylModel) x] with y hy
    exact flatInner_triv x y hy

local instance : Fact (Module.finrank ℝ ℂ = 2) := Complex.finrank_real_complex_fact

noncomputable def planeVolume : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  { Complex.orientation.volumeForm with
    cont := by
      have he : (fun v : Fin 2 → ℂ ↦ Complex.orientation.volumeForm v) =
          fun v ↦ (conj (v 0) * v 1).im := by
        funext v
        rw [← Complex.areaForm, Complex.orientation.areaForm_to_volumeForm]
        congr 1
        funext i
        fin_cases i <;> rfl
      change Continuous (fun v : Fin 2 → ℂ ↦ Complex.orientation.volumeForm v)
      rw [he]
      fun_prop }

noncomputable def flatVolume : Form 2 2 Cylinder := transportForm planeVolume

theorem flatVolume_isOriented : IsOrientedVolume cylModel flatMetric flatVolume := by
  refine ⟨transport_smooth _, ?_⟩
  intro x e he
  let v : Fin 2 → ℂ := (cylLinear x).symm ∘ e
  have hinner (i j : Fin 2) : inner ℝ (v i) (v j) = if i = j then 1 else 0 := by
    have hh := he i j
    change flatInner x (e i) (e j) = _ at hh
    exact hh
  have ho : Pairwise fun i j ↦ inner ℝ (v i) (v j) = 0 :=
    fun i j hij ↦ (hinner i j).trans (if_neg hij)
  have hnorm (i : Fin 2) : ‖v i‖ = 1 := by
    have h := hinner i i
    rw [if_pos rfl, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (v i)]
  change |Complex.orientation.volumeForm v| = 1
  rw [Complex.orientation.abs_volumeForm_apply_of_pairwise_orthogonal ho]
  simp [hnorm]


theorem exp_hasMFDeriv (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Circle.exp t (ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨Circle.exp.continuous.continuousAt, ?_⟩
  have h := inverse_exp_local_affine (chartAt ℝ (Circle.exp t))
    (exp_chartAt_eq (Circle.exp t)) (mem_chart_source ℝ (Circle.exp t))
  change HasFDerivWithinAt (fun u ↦ chartAt ℝ (Circle.exp t) (Circle.exp u)) _ (range 𝓘(ℝ, ℝ)) t
  exact ((ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.add_const
    (chartAt ℝ (Circle.exp t) (Circle.exp t) - t)).congr_of_eventuallyEq h |>.hasFDerivWithinAt

theorem exp_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Circle.exp := by
  intro t
  rw [contMDiffAt_iff]
  refine ⟨Circle.exp.continuous.continuousAt, ?_⟩
  have h := inverse_exp_local_affine (chartAt ℝ (Circle.exp t))
    (exp_chartAt_eq (Circle.exp t)) (mem_chart_source ℝ (Circle.exp t))
  change ContDiffWithinAt ℝ ∞ (fun u ↦ chartAt ℝ (Circle.exp t) (Circle.exp u)) _ t
  exact (((contDiff_id.add contDiff_const).contDiffAt : ContDiffAt ℝ ∞
    (fun u : ℝ ↦ u + (chartAt ℝ (Circle.exp t) (Circle.exp t) - t)) t).congr_of_eventuallyEq h).contDiffWithinAt

theorem cyl_trans_hasMFDeriv (x : Cylinder) :
    HasMFDerivAt cylProd cylModel id x toTwo.toContinuousLinearMap := by
  refine ⟨continuousAt_id, ?_⟩
  have he : writtenInExtChartAt cylProd cylModel x id =ᶠ[𝓝[range cylProd] (extChartAt cylProd x x)] toTwo := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := cylProd) x] with y hy
    change extChartAt cylModel x ((extChartAt cylProd x).symm y) = toTwo y
    rw [cylProd.coe_extChartAt_transContinuousLinearEquiv toTwo, comp_apply,
      (extChartAt cylProd x).right_inv hy]
  exact toTwo.toContinuousLinearMap.hasFDerivWithinAt.congr_of_eventuallyEq he
    (he.eq_of_nhdsWithin (mem_range_self _))

section Arcs
variable {l r : ℝ} [Fact (l < r)]

abbrev Arc (l r : ℝ) := Icc l r ⊕ Icc l r

noncomputable abbrev arcModel := modelWithCornersEuclideanHalfSpace 1

noncomputable def arcComponent (k : Icc (0 : ℝ) 1) (q : Icc l r) : Cylinder :=
  (k, Circle.exp q.val)

noncomputable def arc : Arc l r → Cylinder := Sum.elim (arcComponent ⊥) (arcComponent ⊤)

theorem arcComponent_smooth (k : Icc (0 : ℝ) 1) :
    ContMDiff arcModel cylModel ∞ (arcComponent (l := l) (r := r) k) := by
  rw [toTwo.contMDiff_transContinuousLinearEquiv_right]
  exact contMDiff_const.prodMk (exp_smooth.comp contMDiff_subtypeVal_Icc)

theorem arc_smooth : ContMDiff arcModel cylModel ∞ (arc (l := l) (r := r)) :=
  (arcComponent_smooth ⊥).sumElim (arcComponent_smooth ⊤)

theorem arcComponent_mfderiv (k : Icc (0 : ℝ) 1) (q : Icc l r) :
    mfderiv arcModel cylModel (arcComponent k) q =
      toTwo.toContinuousLinearMap.comp
        (ContinuousLinearMap.prod 0 (mfderiv arcModel 𝓘(ℝ, ℝ) (Subtype.val : Icc l r → ℝ) q)) := by
  have hm : MDifferentiableAt arcModel 𝓘(ℝ, ℝ) (Subtype.val : Icc l r → ℝ) q :=
    (contMDiff_subtypeVal_Icc (n := ∞) q).mdifferentiableAt (by simp)
  have hθ := (exp_hasMFDeriv q.val).comp q hm.hasMFDerivAt
  have he := (hasMFDerivAt_const (I := arcModel) (I' := modelWithCornersEuclideanHalfSpace 1)
    (x := q) (c := k)).prodMk hθ
  have hd := ((cyl_trans_hasMFDeriv (arcComponent k q)).comp q he).mfderiv
  change mfderiv arcModel cylModel (arcComponent k) q = _ at hd
  ext v
  have hh := congrArg (fun f : Coordinates 1 →L[ℝ] Coordinates 2 ↦ f v) hd
  exact hh

theorem arc_mfderiv_inl (q : Icc l r) :
    mfderiv arcModel cylModel (arc (l := l) (r := r)) (Sum.inl q) =
      mfderiv arcModel cylModel (arcComponent ⊥) q := by
  have h := (arc_smooth (l := l) (r := r) (Sum.inl q)).mdifferentiableAt (by simp)
  have hd := (mfderiv_comp q h (hasMFDerivAt_inl (I := arcModel)).mdifferentiableAt).symm
  have hi : mfderiv arcModel arcModel (Sum.inl : Icc l r → Arc l r) q =
      ContinuousLinearMap.id ℝ (TangentSpace arcModel q) := mfderiv_sumInl (p := Sum.inl q)
  rw [hi] at hd
  ext v
  exact congrArg (fun f : Coordinates 1 →L[ℝ] Coordinates 2 ↦ f v) hd

theorem arc_mfderiv_inr (q : Icc l r) :
    mfderiv arcModel cylModel (arc (l := l) (r := r)) (Sum.inr q) =
      mfderiv arcModel cylModel (arcComponent ⊤) q := by
  have h := (arc_smooth (l := l) (r := r) (Sum.inr q)).mdifferentiableAt (by simp)
  have hd := (mfderiv_comp q h (hasMFDerivAt_inr (I := arcModel)).mdifferentiableAt).symm
  rw [mfderiv_sumInr (q' := q)] at hd
  ext v
  exact congrArg (fun f : Coordinates 1 →L[ℝ] Coordinates 2 ↦ f v) hd

theorem arcComponent_mfderiv_frame (k : Icc (0 : ℝ) 1) (q : Icc l r) :
    mfderiv arcModel cylModel (arcComponent k) q 1 = cylLinear (arcComponent k q) Complex.I := by
  rw [arcComponent_mfderiv]
  change toTwo (0, mfderiv arcModel 𝓘(ℝ, ℝ) (Subtype.val : Icc l r → ℝ) q 1) = _
  rw [mfderiv_subtypeVal_Icc_one, toTwo_apply]
  simp [cylLinear, normalSign]
  rfl

theorem arc_embed (hw : r - l < 2 * Real.pi) :
    OMA.S_mo_116390.IsSmoothEmbedding cylModel arcModel (arc (l := l) (r := r)) := by
  have hc := (arc_smooth (l := l) (r := r)).continuous
  have he : Injective (arc (l := l) (r := r)) := by
    have hinj := Circle.exp_injOn_Icc hw
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (Subtype.ext (hinj x.prop y.prop (congrArg Prod.snd h)))
    · have hh : (0 : ℝ) = 1 := congrArg (fun v : Cylinder ↦ v.1.val) h
      exact (zero_ne_one hh).elim
    · have hh : (1 : ℝ) = 0 := congrArg (fun v : Cylinder ↦ v.1.val) h
      exact (one_ne_zero hh).elim
    · exact congrArg Sum.inr (Subtype.ext (hinj x.prop y.prop (congrArg Prod.snd h)))
  refine ⟨(hc.isClosedEmbedding he).isEmbedding, arc_smooth, ?_⟩
  have h1 (k : Icc (0 : ℝ) 1) (q : Icc l r) : Injective (mfderiv arcModel cylModel (arcComponent k) q) := by
    let f := mfderiv arcModel cylModel (arcComponent k) q
    have h1' : f 1 ≠ 0 := by
      rw [show f 1 = _ from arcComponent_mfderiv_frame k q]
      exact fun h ↦ Complex.I_ne_zero ((cylLinear (arcComponent k q)).injective (h.trans (map_zero _).symm))
    have hn : (1 : TangentSpace arcModel q) ≠ 0 := fun h ↦ h1' (by rw [h, map_zero])
    have hdim : Module.finrank ℝ (TangentSpace arcModel q) = 1 := finrank_euclideanSpace_fin
    have hspan := (finrank_eq_one_iff_of_nonzero' (K := ℝ) 1 hn).mp hdim
    apply (LinearMap.ker_eq_bot (f := f.toLinearMap)).mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    change f v = 0 at hv
    obtain ⟨c, rfl⟩ := hspan v
    rw [map_smul, smul_eq_zero] at hv
    simp [hv.resolve_right h1']
  rintro (q | q)
  · rw [arc_mfderiv_inl]
    exact h1 ⊥ q
  · rw [arc_mfderiv_inr]
    exact h1 ⊤ q

end Arcs

local instance negPi_lt_zero : Fact (-Real.pi < 0) := ⟨by linarith [Real.pi_pos]⟩
local instance zero_lt_pi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

noncomputable abbrev a : Arc (-Real.pi) 0 → Cylinder := arc
noncomputable abbrev b : Arc 0 Real.pi → Cylinder := arc

theorem cylinder_boundary :
    cylModel.boundary Cylinder = ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) ×ˢ univ := by
  have hr : range cylModel = toTwo '' range cylProd :=
    cylProd.transContinuousLinearEquiv_range toTwo
  have hf : toTwo '' frontier (range cylProd) = frontier (toTwo '' range cylProd) :=
    toTwo.toHomeomorph.image_frontier (range cylProd)
  have he : cylModel.boundary Cylinder = cylProd.boundary Cylinder := by
    ext x
    change cylModel.IsBoundaryPoint x ↔ cylProd.IsBoundaryPoint x
    rw [cylModel.isBoundaryPoint_iff, cylProd.isBoundaryPoint_iff,
      cylProd.coe_extChartAt_transContinuousLinearEquiv toTwo, comp_apply, hr, ← hf]
    exact toTwo.injective.mem_set_image
  rw [he, cylProd, ModelWithCorners.boundary_of_boundaryless_right, boundary_Icc]
  rfl

theorem arc_range {l r : ℝ} [Fact (l < r)] :
    range (arc (l := l) (r := r)) =
      ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) ×ˢ (Circle.exp '' Icc l r) := by
  ext x
  constructor
  · rintro ⟨q | q, rfl⟩
    · exact ⟨Or.inl rfl, ⟨q.val, q.prop, rfl⟩⟩
    · exact ⟨Or.inr rfl, ⟨q.val, q.prop, rfl⟩⟩
  · rintro ⟨hk, t, ht, he⟩
    rcases x with ⟨k, θ⟩
    change k ∈ ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) at hk
    change Circle.exp t = θ at he
    rcases hk with (rfl | rfl)
    · exact ⟨Sum.inl ⟨t, ht⟩, Prod.ext rfl he⟩
    · exact ⟨Sum.inr ⟨t, ht⟩, Prod.ext rfl he⟩

theorem arc_cover : range a ∪ range b = cylModel.boundary Cylinder := by
  rw [arc_range, arc_range, cylinder_boundary]
  ext x
  constructor
  · rintro (h | h) <;> exact ⟨h.1, mem_univ _⟩
  · rintro ⟨hk, _⟩
    obtain ⟨θ, hθ, h⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ x.2)
    by_cases hle : θ ≤ 0
    · exact Or.inl ⟨hk, θ, ⟨hθ.1.le, hle⟩, h⟩
    · exact Or.inr ⟨hk, θ, ⟨(lt_of_not_ge hle).le, hθ.2⟩, h⟩

theorem arc_endpoint_image {l r : ℝ} [Fact (l < r)] :
    arc (l := l) (r := r) '' arcModel.boundary (Arc l r) =
      ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) ×ˢ {Circle.exp l, Circle.exp r} := by
  rw [ModelWithCorners.boundary_disjointUnion, boundary_Icc, image_union, image_image, image_image]
  ext x
  simp only [image_insert_eq, image_singleton, mem_union, mem_insert_iff, mem_singleton_iff,
    mem_prod]
  constructor
  · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp [arc, arcComponent]
  · rcases x with ⟨k, θ⟩
    rintro ⟨rfl | rfl, rfl | rfl⟩ <;> simp [arc, arcComponent]

theorem exp_neg_pi_eq : Circle.exp (-Real.pi) = Circle.exp Real.pi := by
  simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
    (Circle.exp_add_two_pi (-Real.pi)).symm

theorem semicircle_inter :
    Circle.exp '' Icc (-Real.pi) 0 ∩ Circle.exp '' Icc 0 Real.pi =
      {Circle.exp 0, Circle.exp Real.pi} := by
  ext x
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, t, ht, he⟩
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · have hp : (0 : ℝ) < Real.pi := Real.pi_pos
      have h := Circle.exp_injOn_Ico (a := -Real.pi) (b := Real.pi)
        (by linarith) ⟨by linarith [ht.1], hlt⟩ ⟨hs.1, hs.2.trans_lt hp⟩ he
      have hS : s = 0 := le_antisymm hs.2 (h ▸ ht.1)
      exact Or.inl (congrArg Circle.exp hS)
    · exact Or.inr he.symm
  · rintro (rfl | rfl)
    · exact ⟨⟨0, ⟨by linarith [Real.pi_pos], le_rfl⟩, rfl⟩,
        ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, rfl⟩⟩
    · exact ⟨⟨-Real.pi, ⟨le_rfl, by linarith [Real.pi_pos]⟩, exp_neg_pi_eq⟩,
        ⟨Real.pi, ⟨Real.pi_pos.le, le_rfl⟩, rfl⟩⟩

theorem arc_inter_right : b '' arcModel.boundary (Arc 0 Real.pi) = range a ∩ range b := by
  rw [arc_endpoint_image, arc_range, arc_range, Set.prod_inter_prod, inter_self, semicircle_inter]

theorem arc_inter_left : a '' arcModel.boundary (Arc (-Real.pi) 0) = range a ∩ range b := by
  rw [arc_endpoint_image, exp_neg_pi_eq, arc_inter_right.symm, arc_endpoint_image]
  rw [Set.pair_comm (Circle.exp Real.pi) (Circle.exp 0)]


open MixedAnalytic

theorem matrix_one_eq (v : Fin 1 → ℂ) : (![v 0] : Fin 1 → ℂ) = v := by
  funext i
  fin_cases i
  rfl

theorem planeVolume_apply (v : Fin 2 → ℂ) : planeVolume v = (conj (v 0) * v 1).im := by
  change Complex.orientation.volumeForm v = _
  rw [← Complex.areaForm, Complex.orientation.areaForm_to_volumeForm]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem star_components {w σ : Form 2 1 Cylinder}
    (hs : IsHodgeStar cylModel flatMetric flatVolume (by decide : 1 ≤ 2) w σ)
    (z : ℂ) :
    imagCoefficient (liftForm σ) z = realCoefficient (liftForm w) z ∧
      realCoefficient (liftForm σ) z = -imagCoefficient (liftForm w) z := by
  let x := liftPoint z
  let e (u v : ℂ) (i : Fin 2) := cylLinear x (![u, v] i)
  have h (u v : ℂ) (he : IsOrthonormalFrame cylModel flatMetric x (e u v)) :
      liftForm σ z ![v] = (conj u * v).im * liftForm w z ![u] := by
    have hh := hs x (e u v) he
    have h0 : (fun j : Fin 1 ↦ e u v (Fin.castLE (by decide : 1 ≤ 2) j)) =
        fun j : Fin 1 ↦ cylLinear x (![u] j) := by
      funext j
      fin_cases j
      rfl
    have h1 : (fun j : Fin 1 ↦ e u v ⟨1 + j.val, by omega⟩) =
        fun j : Fin 1 ↦ cylLinear x (![v] j) := by
      funext j
      fin_cases j
      rfl
    have hvol : flatVolume x (e u v) = (conj u * v).im := by
      change planeVolume (fun i ↦ (cylLinear x).symm (e u v i)) = _
      simp only [planeVolume_apply, e, ContinuousLinearEquiv.symm_apply_apply]
      rfl
    rw [h0, h1, hvol] at hh
    exact hh
  have ho : IsOrthonormalFrame cylModel flatMetric x (e 1 I) := by
    intro i j
    change flatInner x (e 1 I i) (e 1 I j) = _
    rw [flatInner_apply]
    simp only [e, ContinuousLinearEquiv.symm_apply_apply]
    fin_cases i <;> fin_cases j <;> norm_num [Complex.inner, Complex.mul_re]
  have ho' : IsOrthonormalFrame cylModel flatMetric x (e I 1) := by
    intro i j
    change flatInner x (e I 1 i) (e I 1 j) = _
    rw [flatInner_apply]
    simp only [e, ContinuousLinearEquiv.symm_apply_apply]
    fin_cases i <;> fin_cases j <;> norm_num [Complex.inner, Complex.mul_re]
  constructor
  · simpa [realCoefficient, imagCoefficient] using h 1 I ho
  · simpa [realCoefficient, imagCoefficient] using h I 1 ho'

theorem arc_trace {l r : ℝ} [Fact (l < r)] {w : Form 2 1 Cylinder}
    (hw : PullbackVanishes cylModel arcModel (arc (l := l) (r := r)) w)
    {z : ℂ} (hz : liftPoint z ∈ range (arc (l := l) (r := r))) :
    imagCoefficient (liftForm w) z = 0 := by
  obtain ⟨q, hq⟩ := hz
  have h (k : Icc (0 : ℝ) 1) (t : Icc l r)
      (he : arcComponent k t = liftPoint z)
      (ht : (w (arcComponent k t)).compContinuousLinearMap
        (mfderiv arcModel cylModel (arcComponent k) t) = 0) :
      imagCoefficient (liftForm w) z = 0 := by
    have hh := congrArg (fun f : Coordinates 1 [⋀^Fin 1]→L[ℝ] ℝ ↦
      f (fun _ ↦ (1 : TangentSpace arcModel t))) ht
    change w (arcComponent k t) (fun _ ↦ mfderiv arcModel cylModel (arcComponent k) t 1) = 0 at hh
    rw [arcComponent_mfderiv_frame, he] at hh
    simpa [imagCoefficient, liftForm, Function.comp_def, Fin.eq_zero] using hh
  rcases q with t | t
  · have ht := hw (Sum.inl t)
    change (w (arcComponent ⊥ t)).compContinuousLinearMap
      (mfderiv arcModel cylModel arc (Sum.inl t)) = 0 at ht
    rw [arc_mfderiv_inl] at ht
    exact h ⊥ t hq ht
  · have ht := hw (Sum.inr t)
    change (w (arcComponent ⊤ t)).compContinuousLinearMap
      (mfderiv arcModel cylModel arc (Sum.inr t)) = 0 at ht
    rw [arc_mfderiv_inr] at ht
    exact h ⊤ t hq ht

theorem liftPoint_edge (z : ℂ) (hz : z.re = 0 ∨ z.re = 1) :
    liftPoint z ∈ range a ∪ range b := by
  rw [arc_cover, cylinder_boundary]
  refine ⟨?_, mem_univ _⟩
  rcases hz with h | h
  · left
    apply Subtype.ext
    simp [liftPoint, h, projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Icc 0 1 by simp)]
  · right
    apply Subtype.ext
    simp [liftPoint, h, projIcc_of_mem zero_le_one (show (1 : ℝ) ∈ Icc 0 1 by simp)]

def bZero : Icc (0 : ℝ) Real.pi := ⟨0, le_rfl, Real.pi_pos.le⟩

def aZero : Icc (-Real.pi) 0 := ⟨0, by linarith [Real.pi_pos], le_rfl⟩

theorem liftPoint_at_zero_left : liftPoint 0 = b (Sum.inl bZero) := by
  apply Prod.ext
  · apply Subtype.ext
    change (projIcc 0 1 zero_le_one 0).val = (0 : ℝ)
    rw [projIcc_of_mem zero_le_one (by simp : (0 : ℝ) ∈ Icc 0 1)]
  · simp [liftPoint, b, arc, arcComponent, bZero]

theorem liftPoint_at_zero_right : liftPoint 0 = a (Sum.inl aZero) := by
  apply Prod.ext
  · apply Subtype.ext
    change (projIcc 0 1 zero_le_one 0).val = (0 : ℝ)
    rw [projIcc_of_mem zero_le_one (by simp : (0 : ℝ) ∈ Icc 0 1)]
  · simp [liftPoint, a, arc, arcComponent, aZero]

theorem liftCoefficient_bounded {w : Form 2 1 Cylinder} (hw : IsSmoothForm cylModel w) :
    ∃ K : ℝ, ∀ z ∈ verticalClosedStrip 0 1, ‖complexCoefficient (liftForm w) z‖ ≤ K := by
  let F := complexCoefficient (liftForm w)
  let R := Complex.re ⁻¹' Icc (0 : ℝ) 1 ∩ Complex.im ⁻¹' Icc (-Real.pi) Real.pi
  have hc : IsCompact R := by
    have hh := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := -Real.pi) (b := Real.pi))
    have hR : R = Complex.equivRealProdCLM.toHomeomorph ⁻¹'
        (Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi) := by
      ext z
      change (z.re ∈ Icc 0 1 ∧ z.im ∈ Icc (-Real.pi) Real.pi) ↔
        (z.re, z.im) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi
      rfl
    rw [hR]
    exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr hh
  have hF := complexCoefficient_continuousOn (liftForm_smooth hw).continuousOn
  obtain ⟨K, hK⟩ := hc.bddAbove_image (hF.norm.mono (fun _ hz ↦ hz.1))
  refine ⟨K, fun z hz ↦ ?_⟩
  obtain ⟨t, ht, he⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ (Circle.exp z.im))
  let u : ℂ := ⟨z.re, t⟩
  have hu : u ∈ R := ⟨hz, ⟨ht.1.le, ht.2⟩⟩
  have hp : liftPoint u = liftPoint z := Prod.ext rfl he
  have hfu : F u = F z := by
    simp only [F, complexCoefficient, realCoefficient, imagCoefficient, liftForm, hp]
  change ‖F z‖ ≤ K
  rw [← hfu]
  exact hK (mem_image_of_mem _ hu)

theorem lift_closed {w : Form 2 1 Cylinder} (hw : IsSmoothForm cylModel w)
    (hd : exteriorDerivative cylModel w = 0) {z : ℂ} (hz : z ∈ verticalStrip 0 1) :
    extDeriv (liftForm w) z = 0 := by
  rw [liftForm_extDeriv hw hz, hd]
  ext v
  rfl

theorem lift_differentiableAt {p : ℕ} {w : Form 2 p Cylinder} (hw : IsSmoothForm cylModel w)
    {z : ℂ} (hz : z ∈ verticalStrip 0 1) : DifferentiableAt ℝ (liftForm w) z :=
  ((liftForm_smooth hw z (strip_subset hz)).contDiffAt
    (Filter.mem_of_superset (strip_open.mem_nhds hz) strip_subset)).differentiableAt (by simp)

theorem mixed_harmonic_zero {w σ : Form 2 1 Cylinder}
    (hw : IsSmoothForm cylModel w) (hσ : IsSmoothForm cylModel σ)
    (hw' : exteriorDerivative cylModel w = 0) (hσ' : exteriorDerivative cylModel σ = 0)
    (hb : PullbackVanishes cylModel arcModel b w) (ha : PullbackVanishes cylModel arcModel a σ)
    (hs : IsHodgeStar cylModel flatMetric flatVolume (by decide : 1 ≤ 2) w σ) :
    w = 0 := by
  let F := complexCoefficient (liftForm w)
  have hF : DiffContOnCl ℂ F (verticalStrip 0 1) := by
    refine ⟨fun z hz ↦ ?_, ?_⟩
    · exact (complexCoefficient_differentiable (lift_differentiableAt hw hz)
        (lift_differentiableAt hσ hz) (lift_closed hw hw' hz) (lift_closed hσ hσ' hz)
        (Filter.Eventually.of_forall fun u ↦ (star_components hs u).1)
        (Filter.Eventually.of_forall fun u ↦ (star_components hs u).2)).differentiableWithinAt
    · rw [strip_closure]
      exact complexCoefficient_continuousOn (liftForm_smooth hw).continuousOn
  have hfRe (z : ℂ) : (F z).re = realCoefficient (liftForm w) z := rfl
  have hfIm (z : ℂ) : (F z).im = -imagCoefficient (liftForm w) z := rfl
  have ha' (z : ℂ) (hz : liftPoint z ∈ range a) : (F z).re = 0 :=
    (hfRe z).trans ((star_components hs z).1.symm.trans (arc_trace ha hz))
  have hb' (z : ℂ) (hz : liftPoint z ∈ range b) : (F z).im = 0 := by
    rw [hfIm z, arc_trace hb hz, neg_zero]
  have hz0 : (0 : ℂ) ∈ verticalClosedStrip 0 1 := by simp [verticalClosedStrip]
  have hzero := mixed_strip_vanishes F hF (liftCoefficient_bounded hw)
    (fun z hz ↦ (liftPoint_edge z hz).imp (ha' z) (hb' z))
    ⟨0, hz0, ha' 0 ⟨_, liftPoint_at_zero_right.symm⟩⟩
    ⟨0, hz0, hb' 0 ⟨_, liftPoint_at_zero_left.symm⟩⟩
  funext x
  obtain ⟨z, hz, rfl⟩ := liftPoint_surj x
  have hre : liftForm w z ![1] = 0 := by simpa [hfRe z, realCoefficient] using congrArg Complex.re (hzero z hz)
  have him : liftForm w z ![I] = 0 := by simpa [hfIm z, imagCoefficient] using congrArg Complex.im (hzero z hz)
  let hlin := (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).symm (liftForm w z)
  have hzero' : liftForm w z = 0 := by
    have hp (a : ℂ) : hlin a = liftForm w z ![a] := by
      change ((ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).symm
        (liftForm w z)) a = _
      rw [ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply]
      congr 1
      funext i
      fin_cases i
      rfl
    have he : hlin 1 = 0 ∧ hlin I = 0 := ⟨(hp 1).trans hre, (hp I).trans him⟩
    ext v
    rw [← matrix_one_eq v, ← hp]
    have hd : (v 0).re • (1 : ℂ) + (v 0).im • I = v 0 := by
      simpa only [Complex.real_smul, mul_one] using Complex.re_add_im (v 0)
    calc
      hlin (v 0) = hlin ((v 0).re • (1 : ℂ) + (v 0).im • I) := congrArg hlin hd.symm
      _ = 0 := by rw [map_add, map_smul, map_smul, he.1, he.2, smul_zero, smul_zero, add_zero]
  ext v
  have hh := congrArg (fun f : ℂ [⋀^Fin 1]→L[ℝ] ℝ ↦ f (fun i ↦ (cylLinear (liftPoint z)).symm (v i))) hzero'
  simpa [liftForm, Function.comp_def] using hh

noncomputable def dtPlane : ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ 0 Complex.reCLM

noncomputable def dt : Form 2 1 Cylinder := transportForm dtPlane

theorem dt_vanishes : PullbackVanishes cylModel arcModel b dt := by
  have h (k : Icc (0 : ℝ) 1) (q : Icc (0 : ℝ) Real.pi) :
      (dt (arcComponent k q)).compContinuousLinearMap
        (mfderiv arcModel cylModel (arcComponent k) q) = 0 := by
    ext v
    rw [arcComponent_mfderiv]
    change ((cylLinear (arcComponent k q)).symm
      (toTwo (0, mfderiv arcModel 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) Real.pi → ℝ) q (v 0)))).re = 0
    let t : ℝ := mfderiv arcModel 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) Real.pi → ℝ) q (v 0)
    have hL : cylLinear (arcComponent k q) (↑t * I) = toTwo (0, t) := by
      rw [toTwo_apply]
      simp [cylLinear, Complex.mul_re, Complex.mul_im, normalSign]
    change ((cylLinear (arcComponent k q)).symm (toTwo (0, t))).re = 0
    rw [← hL, ContinuousLinearEquiv.symm_apply_apply]
    simp [Complex.mul_re]
  rintro (q | q)
  · change (dt (arcComponent ⊥ q)).compContinuousLinearMap (mfderiv arcModel cylModel b (Sum.inl q)) = 0
    rw [arc_mfderiv_inl]
    exact h ⊥ q
  · change (dt (arcComponent ⊤ q)).compContinuousLinearMap (mfderiv arcModel cylModel b (Sum.inr q)) = 0
    rw [arc_mfderiv_inr]
    exact h ⊤ q

noncomputable def dtCocycle : RelativeCocycle cylModel arcModel b 1 :=
  ⟨dt, transport_smooth _, dt_vanishes, transport_closed _⟩

theorem liftPoint_at_one_left : liftPoint 1 = b (Sum.inr bZero) := by
  apply Prod.ext
  · apply Subtype.ext
    change (projIcc 0 1 zero_le_one 1).val = (1 : ℝ)
    rw [projIcc_of_mem zero_le_one (by simp : (1 : ℝ) ∈ Icc 0 1)]
  · simp [liftPoint, b, arc, arcComponent, bZero]

theorem dt_no_primitive {η : Form 2 0 Cylinder}
    (hη : IsSmoothForm cylModel η) (hB : PullbackVanishes cylModel arcModel b η)
    (hd : exteriorDerivative cylModel η = dt) : False := by
  let e : Fin 0 → ℂ := fun i ↦ Fin.elim0 i
  let f : ℂ → ℝ := fun z ↦ liftForm η z e
  let u : ℝ → ℝ := fun t ↦ f t
  have hf : ContinuousOn f (verticalClosedStrip 0 1) :=
    (ContinuousAlternatingMap.apply ℝ ℂ ℝ e).continuous.comp_continuousOn
      (liftForm_smooth hη).continuousOn
  have hdiff (z : ℂ) (hz : z ∈ verticalStrip 0 1) : DifferentiableAt ℝ f z :=
    (lift_differentiableAt hη hz).continuousAlternatingMap_apply_const e
  have hu : ContinuousOn u (Icc 0 1) := hf.comp Complex.continuous_ofReal.continuousOn (by
    intro t ht
    exact ht)
  have hvan (q : Arc 0 Real.pi) (t : ℝ) (ht : liftPoint (t : ℂ) = b q) : u t = 0 := by
    have he := congrArg (fun a : Coordinates 1 [⋀^Fin 0]→L[ℝ] ℝ ↦ a (fun i ↦ Fin.elim0 i)) (hB q)
    change η (b q) (fun i : Fin 0 ↦ mfderiv arcModel cylModel b q (Fin.elim0 i)) = 0 at he
    change η (liftPoint (t : ℂ)) (fun i : Fin 0 ↦ cylLinear (liftPoint (t : ℂ)) (e i)) = 0
    rw [ht]
    exact (congrArg (η (b q)) (Subsingleton.elim _ _)).trans he
  have hu0 : u 0 = 0 := hvan (Sum.inl bZero) 0 (by simpa using liftPoint_at_zero_left)
  have hu1 : u 1 = 0 := hvan (Sum.inr bZero) 1 (by simpa using liftPoint_at_one_left)
  have hconst : (fun z ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) (f z)) = liftForm η := by
    funext z
    ext v
    change f z = liftForm η z v
    rw [show v = e from Subsingleton.elim _ _]
  have hD (t : ℝ) (ht : t ∈ Ioo 0 1) : HasDerivAt u 1 t := by
    have ht' : (t : ℂ) ∈ verticalStrip 0 1 := ht
    have hh := liftForm_extDeriv hη ht'
    rw [hd, show dt = transportForm dtPlane from rfl, liftForm_transport, ← hconst,
      extDeriv_constOfIsEmpty] at hh
    have h1 := congrArg (fun a : ℂ [⋀^Fin 1]→L[ℝ] ℝ ↦ a ![1]) hh
    change fderiv ℝ f (t : ℂ) 1 = 1 at h1
    have hcomp := (hdiff t ht').hasFDerivAt.comp t Complex.ofRealCLM.hasFDerivAt
    have hu' : HasDerivAt u (fderiv ℝ f (t : ℂ) 1) t := hcomp.hasDerivAt
    rwa [h1] at hu'
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope u (by norm_num : (0 : ℝ) < 1) hu
    (fun t ht ↦ (hD t ht).differentiableAt.differentiableWithinAt)
  rw [(hD t ht).deriv, hu0, hu1, sub_self, zero_div] at he
  exact one_ne_zero he

open MixedUniverse
open scoped MixedUniverse

universe uH uHA uHB uM uA uB

theorem counterexample (h : type_of% @OMA.S_mo_116390.main.{uH,uHA,uHB,uM,uA,uB}) : False := by
  letI : IsManifold arcModel ∞ (Arc (-Real.pi) 0) := by
    change IsManifold (modelWithCornersEuclideanHalfSpace 1) ∞ (Icc (-Real.pi) 0 ⊕ Icc (-Real.pi) 0)
    infer_instance
  letI : IsManifold arcModel ∞ (Arc 0 Real.pi) := by
    change IsManifold (modelWithCornersEuclideanHalfSpace 1) ∞ (Icc (0 : ℝ) Real.pi ⊕ Icc (0 : ℝ) Real.pi)
    infer_instance
  let C := ULift.{uM} Cylinder
  let A := ULift.{uA} (Arc (-Real.pi) 0)
  let B := ULift.{uB} (Arc 0 Real.pi)
  let L := liftModel.{uH} cylModel
  let LA := liftModel.{uHA} arcModel
  let LB := liftModel.{uHB} arcModel
  letI : SecondCountableTopology C := Homeomorph.ulift.secondCountableTopology
  let aL : A → C := liftMap a
  let bL : B → C := liftMap b
  have ha := arc_embed (l := -Real.pi) (r := 0) (by linarith [Real.pi_pos])
  have hb := arc_embed (l := 0) (r := Real.pi) (by linarith [Real.pi_pos])
  have haL : IsSmoothEmbedding L LA aL := liftEmbedding cylModel arcModel ha
  have hbL : IsSmoothEmbedding L LB bL := liftEmbedding cylModel arcModel hb
  have hcover : range aL ∪ range bL = L.boundary C := by
    change range (liftMap a : A → C) ∪ range (liftMap b : B → C) =
      (liftModel.{uH} cylModel).boundary C
    rw [liftRange, liftRange, liftBoundary, ← preimage_union, arc_cover]
  have hA : aL '' LA.boundary A = range aL ∩ range bL := by
    change (liftMap a : A → C) '' (liftModel.{uHA} arcModel).boundary A =
      range (liftMap a : A → C) ∩ range (liftMap b : B → C)
    rw [liftBoundary, liftImage, liftRange, liftRange, ← preimage_inter, arc_inter_left]
  have hB : bL '' LB.boundary B = range aL ∩ range bL := by
    change (liftMap b : B → C) '' (liftModel.{uHB} arcModel).boundary B =
      range (liftMap a : A → C) ∩ range (liftMap b : B → C)
    rw [liftBoundary, liftImage, liftRange, liftRange, ← preimage_inter, arc_inter_right]
  let g : SmoothMetric L C := liftMetric cylModel flatMetric
  let vol : Form 2 2 C := fun x ↦ flatVolume x.down
  have hvol : IsOrientedVolume L g vol :=
    ⟨(MixedUniverse.liftForm_smooth cylModel vol).2 flatVolume_isOriented.1,
      fun x e he ↦ flatVolume_isOriented.2 x.down e he⟩
  let dtL : Form 2 1 C := fun x ↦ dt x.down
  let cL : RelativeCocycle L LB bL 1 :=
    ⟨dtL, (MixedUniverse.liftForm_smooth cylModel dtL).2 dtCocycle.prop.1,
      (liftForm_pullback cylModel arcModel hb.2.1 dtL).2 dt_vanishes,
      (liftForm_closed cylModel dtL).2 dtCocycle.prop.2.2⟩
  have hex := h 2 1 (by decide) L LA LB
    (liftBoundaryModel cylModel_isBoundaryModel) (liftBoundaryModel (halfSpace_model 1))
    (liftBoundaryModel (halfSpace_model 1)) aL bL haL hbL hcover hA hB g vol hvol
    (Quot.mk _ cL)
  obtain ⟨w, ⟨he, σ, hσ, hstar, hdσ, hAσ⟩, _⟩ := hex
  have hstar' : IsHodgeStar cylModel flatMetric flatVolume (by decide : 1 ≤ 2)
      (fun x ↦ w.val (ULift.up x)) (fun x ↦ σ (ULift.up x)) :=
    fun x e he ↦ hstar (ULift.up x) e he
  have hz := mixed_harmonic_zero
    ((MixedUniverse.liftForm_smooth cylModel w.val).1 w.prop.1)
    ((MixedUniverse.liftForm_smooth cylModel σ).1 hσ)
    ((liftForm_closed cylModel w.val).1 w.prop.2.2)
    ((liftForm_closed cylModel σ).1 hdσ)
    ((liftForm_pullback cylModel arcModel hb.2.1 w.val).1 w.prop.2.1)
    ((liftForm_pullback cylModel arcModel ha.2.1 σ).1 hAσ) hstar'
  have hzL : w.val = 0 := funext fun x ↦ congrFun hz x.down
  obtain ⟨η, hη, hBη, hD⟩ := MixedRelative.quot_one_exact L LB (i := bL) he.symm
  rw [hzL, sub_zero] at hD
  refine dt_no_primitive ((MixedUniverse.liftForm_smooth cylModel η).1 hη)
    ((liftForm_pullback cylModel arcModel hb.2.1 η).1 hBη) ?_
  funext x
  have hx := congrFun hD (ULift.up x)
  change exteriorDerivative (liftModel.{uH} cylModel) η (ULift.up x) = dt x at hx
  rwa [liftForm_derivative] at hx

end FlatCylinder

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116390.main) :=
  FlatCylinder.counterexample
