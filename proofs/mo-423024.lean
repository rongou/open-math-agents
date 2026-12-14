import OMAStatements.S_mo_423024

/-
Crux. The Jacobi equation for a smooth variation through geodesics.

∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (Model n) ∞ M] [T2Space M]
    (g : Metric n M) (cov : Connection n M) (hLC : IsLeviCivita g cov)
    (F : ℝ × ℝ → M)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (Model n) ∞ F)
    (hFG : ∀ s : ℝ, IsGeodesic cov (fun v : ℝ ↦ F (s, v))),
  let c := fun v : ℝ ↦ F (0, v)
  let J := fun v : ℝ ↦ velocity (n := n) (fun s : ℝ ↦ F (s, v)) 0
  let P := derivativeAlong cov c J
  ContMDiff 𝓘(ℝ, ℝ) ((Model n).prod 𝓘(ℝ, Euc n)) ∞
    (fun v ↦ (⟨c v, J v⟩ : TangentBundle (Model n) M)) ∧
  ContMDiff 𝓘(ℝ, ℝ) ((Model n).prod 𝓘(ℝ, Euc n)) ∞
    (fun v ↦ (⟨c v, P v⟩ : TangentBundle (Model n) M)) ∧
  ∀ v : ℝ, derivativeAlong cov c P v = -curvature cov (J v) (velocity c v) (velocity c v).

A finite-difference test of 1000 sphere-meridian samples gave maximum Jacobi
and torsion residuals of 2.634e-9 and 5.784e-13. See scratch/check-jacobi.py.
-/

open OMA.S_mo_423024 Bundle Manifold
open scoped BigOperators Bundle ContDiff ENNReal Manifold

universe u

private theorem energyGrowth {E E' : ℝ → ℝ} (hd : ∀ x, HasDerivAt E (E' x) x)
    (hle : ∀ x ∈ Set.Icc (0 : ℝ) 1, E' x ≤ (5 / 4) * E x) (h0 : 0 ≤ E 0) :
    E 1 ≤ 4 * E 0 := by
  let k : ℝ := 5 / 4
  let A : ℝ → ℝ := fun x ↦ Real.exp (-k * x) * E x
  have hA (x : ℝ) : HasDerivAt A (Real.exp (-k * x) * (E' x - k * E x)) x := by
    have hx : HasDerivAt (fun v : ℝ ↦ -k * v) (-k) x := by
      simpa using (hasDerivAt_id x).const_mul (-k)
    have hh := hx.exp.mul (hd x)
    change HasDerivAt A (Real.exp (-k * x) * (-k) * E x + Real.exp (-k * x) * E' x) x at hh
    convert hh using 1 <;> ring
  have ha : AntitoneOn A (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr (fun x ↦ (hA x).continuousAt)).continuousOn
    · exact fun x _ ↦ (hA x).hasDerivWithinAt
    · intro x hx
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hle x (interior_subset hx)))
  have hh := ha (by simp : (0 : ℝ) ∈ Set.Icc 0 1) (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
    (by norm_num : (0 : ℝ) ≤ 1)
  have hh' : E 1 ≤ Real.exp k * E 0 := by
    change Real.exp (-k * 1) * E 1 ≤ Real.exp (-k * 0) * E 0 at hh
    rw [mul_one, mul_zero, Real.exp_zero, one_mul, Real.exp_neg, ← div_eq_inv_mul] at hh
    exact (div_le_iff₀ (Real.exp_pos _)).mp hh |>.trans_eq (mul_comm _ _)
  have he : Real.exp k ≤ 4 := by
    have hq : Real.exp (1 / 4) ≤ (4 / 3 : ℝ) := by
      simpa only [show (1 / (1 - 1 / 4 : ℝ)) = 4 / 3 by norm_num] using
        Real.exp_bound_div_one_sub_of_interval (x := 1 / 4) (by norm_num) (by norm_num)
    rw [show k = 1 + 1 / 4 by norm_num [k], Real.exp_add]
    calc
      Real.exp 1 * Real.exp (1 / 4) ≤ 3 * (4 / 3) :=
        mul_le_mul Real.exp_one_lt_three.le hq (Real.exp_pos _).le (by norm_num)
      _ = 4 := by norm_num
  exact hh'.trans (mul_le_mul_of_nonneg_right he h0)

section Geometry

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (Model n) ∞ M] [T2Space M]

private theorem metricNonneg (g : Metric n M) (x : M) (v : TangentSpace (Model n) x) :
    0 ≤ g.inner x v v := by
  by_cases h : v = 0
  · simp [h]
  · exact (g.pos x v h).le

private theorem metricCross (g : Metric n M) (x : M)
    (v w : TangentSpace (Model n) x) :
    2 * g.inner x v w ≤ g.inner x v v + g.inner x w w := by
  have h := metricNonneg g x (v - w)
  simp only [map_sub, ContinuousLinearMap.sub_apply, g.symm x w v] at h
  linarith

private theorem metricAlong (g : Metric n M) (cov : Connection n M) (hLC : IsLeviCivita g cov)
    (c : ℝ → M) (X : (s : ℝ) → TangentSpace (Model n) (c s))
    (hX : ContMDiff 𝓘(ℝ, ℝ) ((Model n).prod 𝓘(ℝ, Euc n)) ∞
      (fun s ↦ (⟨c s, X s⟩ : TangentBundle (Model n) M))) (s : ℝ) :
    HasDerivAt (fun v ↦ g.inner (c v) (X v) (X v))
      (2 * g.inner (c s) (X s) (derivativeAlong cov c X s)) s := by
  let T := trivializationAt (Euc n) (TangentSpace (Model n) : M → Type) (c s)
  let d := fun v ↦ T.continuousLinearMapAt ℝ (c v) (X v)
  let σ := FiberBundle.extend (Euc n) (X s)
  let b := T.symmL ℝ
  let G : M × Euc n → ℝ := fun p ↦ g.inner p.1 (b p.1 p.2) (b p.1 p.2)
  have hcT : c s ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have htarget : (c s, d s) ∈ T.target := T.mem_target.mpr hcT
  obtain ⟨hc, hd⟩ := contMDiffAt_totalSpace.mp (hX s)
  change ContMDiffAt 𝓘(ℝ, ℝ) (Model n) ∞ c s at hc
  have hmem : ∀ᶠ v in nhds s, c v ∈ T.baseSet :=
    hc.continuousAt.eventually_mem (T.open_baseSet.mem_nhds hcT)
  have hd' : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc n) ∞ d s := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with v hv
    exact T.continuousLinearMapAt_apply_of_mem ℝ hv (X v)
  have hQs : ContMDiffAt ((Model n).prod 𝓘(ℝ, Euc n)) ((Model n).prod 𝓘(ℝ, Euc n)) ∞
      (fun p : M × Euc n ↦ (⟨p.1, b p.1 p.2⟩ : TangentBundle (Model n) M)) (c s, d s) := by
    refine ((T.contMDiffOn_symm (IB := Model n) (n := ∞)).contMDiffAt
      (T.open_target.mem_nhds htarget)).congr_of_eventuallyEq ?_
    filter_upwards [T.open_target.mem_nhds htarget] with p hp
    rw [T.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) p.1 (T.mem_target.mp hp),
      show b p.1 p.2 = T.symm p.1 p.2 from T.symmL_apply (T.mem_target.mp hp) _]
    rfl
  have hG : MDifferentiableAt ((Model n).prod 𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) G (c s, d s) := by
    letI : RiemannianBundle (TangentSpace (Model n) : M → Type) := ⟨g.toRiemannianMetric⟩
    exact (hQs.inner_bundle hQs).mdifferentiableAt (by simp)
  have hb : b (c s) (d s) = X s := T.symmL_continuousLinearMapAt hcT _
  have hσ : σ (c s) = X s := FiberBundle.extend_apply_self (Euc n) _
  have hbaseEq : (fun y ↦ G (y, d s)) =ᶠ[nhds (c s)]
      (fun y ↦ g.inner y (σ y) (σ y)) := by
    filter_upwards [T.open_baseSet.mem_nhds hcT] with y hy
    change g.inner y (b y (d s)) (b y (d s)) = g.inner y (σ y) (σ y)
    have heq : b y (d s) = σ y := by
      rw [show b y (d s) = T.symm y (d s) from T.symmL_apply hy _,
        show d s = (T ⟨c s, X s⟩).2 from T.continuousLinearMapAt_apply_of_mem ℝ hcT _]
      rfl
    rw [heq]
  have hbaseD : mfderiv (Model n) 𝓘(ℝ, ℝ) (fun y ↦ G (y, d s)) (c s) (velocity c s) =
      2 * g.inner (c s) (X s) (cov σ (c s) (velocity c s)) := by
    rw [hbaseEq.mfderiv_eq]
    have hEq : (mfderiv (Model n) 𝓘(ℝ, ℝ) (fun y ↦ g.inner y (σ y) (σ y)) (c s) (velocity c s) : ℝ) =
        g.inner (c s) (cov σ (c s) (velocity c s)) (σ (c s)) +
        g.inner (c s) (σ (c s)) (cov σ (c s) (velocity c s)) := by
      letI : RiemannianBundle (TangentSpace (Model n) : M → Type) := ⟨g.toRiemannianMetric⟩
      have hMetric : cov.IsMetricCompatible := hLC.2.1
      have hσd : MDifferentiableAt (Model n) ((Model n).prod 𝓘(ℝ, Euc n))
          (fun x ↦ (⟨x, σ x⟩ : TangentBundle (Model n) M)) (c s) :=
        FiberBundle.mdifferentiableAt_extend (Model n) (Euc n) _
      have hh := hMetric.mvfderiv_inner_eq (FiberBundle.extend (Euc n) (velocity c s)) hσd hσd
      simp only [FiberBundle.extend_apply_self] at hh
      exact hh
    calc
      _ = _ := hEq
      _ = _ := by
        rw [hσ, g.symm (c s) (cov σ (c s) (velocity c s)) (X s)]
        exact (two_mul (g.inner (c s) (X s) (cov σ (c s) (velocity c s)))).symm
  have hfibD : mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, ℝ) (fun w ↦ G (c s, w)) (d s) (deriv d s) =
      2 * g.inner (c s) (X s) (b (c s) (deriv d s)) := by
    letI : RiemannianBundle (TangentSpace (Model n) : M → Type) := ⟨g.toRiemannianMetric⟩
    have hB : HasFDerivAt (b (c s)) (b (c s)) (d s) := (b (c s)).hasFDerivAt
    let B : Euc n →L[ℝ] (TangentSpace (Model n) (c s) →L[ℝ] ℝ) :=
      (g.inner (c s)).comp (b (c s))
    have hComp : HasFDerivAt B B (d s) := B.hasFDerivAt
    have hh := HasFDerivAt.clm_apply (𝕜 := ℝ) (E := Euc n)
      (G := TangentSpace (Model n) (c s)) (H := ℝ) hComp hB
    change HasFDerivAt (fun w ↦ G (c s, w)) _ _ at hh
    rw [mfderiv_eq_fderiv, hh.fderiv]
    change g.inner (c s) (b (c s) (d s)) (b (c s) (deriv d s)) +
      g.inner (c s) (b (c s) (deriv d s)) (b (c s) (d s)) = _
    rw [hb]
    rw [g.symm (c s) (b (c s) (deriv d s)) (X s)]
    exact (two_mul (g.inner (c s) (X s) (b (c s) (deriv d s)))).symm
  have hcd := hc.mdifferentiableAt (by simp)
  have hdd := hd'.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hprod := hcd.prodMk hdd
  have hp : mfderiv 𝓘(ℝ, ℝ) ((Model n).prod 𝓘(ℝ, Euc n))
      (fun v ↦ (c v, d v)) s (1 : ℝ) = (velocity c s, deriv d s) := by
    rw [mfderiv_prodMk hcd hdd]
    change (velocity c s, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc n) d s 1) = _
    rw [mfderiv_eq_fderiv]
    rfl
  have hHF : HasFDerivAt (fun v : ℝ ↦ G (c v, d v))
      ((mfderiv ((Model n).prod 𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) G (c s, d s)).comp
        (mfderiv 𝓘(ℝ, ℝ) ((Model n).prod 𝓘(ℝ, Euc n)) (fun v ↦ (c v, d v)) s)) s := by
    have hGM := hG.hasMFDerivAt
    have hM := hGM.comp s hprod.hasMFDerivAt
    exact hM.hasFDerivAt
  have htot : mfderiv ((Model n).prod 𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) G (c s, d s)
      (mfderiv 𝓘(ℝ, ℝ) ((Model n).prod 𝓘(ℝ, Euc n)) (fun v ↦ (c v, d v)) s 1) =
    2 * g.inner (c s) (X s) (cov σ (c s) (velocity c s)) +
      2 * g.inner (c s) (X s) (b (c s) (deriv d s)) := calc
    _ = mfderiv ((Model n).prod 𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) G (c s, d s) (velocity c s, deriv d s) :=
      congrArg _ hp
    _ = _ := (mfderiv_prod_eq_add_apply hG).trans (congrArg₂ (· + ·) hbaseD hfibD)
  have hH : HasDerivAt (fun v ↦ G (c v, d v))
      (2 * g.inner (c s) (X s) (cov σ (c s) (velocity c s)) +
        2 * g.inner (c s) (X s) (b (c s) (deriv d s))) s := by
    have hHD := HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := ℝ) hHF
    change HasDerivAt (fun v ↦ G (c v, d v))
      (mfderiv ((Model n).prod 𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) G (c s, d s)
        (mfderiv 𝓘(ℝ, ℝ) ((Model n).prod 𝓘(ℝ, Euc n)) (fun v ↦ (c v, d v)) s 1)) s at hHD
    exact htot ▸ hHD
  have heq : (fun v ↦ g.inner (c v) (X v) (X v)) =ᶠ[nhds s] (fun v ↦ G (c v, d v)) := by
    filter_upwards [hmem] with v hv
    change g.inner (c v) (X v) (X v) = g.inner (c v) (b (c v) (d v)) (b (c v) (d v))
    rw [show b (c v) (d v) = X v from T.symmL_continuousLinearMapAt hv _]
  have hH' := hH.congr_of_eventuallyEq heq
  unfold derivativeAlong
  change HasDerivAt _ (2 * g.inner (c s) (X s) (b (c s) (deriv d s) + cov σ (c s) (velocity c s))) s
  rw [map_add, mul_add, add_comm]
  exact hH' 

private theorem velocitySmooth (c : ℝ → M) (hc : ContMDiff 𝓘(ℝ, ℝ) (Model n) ∞ c) :
    ContMDiff 𝓘(ℝ, ℝ) ((Model n).prod 𝓘(ℝ, Euc n)) ∞
      (fun s ↦ (⟨c s, velocity c s⟩ : TangentBundle (Model n) M)) := by
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun s : ℝ ↦ (⟨s, 1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  exact (hc.contMDiff_tangentMap (m := ∞) (by simp)).comp hs

private theorem variationJacobiSmooth (F : ℝ × ℝ → M)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (Model n) ∞ F) (s : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) ((Model n).prod 𝓘(ℝ, Euc n)) ∞ (fun v ↦
      (⟨F (s, v), velocity (n := n) (fun w ↦ F (w, v)) s⟩ : TangentBundle (Model n) M)) := by
  have hq : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun v : ℝ ↦ (s, v)) :=
    contMDiff_const.prodMk_space contMDiff_id
  have hconst : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun p : ℝ × ℝ ↦ (⟨p, (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hlift := hconst.comp hq
  have hF' : ContMDiff 𝓘(ℝ, ℝ × ℝ) (Model n) ∞ F := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hF
  have h := (hF'.contMDiff_tangentMap (m := ∞) (by simp)).comp hlift
  refine h.congr ?_
  intro v
  have hInc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun w : ℝ ↦ (w, v)) s
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
    ((hasFDerivAt_id s).prodMk (hasFDerivAt_const v s)).hasMFDerivAt
  have hd := tangentMap_comp_at (⟨s, 1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)
    (hF'.mdifferentiableAt (by simp) (x := (s, v))) hInc.mdifferentiableAt
  have hLift : tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun w : ℝ ↦ (w, v)) ⟨s, 1⟩ =
      ⟨(s, v), (1, 0)⟩ := by
    simp only [tangentMap, hInc.mfderiv]
    rfl
  rw [hLift] at hd
  exact hd

private theorem bracketExtend (x : M) (v w : TangentSpace (Model n) x) :
    VectorField.mlieBracket (Model n) (FiberBundle.extend (Euc n) v)
      (FiberBundle.extend (Euc n) w) x = 0 := by
  let φ := extChartAt (Model n) x
  let T := trivializationAt (Euc n) (TangentSpace (Model n) : M → Type) x
  have htarget : φ.target ∈ nhds (φ x) := by
    simpa [φ] using extChartAt_target_mem_nhdsWithin (I := Model n) x
  have hpull (a : TangentSpace (Model n) x) :
      VectorField.mpullbackWithin 𝓘(ℝ, Euc n) (Model n) φ.symm (FiberBundle.extend (Euc n) a)
        (Set.range (Model n)) =ᶠ[nhds (φ x)] fun _ ↦ (T ⟨x, a⟩).2 := by
    filter_upwards [htarget] with y hy
    have hs : φ.symm y ∈ (chartAt (Euc n) x).source := by
      simpa [φ] using φ.map_target hy
    have hT : φ.symm y ∈ T.baseSet := hs
    have hinv := isInvertible_mfderivWithin_extChartAt_symm (I := Model n) (x := x) hy
    rw [VectorField.mpullbackWithin_apply]
    apply hinv.inverse_apply_eq.mpr
    change T.symm (φ.symm y) (T ⟨x, a⟩).2 = _
    rw [← T.symmL_apply (R := ℝ) hT, TangentBundle.symmL_trivializationAt (I := Model n) hs,
      φ.right_inv hy]
    rfl
  change VectorField.mlieBracketWithin (Model n) _ _ Set.univ x = _
  rw [VectorField.mlieBracketWithin_apply,
    (hpull v).lieBracketWithin_vectorField_eq_nhds (hpull w)]
  simp [VectorField.lieBracketWithin, VectorField.lieBracket]
  have hzero (A : Euc n →L[ℝ] TangentSpace (Model n) x) : A 0 = 0 := A.map_zero
  exact hzero _

private theorem torsionExtend (g : Metric n M) (cov : Connection n M) (hLC : IsLeviCivita g cov)
    (x : M) (v w : TangentSpace (Model n) x) :
    cov (FiberBundle.extend (Euc n) v) x w = cov (FiberBundle.extend (Euc n) w) x v := by
  have h := cov.torsion_apply_eq_extend v w
  rw [hLC.2.2 x, bracketExtend, sub_zero] at h
  simp only [ContinuousLinearMap.zero_apply, FiberBundle.extend_apply_self] at h
  exact sub_eq_zero.mp h.symm |>.symm

private theorem mixedPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (p : ℝ × ℝ)
    (hf : ContDiffAt ℝ ∞ f p) :
    deriv (fun v : ℝ ↦ fderiv ℝ f (p.1, v) (1, 0)) p.2 =
      deriv (fun s : ℝ ↦ fderiv ℝ f (s, p.2) (0, 1)) p.1 := by
  have h₂le : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hder := (hf.fderiv_right (m := 1) h₂le).differentiableAt one_ne_zero
  have hv : HasFDerivAt (fun v : ℝ ↦ (p.1, v))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hs : HasFDerivAt (fun s : ℝ ↦ (s, p.2))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have h₁ := ((hder.hasFDerivAt.comp p.2 hv).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) ((1, 0) : ℝ × ℝ) p.2)).hasDerivAt.deriv
  have h₂ := ((hder.hasFDerivAt.comp p.1 hs).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) ((0, 1) : ℝ × ℝ) p.1)).hasDerivAt.deriv
  simp only [Function.comp_apply] at h₁ h₂
  rw [h₁, h₂]
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.id_apply]
  exact (hf.isSymmSndFDerivAt (by simpa using h₂le)).eq (0, 1) (1, 0)

private theorem variationTorsion (g : Metric n M) (cov : Connection n M) (hLC : IsLeviCivita g cov)
    (F : ℝ × ℝ → M) (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (Model n) ∞ F)
    (s v : ℝ) :
    derivativeAlong cov (fun y ↦ F (s, y)) (fun y ↦ velocity (n := n) (fun w ↦ F (w, y)) s) v =
    derivativeAlong cov (fun w ↦ F (w, v)) (fun w ↦ velocity (n := n) (fun y ↦ F (w, y)) v) s := by
  let x := F (s, v)
  let T := trivializationAt (Euc n) (TangentSpace (Model n) : M → Type) x
  let φ := extChartAt (Model n) x
  let f : ℝ × ℝ → Euc n := φ ∘ F
  have hF' : ContMDiff 𝓘(ℝ, ℝ × ℝ) (Model n) ∞ F := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hF
  have hx : x ∈ (chartAt (Euc n) x).source := mem_chart_source _ _
  have hf : ContDiffAt ℝ ∞ f (s, v) :=
    ((contMDiffAt_extChartAt (I := Model n) (x := x)).comp (s, v) (hF' (s, v))).contDiffAt
  have hM (p : ℝ × ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (Model n) F p :=
    (hF' p).mdifferentiableAt (by simp)
  have hfd (p : ℝ × ℝ) (hp : F p ∈ (chartAt (Euc n) x).source) :
      fderiv ℝ f p = ((mfderiv (Model n) 𝓘(ℝ, Euc n) φ (F p)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (Model n) F p)) := by
    have hh : HasFDerivAt f _ p :=
      (((mdifferentiableAt_extChartAt (I := Model n) hp).hasMFDerivAt).comp p (hM p).hasMFDerivAt).hasFDerivAt
    exact HasFDerivAt.fderiv (E := ℝ × ℝ) (F := Euc n) hh
  have hleft : (fun y ↦ T.continuousLinearMapAt ℝ (F (s, y))
      (velocity (n := n) (fun w ↦ F (w, y)) s)) =ᶠ[nhds v]
      fun y ↦ fderiv ℝ f (s, y) (1, 0) := by
    have hc : Continuous (fun y : ℝ ↦ F (s, y)) := hF'.continuous.comp (continuous_const.prodMk continuous_id)
    filter_upwards [hc.continuousAt.eventually_mem ((chartAt (Euc n) x).open_source.mem_nhds hx)] with y hy
    have hInc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun w : ℝ ↦ (w, y)) s
        ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
      ((hasFDerivAt_id s).prodMk (hasFDerivAt_const y s)).hasMFDerivAt
    have hh := (hM (s, y)).hasMFDerivAt.comp s hInc
    change T.continuousLinearMapAt ℝ (F (s, y)) (velocity (n := n) (F ∘ fun w ↦ (w, y)) s) = _
    rw [show T.continuousLinearMapAt ℝ (F (s, y)) = mfderiv (Model n) 𝓘(ℝ, Euc n) φ (F (s, y)) from
      TangentBundle.continuousLinearMapAt_trivializationAt (I := Model n) hy,
      velocity, hh.mfderiv, hfd (s, y) hy]
    rfl
  have hright : (fun w ↦ T.continuousLinearMapAt ℝ (F (w, v))
      (velocity (n := n) (fun y ↦ F (w, y)) v)) =ᶠ[nhds s]
      fun w ↦ fderiv ℝ f (w, v) (0, 1) := by
    have hc : Continuous (fun w : ℝ ↦ F (w, v)) := hF'.continuous.comp (continuous_id.prodMk continuous_const)
    filter_upwards [hc.continuousAt.eventually_mem ((chartAt (Euc n) x).open_source.mem_nhds hx)] with w hw
    have hInc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y : ℝ ↦ (w, y)) v
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) :=
      ((hasFDerivAt_const w v).prodMk (hasFDerivAt_id v)).hasMFDerivAt
    have hh := (hM (w, v)).hasMFDerivAt.comp v hInc
    change T.continuousLinearMapAt ℝ (F (w, v)) (velocity (n := n) (F ∘ fun y ↦ (w, y)) v) = _
    rw [show T.continuousLinearMapAt ℝ (F (w, v)) = mfderiv (Model n) 𝓘(ℝ, Euc n) φ (F (w, v)) from
      TangentBundle.continuousLinearMapAt_trivializationAt (I := Model n) hw,
      velocity, hh.mfderiv, hfd (w, v) hw]
    rfl
  unfold derivativeAlong
  change T.symmL ℝ x (deriv _ v) + cov (FiberBundle.extend (Euc n)
      (velocity (fun w ↦ F (w, v)) s)) x (velocity (fun y ↦ F (s, y)) v) =
    T.symmL ℝ x (deriv _ s) + cov (FiberBundle.extend (Euc n)
      (velocity (fun y ↦ F (s, y)) v)) x (velocity (fun w ↦ F (w, v)) s)
  rw [hleft.deriv_eq, hright.deriv_eq, mixedPartial f (s, v) hf, torsionExtend g cov hLC]

private theorem covSmoothAt (g : Metric n M) (cov : Connection n M)
    (hLC : IsLeviCivita g cov) {S : Set M} (hS : IsOpen S) {x : M} (hx : x ∈ S)
    {σ : (y : M) → TangentSpace (Model n) y}
    (hσ : ContMDiffOn (Model n) ((Model n).prod 𝓘(ℝ, Euc n)) ∞
      (fun y ↦ (⟨y, σ y⟩ : TangentBundle (Model n) M)) S) :
    ContMDiffAt (Model n) ((Model n).prod 𝓘(ℝ, Euc n →L[ℝ] Euc n)) ∞
      (fun y ↦ (⟨y, cov σ y⟩ : TotalSpace (Euc n →L[ℝ] Euc n)
        (fun z : M ↦ TangentSpace (Model n) z →L[ℝ] TangentSpace (Model n) z))) x := by
  obtain ⟨b, _, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := Model n) x).mem_iff.mp
    (hS.mem_nhds hx)
  let τ : (y : M) → TangentSpace (Model n) y := (b : M → ℝ) • σ
  have hτ : ContMDiff (Model n) ((Model n).prod 𝓘(ℝ, Euc n)) ∞
      (fun y ↦ (⟨y, τ y⟩ : TangentBundle (Model n) M)) :=
    b.contMDiff.contMDiffOn.smul_section_of_tsupport hS hb hσ
  have hτ' : ContMDiffOn (Model n) ((Model n).prod 𝓘(ℝ, Euc n)) ((∞ : ℕ∞ω) + 1)
      (fun y ↦ (⟨y, τ y⟩ : TangentBundle (Model n) M)) Set.univ := by
    simpa using hτ.contMDiffOn (s := Set.univ)
  have hcov := (hLC.1.contMDiff.contMDiff hτ' x (Set.mem_univ x)).contMDiffAt (by simp)
  refine hcov.congr_of_eventuallyEq ?_
  have he : ∀ᶠ y in nhds x, σ y = τ y := b.eventuallyEq_one.mono fun y hy ↦ by
    change b y = 1 at hy
    change σ y = b y • σ y
    rw [hy, one_smul]
  filter_upwards [eventually_eventually_nhds.mpr he, hS.mem_nhds hx] with y hey hy
  have hσd := ((hσ y hy).contMDiffAt (hS.mem_nhds hy)).mdifferentiableAt (by simp)
  have hτd := (hτ y).mdifferentiableAt (by simp)
  exact congrArg (fun A ↦ (⟨y, A⟩ : TotalSpace (Euc n →L[ℝ] Euc n)
    (fun z : M ↦ TangentSpace (Model n) z →L[ℝ] TangentSpace (Model n) z)))
    (cov.isCovariantDerivativeOn.congr_of_eventuallyEq hσd hτd (by simp : Set.univ ∈ nhds y) hey)

private noncomputable abbrev tangentChart (x : M) :=
  trivializationAt (Euc n) (TangentSpace (Model n) : M → Type) x

private noncomputable abbrev tangentCoord (x y : M) :
    TangentSpace (Model n) y →L[ℝ] Euc n :=
  (tangentChart (n := n) x).continuousLinearMapAt ℝ y

private noncomputable abbrev tangentFrame (x : M) (a : Euc n) (y : M) :
    TangentSpace (Model n) y :=
  (tangentChart (n := n) x).symm y a

private theorem frameSmoothAt {x y : M} (hy : y ∈ (tangentChart (n := n) x).baseSet)
    (a : Euc n) :
    ContMDiffAt (Model n) ((Model n).prod 𝓘(ℝ, Euc n)) ∞
      (fun z ↦ (⟨z, tangentFrame x a z⟩ : TangentBundle (Model n) M)) y := by
  let T := tangentChart (n := n) x
  have h : (y, a) ∈ T.target := T.mem_target.mpr hy
  have hpair : ContMDiffAt (Model n) ((Model n).prod 𝓘(ℝ, Euc n)) ∞
      (fun z : M ↦ (z, a)) y := contMDiffAt_id.prodMk contMDiffAt_const
  refine (((T.contMDiffOn_symm (IB := Model n) (n := ∞)).contMDiffAt
    (T.open_target.mem_nhds h)).comp y hpair).congr_of_eventuallyEq ?_
  filter_upwards [T.open_baseSet.mem_nhds hy] with z hz
  change (⟨z, T.symm z a⟩ : TangentBundle (Model n) M) = T.toOpenPartialHomeomorph.symm (z, a)
  exact T.mk_symm hz a

private theorem coordSmoothAt
    {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N]
    {c : N → M} {X : (s : N) → TangentSpace (Model n) (c s)} {s : N} {x : M}
    (hx : c s ∈ (tangentChart (n := n) x).baseSet)
    (hX : ContMDiffAt I ((Model n).prod 𝓘(ℝ, Euc n)) ∞
      (fun t ↦ (⟨c t, X t⟩ : TangentBundle (Model n) M)) s) :
    ContMDiffAt I 𝓘(ℝ, Euc n) ∞ (fun t ↦ tangentCoord x (c t) (X t)) s := by
  let T := tangentChart (n := n) x
  obtain ⟨hc, hd⟩ := (T.contMDiffAt_iff (T.mem_source.mpr hx)).mp hX
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.eventually_mem (T.open_baseSet.mem_nhds hx)] with t ht
  exact T.continuousLinearMapAt_apply_of_mem ℝ ht (X t)

private theorem coordDifferentiableAt {x y : M}
    {σ : (z : M) → TangentSpace (Model n) z}
    (hy : y ∈ (tangentChart (n := n) x).baseSet)
    (hσ : MDifferentiableAt (Model n) ((Model n).prod 𝓘(ℝ, Euc n))
      (fun z ↦ (⟨z, σ z⟩ : TangentBundle (Model n) M)) y) :
    MDifferentiableAt (Model n) 𝓘(ℝ, Euc n) (fun z ↦ tangentCoord x z (σ z)) y := by
  let T := tangentChart (n := n) x
  have h := (T.mdifferentiableAt_section_iff (Model n) σ hy).mp hσ
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [T.open_baseSet.mem_nhds hy] with z hz
  exact T.continuousLinearMapAt_apply_of_mem ℝ hz (σ z)

private noncomputable def covDefect (cov : Connection n M) (x y : M)
    (σ : (z : M) → TangentSpace (Model n) z) :
    TangentSpace (Model n) y →L[ℝ] TangentSpace (Model n) y :=
  cov σ y - ((tangentChart (n := n) x).symmL ℝ y).comp
    (mvfderiv (Model n) (fun z ↦ tangentCoord x z (σ z)) y)

private theorem covDefectTensorial (cov : Connection n M) (x y : M)
    (hy : y ∈ (tangentChart (n := n) x).baseSet) :
    TensorialAt (Model n) (Euc n) (covDefect cov x y) y := by
  constructor
  · intro f σ hf hσ
    have hd := coordDifferentiableAt hy hσ
    have heq : (fun z ↦ tangentCoord x z ((f • σ) z)) =
        f • (fun z ↦ tangentCoord x z (σ z)) := by
      funext z
      exact map_smul (tangentCoord x z) (f z) (σ z)
    unfold covDefect
    rw [cov.isCovariantDerivativeOn.leibniz hσ hf, heq, mvfderiv_smul hf hd]
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, Pi.smul_apply', map_add, map_smul,
      Bundle.Trivialization.symmL_continuousLinearMapAt _ hy]
    rw [smul_sub]
    abel
  · intro σ τ hσ hτ
    have heq : (fun z ↦ tangentCoord x z ((σ + τ) z)) =
        (fun z ↦ tangentCoord x z (σ z)) + (fun z ↦ tangentCoord x z (τ z)) := by
      funext z
      exact map_add (tangentCoord x z) (σ z) (τ z)
    unfold covDefect
    rw [cov.isCovariantDerivativeOn.add hσ hτ, heq,
      mvfderiv_add (coordDifferentiableAt hy hσ) (coordDifferentiableAt hy hτ)]
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, map_add]
    abel

private theorem covFrameFormula (cov : Connection n M) {x y : M}
    (hy : y ∈ (tangentChart (n := n) x).baseSet)
    {σ : (z : M) → TangentSpace (Model n) z}
    (hσ : MDifferentiableAt (Model n) ((Model n).prod 𝓘(ℝ, Euc n))
      (fun z ↦ (⟨z, σ z⟩ : TangentBundle (Model n) M)) y)
    (v : TangentSpace (Model n) y) :
    tangentCoord x y (cov σ y v) =
      mvfderiv (Model n) (fun z ↦ tangentCoord x z (σ z)) y v +
        tangentCoord x y (cov (tangentFrame x (tangentCoord x y (σ y))) y v) := by
  let T := tangentChart (n := n) x
  let a := tangentCoord x y (σ y)
  have ha : (fun z ↦ tangentCoord x z (tangentFrame x a z)) =ᶠ[nhds y] fun _ ↦ a := by
    filter_upwards [T.open_baseSet.mem_nhds hy] with z hz
    exact (congrArg (tangentCoord x z) (T.symmL_apply hz a).symm).trans
      (T.continuousLinearMapAt_symmL hz a)
  have hd := (covDefectTensorial cov x y hy).pointwise hσ
    ((frameSmoothAt hy a).mdifferentiableAt (by simp)) (by
      change σ y = T.symm y a
      exact (T.symmL_continuousLinearMapAt hy _).symm.trans (T.symmL_apply hy a))
  unfold covDefect at hd
  have hzero : mvfderiv (Model n) (fun z ↦ tangentCoord x z (tangentFrame x a z)) y = 0 := by
    unfold mvfderiv
    rw [ha.mfderiv_eq, mfderiv_const]
    apply ContinuousLinearMap.ext
    intro v
    change (NormedSpace.fromTangentSpace (tangentCoord x y (tangentFrame x a y)))
      (0 : TangentSpace 𝓘(ℝ, Euc n) (tangentCoord x y (tangentFrame x a y))) = 0
    exact map_zero _
  change cov σ y - (T.symmL ℝ y).comp (mvfderiv (Model n) (fun z ↦ tangentCoord x z (σ z)) y) =
    cov (tangentFrame x a) y - (T.symmL ℝ y).comp _ at hd
  rw [hzero] at hd
  have hh := congrArg (fun L : TangentSpace (Model n) y →L[ℝ] TangentSpace (Model n) y ↦
    tangentCoord x y (L v)) hd
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply, map_zero, sub_zero, map_sub,
    T.continuousLinearMapAt_symmL hy] at hh
  change T.continuousLinearMapAt ℝ y (cov σ y v) -
    T.continuousLinearMapAt ℝ y (T.symmL ℝ y (mvfderiv (Model n) (fun z ↦ tangentCoord x z (σ z)) y v)) =
    T.continuousLinearMapAt ℝ y (cov (tangentFrame x a) y v) at hh
  rw [T.continuousLinearMapAt_symmL hy] at hh
  exact sub_eq_iff_eq_add'.mp hh

private theorem extendFrame (x : M) (a : TangentSpace (Model n) x) :
    FiberBundle.extend (Euc n) a = tangentFrame x (tangentCoord x x a) := by
  let T := tangentChart (n := n) x
  have hx : x ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  funext y
  change T.symm y (T ⟨x, a⟩).2 = T.symm y (T.continuousLinearMapAt ℝ x a)
  rw [T.continuousLinearMapAt_apply_of_mem ℝ hx]

private theorem coordChangeApply {x x' y : M}
    (hy : y ∈ (tangentChart (n := n) x).baseSet)
    (hy' : y ∈ (tangentChart (n := n) x').baseSet)
    (v : TangentSpace (Model n) y) :
    (tangentChart (n := n) x).coordChangeL ℝ (tangentChart (n := n) x') y
      (tangentCoord x y v) = tangentCoord x' y v := by
  let T := tangentChart (n := n) x
  let U := tangentChart (n := n) x'
  change T.coordChangeL ℝ U y (T.continuousLinearMapAt ℝ y v) = U.continuousLinearMapAt ℝ y v
  rw [T.coordChangeL_apply U ⟨hy, hy'⟩, ← T.symmL_apply (R := ℝ) hy,
    T.symmL_continuousLinearMapAt hy, U.continuousLinearMapAt_apply_of_mem ℝ hy']

private theorem derivAlongFrame (cov : Connection n M) (c : ℝ → M)
    (X : (t : ℝ) → TangentSpace (Model n) (c t)) (t : ℝ) {x : M}
    (hx : c t ∈ (tangentChart (n := n) x).baseSet)
    (hX : ContMDiffAt 𝓘(ℝ, ℝ) ((Model n).prod 𝓘(ℝ, Euc n)) ∞
      (fun s ↦ (⟨c s, X s⟩ : TangentBundle (Model n) M)) t) :
    tangentCoord x (c t) (derivativeAlong cov c X t) =
      deriv (fun s ↦ tangentCoord x (c s) (X s)) t +
      tangentCoord x (c t) (cov (tangentFrame x (tangentCoord x (c t) (X t))) (c t) (velocity c t)) := by
  let y := c t
  let T := tangentChart (n := n) x
  let U := tangentChart (n := n) y
  have hy : y ∈ U.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let σ := tangentFrame x (tangentCoord x y (X t))
  have hσ : σ y = X t := (T.symmL_apply hx _).symm.trans (T.symmL_continuousLinearMapAt hx _)
  have hσS := frameSmoothAt hx (tangentCoord x y (X t))
  have hσD := hσS.mdifferentiableAt (by simp)
  let f := fun s ↦ tangentCoord y (c s) (X s)
  let fσ := fun s ↦ tangentCoord y (c s) (σ (c s))
  let d := fun s ↦ tangentCoord x (c s) (X s)
  let B : ℝ → Euc n →L[ℝ] Euc n := fun s ↦ U.coordChangeL ℝ T (c s)
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) (Model n) ∞ c t := (contMDiffAt_totalSpace.mp hX).1
  have hh := (contMDiffAt_coordChangeL (IB := Model n) (n := ∞) (e := U) (e' := T) hy hx).comp t hc
  have hB : DifferentiableAt ℝ B t := hh.contDiffAt.differentiableAt (by simp)
  have hf : DifferentiableAt ℝ f t :=
    (coordSmoothAt hy hX).contDiffAt.differentiableAt (by simp)
  have hfσ : DifferentiableAt ℝ fσ t :=
    (coordSmoothAt hy (hσS.comp t hc)).contDiffAt.differentiableAt (by simp)
  have hG := (hB.hasFDerivAt.clm_apply (hf.sub hfσ).hasFDerivAt).hasDerivAt
  have hG' : HasDerivAt (fun s ↦ B s (f s - fσ s) + d t)
      (B t (deriv f t - deriv fσ t)) t := by
    have hz : f t - fσ t = 0 := by
      change tangentCoord y y (X t) - tangentCoord y y (σ y) = 0
      rw [hσ, sub_self]
    have haux := hG.add_const (d t)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, Pi.sub_apply, hz, map_zero, add_zero] at haux
    rw [fderiv_sub hf hfσ] at haux
    exact haux
  have hEq : d =ᶠ[nhds t] fun s ↦ B s (f s - fσ s) + d t := by
    filter_upwards [hc.continuousAt.eventually_mem (T.open_baseSet.mem_nhds hx),
      hc.continuousAt.eventually_mem (U.open_baseSet.mem_nhds hy)] with s hs hs'
    change d s = U.coordChangeL ℝ T (c s) (f s - fσ s) + d t
    rw [map_sub, show U.coordChangeL ℝ T (c s) (f s) = d s from coordChangeApply hs' hs _,
      show U.coordChangeL ℝ T (c s) (fσ s) = d t from
        (coordChangeApply hs' hs _).trans (by
          change T.continuousLinearMapAt ℝ (c s) (T.symm (c s) (d t)) = d t
          rw [← T.symmL_apply (R := ℝ) hs, T.continuousLinearMapAt_symmL hs]), sub_add_cancel]
  have hD := (hG'.congr_of_eventuallyEq hEq).deriv
  have hσcomp := (coordDifferentiableAt hy hσD).hasMFDerivAt.comp t
    (hc.mdifferentiableAt (by simp)).hasMFDerivAt
  have hσderiv : deriv fσ t =
      mvfderiv (Model n) (fun z ↦ tangentCoord y z (σ z)) y (velocity c t) := by
    have he : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc n) fσ t = fderiv ℝ fσ t :=
      mfderiv_eq_fderiv
    have hh : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc n) fσ t 1 =
        mvfderiv (Model n) (fun z ↦ tangentCoord y z (σ z)) y (velocity c t) :=
      congrArg (fun L : ℝ →L[ℝ] Euc n ↦ L 1) hσcomp.mfderiv
    exact Eq.trans (congrArg (fun L : ℝ →L[ℝ] Euc n ↦ L 1) he).symm hh
  have hU := covFrameFormula cov hy hσD (velocity c t)
  have hconst : cov (tangentFrame y (tangentCoord y y (σ y))) y (velocity c t) =
      cov (FiberBundle.extend (Euc n) (X t)) y (velocity c t) := by
    rw [hσ, ← extendFrame]
  rw [← hσderiv, hconst] at hU
  have hDU : tangentCoord y y (derivativeAlong cov c X t) =
      deriv f t + tangentCoord y y (cov (FiberBundle.extend (Euc n) (X t)) y (velocity c t)) := by
    change tangentCoord y y (U.symmL ℝ y (deriv f t) + _) = _
    change U.continuousLinearMapAt ℝ y (_ + _) = _
    rw [(U.continuousLinearMapAt ℝ y).map_add, U.continuousLinearMapAt_symmL hy]
  change tangentCoord x y (derivativeAlong cov c X t) = deriv d t + tangentCoord x y (cov σ y (velocity c t))
  rw [hD, ← coordChangeApply hy hx (derivativeAlong cov c X t), hDU,
    ← coordChangeApply hy hx (cov σ y (velocity c t)), hU]
  change B t (_ + _) = B t (_ - _) + B t (_ + _)
  rw [map_add, map_sub, map_add]
  abel

private noncomputable def connectionCoeff (cov : Connection n M) (x : M)
    (a : Euc n) (y : M) : Euc n →L[ℝ] Euc n :=
  (tangentCoord x y).comp ((cov (tangentFrame x a) y).comp ((tangentChart (n := n) x).symmL ℝ y))

private noncomputable def chartConnection (cov : Connection n M) (x y : M) :
    Euc n →L[ℝ] Euc n →L[ℝ] Euc n :=
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  ∑ i : Fin n, ContinuousLinearMap.smulRightL ℝ (Euc n) (Euc n →L[ℝ] Euc n)
    ((b.coord i).toContinuousLinearMap) (connectionCoeff cov x (b i) y)

private theorem connectionCoeffSmooth (g : Metric n M) (cov : Connection n M)
    (hLC : IsLeviCivita g cov) {x y : M} (hy : y ∈ (tangentChart (n := n) x).baseSet)
    (a : Euc n) :
    ContMDiffAt (Model n) 𝓘(ℝ, Euc n →L[ℝ] Euc n) ∞ (connectionCoeff cov x a) y := by
  let T := tangentChart (n := n) x
  let U := trivializationAt (Euc n →L[ℝ] Euc n)
    (fun y : M ↦ TangentSpace (Model n) y →L[ℝ] TangentSpace (Model n) y) x
  have h := covSmoothAt g cov hLC T.open_baseSet hy
    (fun _ hz ↦ (frameSmoothAt hz a).contMDiffWithinAt)
  have hy' : y ∈ U.baseSet := by exact ⟨hy, hy⟩
  have h' := (U.contMDiffAt_iff (U.mem_source.mpr hy')).mp h
  exact h'.2

set_option synthInstance.maxHeartbeats 100000 in
private theorem chartConnectionSmooth (g : Metric n M) (cov : Connection n M)
    (hLC : IsLeviCivita g cov) {x y : M} (hy : y ∈ (tangentChart (n := n) x).baseSet) :
    ContMDiffAt (Model n) 𝓘(ℝ, Euc n →L[ℝ] Euc n →L[ℝ] Euc n) ∞
      (chartConnection cov x) y := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  unfold chartConnection
  apply ContMDiffAt.sum
  intro i _
  let L : (Euc n →L[ℝ] Euc n) →L[ℝ] (Euc n →L[ℝ] Euc n →L[ℝ] Euc n) :=
    ContinuousLinearMap.smulRightL ℝ (Euc n) (Euc n →L[ℝ] Euc n) ((b.coord i).toContinuousLinearMap)
  have hL : ContMDiff 𝓘(ℝ, Euc n →L[ℝ] Euc n)
      𝓘(ℝ, Euc n →L[ℝ] Euc n →L[ℝ] Euc n) ∞ L := by
    have hL' : ContDiff ℝ ∞ (fun z : Euc n →L[ℝ] Euc n ↦ L z) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Euc n →L[ℝ] Euc n)
        (F := Euc n →L[ℝ] Euc n →L[ℝ] Euc n) (n := ∞) L
    exact hL'.contMDiff
  exact (hL (connectionCoeff cov x (b i) y) |>.comp y (connectionCoeffSmooth g cov hLC hy (b i)))

private theorem chartConnectionApply (cov : Connection n M) {x y : M}
    (hy : y ∈ (tangentChart (n := n) x).baseSet) (a b : Euc n) :
    chartConnection cov x y a b = connectionCoeff cov x a y b := by
  let T := tangentChart (n := n) x
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let h := covDefectTensorial cov x y hy
  let D := TensorialAt.mkHom (covDefect cov x y) y h
  let L := D.comp (T.symmL ℝ y)
  have heq (w : Euc n) : tangentCoord x y ((L w) (T.symmL ℝ y b)) = connectionCoeff cov x w y b := by
    have hw : (fun z ↦ tangentCoord x z (tangentFrame x w z)) =ᶠ[nhds y] fun _ ↦ w := by
      filter_upwards [T.open_baseSet.mem_nhds hy] with z hz
      change T.continuousLinearMapAt ℝ z (T.symm z w) = w
      rw [← T.symmL_apply (R := ℝ) hz, T.continuousLinearMapAt_symmL hz]
    have hf : mvfderiv (Model n) (fun z ↦ tangentCoord x z (tangentFrame x w z)) y = 0 := by
      unfold mvfderiv
      rw [hw.mfderiv_eq, mfderiv_const]
      apply ContinuousLinearMap.ext
      intro v
      change (NormedSpace.fromTangentSpace (tangentCoord x y (tangentFrame x w y)))
        (0 : TangentSpace 𝓘(ℝ, Euc n) (tangentCoord x y (tangentFrame x w y))) = 0
      exact map_zero _
    have hl : L w = cov (tangentFrame x w) y := by
      change D (T.symmL ℝ y w) = _
      rw [T.symmL_apply hy, show T.symm y w = tangentFrame x w y from rfl]
      change TensorialAt.mkHom _ _ h (tangentFrame x w y) = _
      rw [TensorialAt.mkHom_apply h ((frameSmoothAt hy w).mdifferentiableAt (by simp))]
      unfold covDefect
      rw [hf, ContinuousLinearMap.comp_zero, sub_zero]
    rw [hl]
    rfl
  have hsum : tangentCoord x y ((L a) (T.symmL ℝ y b)) =
      ∑ i : Fin n, (e.repr a i) • tangentCoord x y ((L (e i)) (T.symmL ℝ y b)) := by
    conv_lhs => rw [← e.sum_repr a]
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  rw [← heq a, hsum]
  simp only [chartConnection, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_apply, ContinuousLinearMap.smul_apply, heq]
  rfl

private theorem derivAlongChart (cov : Connection n M) (c : ℝ → M)
    (X : (t : ℝ) → TangentSpace (Model n) (c t)) (t : ℝ) {x : M}
    (hx : c t ∈ (tangentChart (n := n) x).baseSet)
    (hX : ContMDiffAt 𝓘(ℝ, ℝ) ((Model n).prod 𝓘(ℝ, Euc n)) ∞
      (fun s ↦ (⟨c s, X s⟩ : TangentBundle (Model n) M)) t) :
    tangentCoord x (c t) (derivativeAlong cov c X t) =
      deriv (fun s ↦ tangentCoord x (c s) (X s)) t +
      chartConnection cov x (c t) (tangentCoord x (c t) (X t))
        (tangentCoord x (c t) (velocity c t)) := by
  rw [derivAlongFrame cov c X t hx hX, chartConnectionApply cov hx]
  unfold connectionCoeff
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    (tangentChart (n := n) x).symmL_continuousLinearMapAt hx]

private theorem coordSmoothSection {x y : M} {σ : (z : M) → TangentSpace (Model n) z}
    (hy : y ∈ (tangentChart (n := n) x).baseSet)
    (h : ContMDiffAt (Model n) 𝓘(ℝ, Euc n) ∞ (fun z ↦ tangentCoord x z (σ z)) y) :
    ContMDiffAt (Model n) ((Model n).prod 𝓘(ℝ, Euc n)) ∞
      (fun z ↦ (⟨z, σ z⟩ : TangentBundle (Model n) M)) y := by
  let T := tangentChart (n := n) x
  refine (T.contMDiffAt_iff (T.mem_source.mpr hy)).mpr ⟨contMDiffAt_id, ?_⟩
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [T.open_baseSet.mem_nhds hy] with z hz
  exact (T.continuousLinearMapAt_apply_of_mem ℝ hz (σ z)).symm

private theorem mfderiv_eval_const {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : M → E →L[ℝ] F} {x : M}
    (hG : MDifferentiableAt (Model n) 𝓘(ℝ, E →L[ℝ] F) G x)
    (a : E) (v : TangentSpace (Model n) x) :
    mvfderiv (Model n) (fun y ↦ G y a) x v = (mvfderiv (Model n) G x v) a := by
  let L : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F a
  have hL : HasMFDerivAt 𝓘(ℝ, E →L[ℝ] F) 𝓘(ℝ, F) L (G x) L :=
    L.hasFDerivAt.hasMFDerivAt
  have h := (hL.comp x hG.hasMFDerivAt).mfderiv
  have h' := congrArg (fun A : TangentSpace (Model n) x →L[ℝ]
    TangentSpace 𝓘(ℝ, F) (L (G x)) ↦ A v) h
  exact h'

private noncomputable def chartCurvature (cov : Connection n M) (x : M)
    (a b c : TangentSpace (Model n) x) : Euc n :=
  let K := chartConnection cov x
  let A := tangentCoord x x a
  let B := tangentCoord x x b
  let C := tangentCoord x x c
  mvfderiv (Model n) K x a C B - mvfderiv (Model n) K x b C A +
    (K x (K x C B) A - K x (K x C A) B)

private theorem curvatureInChart (g : Metric n M) (cov : Connection n M)
    (hLC : IsLeviCivita g cov) (x : M) (a b c : TangentSpace (Model n) x) :
    tangentCoord x x (curvature cov a b c) = chartCurvature cov x a b c := by
  let T := tangentChart (n := n) x
  have hx : x ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let K := chartConnection cov x
  have hK := chartConnectionSmooth g cov hLC hx
  let C := tangentCoord x x c
  have hterm (v w : TangentSpace (Model n) x) :
      tangentCoord x x (cov (fun y ↦ cov (FiberBundle.extend (Euc n) c) y
        (FiberBundle.extend (Euc n) w y)) x v) =
      mvfderiv (Model n) K x v C (tangentCoord x x w) +
        K x (K x C (tangentCoord x x w)) (tangentCoord x x v) := by
    let W := tangentCoord x x w
    let σ := fun y ↦ cov (FiberBundle.extend (Euc n) c) y (FiberBundle.extend (Euc n) w y)
    have heq : (fun y ↦ tangentCoord x y (σ y)) =ᶠ[nhds x] (fun y ↦ K y C W) := by
      filter_upwards [T.open_baseSet.mem_nhds hx] with y hy
      change tangentCoord x y (cov (FiberBundle.extend (Euc n) c) y (FiberBundle.extend (Euc n) w y)) =
        chartConnection cov x y C W
      rw [extendFrame x c, extendFrame x w, chartConnectionApply cov hy]
      change tangentCoord x y (cov (tangentFrame x C) y (T.symm y W)) =
        tangentCoord x y (cov (tangentFrame x C) y (T.symmL ℝ y W))
      rw [T.symmL_apply hy]
    have hh := (hK.clm_apply (contMDiffAt_const (c := C))).clm_apply
      (contMDiffAt_const (c := W))
    have hσ := (coordSmoothSection hx (hh.congr_of_eventuallyEq heq)).mdifferentiableAt (by simp)
    have hp := covFrameFormula cov hx hσ v
    have hm : mvfderiv (Model n) (fun y ↦ tangentCoord x y (σ y)) x v =
        mvfderiv (Model n) (fun y ↦ K y C W) x v := by
      unfold mvfderiv
      rw [heq.mfderiv_eq]
      rfl
    have heq0 : tangentCoord x x (σ x) = K x C W := heq.self_of_nhds
    rw [hm, heq0] at hp
    have hd := mfderiv_eval_const ((hK.clm_apply (contMDiffAt_const (c := C))).mdifferentiableAt (by simp)) W v
    rw [hd, mfderiv_eval_const (hK.mdifferentiableAt (by simp)) C v] at hp
    have hlast : K x (K x C W) (tangentCoord x x v) =
        tangentCoord x x (cov (tangentFrame x (K x C W)) x v) := by
      change chartConnection cov x x (K x C W) (tangentCoord x x v) = _
      rw [chartConnectionApply cov hx]
      unfold connectionCoeff
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        T.symmL_continuousLinearMapAt hx]
    rw [hlast]
    exact hp
  unfold curvature chartCurvature
  dsimp only
  rw [bracketExtend, map_zero, sub_zero, map_sub, hterm a b, hterm b a]
  abel

private theorem curvatureLinear (g : Metric n M) (cov : Connection n M)
    (hLC : IsLeviCivita g cov) (x : M) :
    (∀ b c : TangentSpace (Model n) x, IsLinearMap ℝ (fun a ↦ curvature cov a b c)) ∧
    (∀ a c : TangentSpace (Model n) x, IsLinearMap ℝ (fun b ↦ curvature cov a b c)) ∧
    (∀ a b : TangentSpace (Model n) x, IsLinearMap ℝ (fun c ↦ curvature cov a b c)) := by
  let T := tangentChart (n := n) x
  let P := tangentCoord (n := n) x x
  let K := chartConnection cov x x
  let D := mvfderiv (Model n) (chartConnection cov x) x
  have hx : x ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hinj : Function.Injective P := Function.LeftInverse.injective (T.symmL_continuousLinearMapAt hx)
  have lift (f : TangentSpace (Model n) x → TangentSpace (Model n) x)
      (L : TangentSpace (Model n) x →L[ℝ] Euc n) (hf : ∀ v, P (f v) = L v) : IsLinearMap ℝ f := by
    refine ⟨fun a b ↦ hinj ?_, fun a b ↦ hinj ?_⟩
    · rw [P.map_add, hf, hf, hf, L.map_add]
    · rw [P.map_smul, hf, hf, L.map_smul]
  refine ⟨?_, ?_, ?_⟩
  · intro b c
    let B := P b
    let C := P c
    let L := (ContinuousLinearMap.apply ℝ (Euc n) B).comp
      ((ContinuousLinearMap.apply ℝ (Euc n →L[ℝ] Euc n) C).comp D) - (D b C).comp P +
      ((K (K C B)).comp P - (K.flip B).comp ((K C).comp P))
    refine lift _ L (fun a ↦ ?_)
    exact curvatureInChart g cov hLC x a b c
  · intro a c
    let A := P a
    let C := P c
    let L := (D a C).comp P - (ContinuousLinearMap.apply ℝ (Euc n) A).comp
      ((ContinuousLinearMap.apply ℝ (Euc n →L[ℝ] Euc n) C).comp D) +
      ((K.flip A).comp ((K C).comp P) - (K (K C A)).comp P)
    refine lift _ L (fun b ↦ ?_)
    exact curvatureInChart g cov hLC x a b c
  · intro a b
    let A := P a
    let B := P b
    let L := (D a).flip B |>.comp P
    let L' := L - ((D b).flip A).comp P +
      ((K.flip A).comp ((K.flip B).comp P) - (K.flip B).comp ((K.flip A).comp P))
    refine lift _ L' (fun c ↦ ?_)
    exact curvatureInChart g cov hLC x a b c

private noncomputable def partialS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  fderiv ℝ f p (1, 0)

private noncomputable def partialT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  fderiv ℝ f p (0, 1)

private theorem sliceHasDerivS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun s ↦ f (s, p.2)) (partialS f p) p.1 := by
  have hi : HasFDerivAt (fun s : ℝ ↦ (s, p.2))
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have h := hf.hasFDerivAt.comp p.1 hi
  exact h.hasDerivAt

private theorem sliceHasDerivT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t ↦ f (p.1, t)) (partialT f p) p.2 := by
  have hi : HasFDerivAt (fun t : ℝ ↦ (p.1, t))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have h := hf.hasFDerivAt.comp p.2 hi
  exact h.hasDerivAt

private theorem sliceDerivS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    deriv (fun s ↦ f (s, p.2)) p.1 = partialS f p :=
  (sliceHasDerivS hf).deriv

private theorem sliceDerivT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    deriv (fun t ↦ f (p.1, t)) p.2 = partialT f p :=
  (sliceHasDerivT hf).deriv

private theorem partialSSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (partialS f) p :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private theorem partialTSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (partialT f) p :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem chartJacobiCalculation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (K : ℝ × ℝ → E →L[ℝ] E →L[ℝ] E)
    (p : ℝ × ℝ) (hf : ContDiffAt ℝ ∞ f p) (hK : ContDiffAt ℝ ∞ K p) :
    let A := partialS f
    let B := partialT f
    let Q := fun q ↦ partialS B q + K q (B q) (A q)
    let H := fun q ↦ partialT B q + K q (B q) (B q)
    partialT Q p + K p (Q p) (B p) - (partialS H p + K p (H p) (A p)) =
      partialT K p (B p) (A p) - partialS K p (B p) (B p) +
        (K p (K p (B p) (A p)) (B p) - K p (K p (B p) (B p)) (A p)) := by
  intro A B Q H
  have hA := partialSSmooth hf
  have hB := partialTSmooth hf
  have hsB := partialSSmooth hB
  have htB := partialTSmooth hB
  have hMixF : partialT A p = partialS B p := by
    exact (sliceDerivT (p := p) (hA.differentiableAt (by simp))).symm.trans
      ((mixedPartial f p hf).trans (sliceDerivS (p := p) (hB.differentiableAt (by simp))))
  have hMixB : partialT (partialS B) p = partialS (partialT B) p := by
    exact (sliceDerivT (p := p) (hsB.differentiableAt (by simp))).symm.trans
      ((mixedPartial B p hB).trans (sliceDerivS (p := p) (htB.differentiableAt (by simp))))
  have hKt := sliceHasDerivT (f := K) (p := p) (hK.differentiableAt (by simp))
  have hKs := sliceHasDerivS (f := K) (p := p) (hK.differentiableAt (by simp))
  have hAt := sliceHasDerivT (f := A) (p := p) (hA.differentiableAt (by simp))
  have hBt := sliceHasDerivT (f := B) (p := p) (hB.differentiableAt (by simp))
  have hBs := sliceHasDerivS (f := B) (p := p) (hB.differentiableAt (by simp))
  have hsBt := sliceHasDerivT (f := partialS B) (p := p) (hsB.differentiableAt (by simp))
  have htBs := sliceHasDerivS (f := partialT B) (p := p) (htB.differentiableAt (by simp))
  have hKtB := hKt.clm_apply hBt
  have hKsB := hKs.clm_apply hBs
  have hKtBA := hKtB.clm_apply hAt
  have hKsBB := hKsB.clm_apply hBs
  have hq := hsBt.add hKtBA
  have hh := htBs.add hKsBB
  have hq' : partialT Q p = partialT (partialS B) p +
      ((partialT K p (B p) + K p (partialT B p)) (A p) + K p (B p) (partialT A p)) := by
    have hQd : ContDiffAt ℝ ∞ Q p := hsB.add ((hK.clm_apply hB).clm_apply hA)
    exact (sliceDerivT (p := p) (hQd.differentiableAt (by simp))).symm.trans hq.deriv
  have hh' : partialS H p = partialS (partialT B) p +
      ((partialS K p (B p) + K p (partialS B p)) (B p) + K p (B p) (partialS B p)) := by
    have hHd : ContDiffAt ℝ ∞ H p := htB.add ((hK.clm_apply hB).clm_apply hB)
    exact (sliceDerivS (p := p) (hHd.differentiableAt (by simp))).symm.trans hh.deriv
  rw [hq', hh', hMixB, hMixF]
  dsimp only [Q, H]
  simp only [add_apply, map_add]
  abel

private theorem deriv_comp_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : M → E} {c : ℝ → M} {t : ℝ}
    (hG : MDifferentiableAt (Model n) 𝓘(ℝ, E) G (c t))
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (Model n) c t) :
    deriv (G ∘ c) t = mvfderiv (Model n) G (c t) (velocity c t) := by
  have h := hG.hasMFDerivAt.comp t hc.hasMFDerivAt
  have he : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (G ∘ c) t = fderiv ℝ (G ∘ c) t :=
    mfderiv_eq_fderiv
  have hh : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (G ∘ c) t 1 =
      mvfderiv (Model n) G (c t) (velocity c t) :=
    congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) h.mfderiv
  exact Eq.trans (congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) he).symm hh

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem jacobiVariation (g : Metric n M) (cov : Connection n M)
    (hLC : IsLeviCivita g cov) (F : ℝ × ℝ → M)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (Model n) ∞ F)
    (hFG : ∀ s, IsGeodesic cov (fun v ↦ F (s, v))) :
    let c := fun v ↦ F (0, v)
    let J := fun v ↦ velocity (n := n) (fun s ↦ F (s, v)) 0
    let P := derivativeAlong cov c J
    ContMDiff 𝓘(ℝ, ℝ) ((Model n).prod 𝓘(ℝ, Euc n)) ∞
      (fun v ↦ (⟨c v, J v⟩ : TangentBundle (Model n) M)) ∧
    ContMDiff 𝓘(ℝ, ℝ) ((Model n).prod 𝓘(ℝ, Euc n)) ∞
      (fun v ↦ (⟨c v, P v⟩ : TangentBundle (Model n) M)) ∧
    ∀ v, derivativeAlong cov c P v = -curvature cov (J v) (velocity c v) (velocity c v) := by
  dsimp only
  let c := fun v ↦ F (0, v)
  let J := fun v ↦ velocity (n := n) (fun s ↦ F (s, v)) 0
  let P := derivativeAlong cov c J
  refine ⟨variationJacobiSmooth F hF 0, ?_⟩
  suffices h : ∀ v, ContMDiffAt 𝓘(ℝ, ℝ) ((Model n).prod 𝓘(ℝ, Euc n)) ∞
      (fun w ↦ (⟨c w, P w⟩ : TangentBundle (Model n) M)) v ∧
      derivativeAlong cov c P v = -curvature cov (J v) (velocity c v) (velocity c v) by
    exact ⟨fun v ↦ (h v).1, fun v ↦ (h v).2⟩
  intro v
  let p : ℝ × ℝ := (0, v)
  let x := F p
  let T := tangentChart (n := n) x
  let φ := extChartAt (Model n) x
  let f := φ ∘ F
  let K := chartConnection cov x ∘ F
  let A := partialS f
  let B := partialT f
  let Q := fun q ↦ partialS B q + K q (B q) (A q)
  let H := fun q ↦ partialT B q + K q (B q) (B q)
  let S := fun q : ℝ × ℝ ↦ velocity (n := n) (fun s ↦ F (s, q.2)) q.1
  let U := fun q : ℝ × ℝ ↦ velocity (n := n) (fun t ↦ F (q.1, t)) q.2
  have hx : x ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hF' : ContMDiff 𝓘(ℝ, ℝ × ℝ) (Model n) ∞ F := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hF
  have hs (t : ℝ) : ContMDiff 𝓘(ℝ, ℝ) (Model n) ∞ (fun s ↦ F (s, t)) :=
    hF'.comp (contMDiff_id.prodMk_space contMDiff_const)
  have ht (s : ℝ) : ContMDiff 𝓘(ℝ, ℝ) (Model n) ∞ (fun t ↦ F (s, t)) := (hFG s).1
  have hSw : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (Model n) ∞ (F ∘ Prod.swap) := by
    change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (Model n) ∞ _
    exact hF.comp (contMDiff_snd.prodMk contMDiff_fst)
  have hf (q : ℝ × ℝ) (hq : F q ∈ T.baseSet) : ContDiffAt ℝ ∞ f q :=
    ((contMDiffAt_extChartAt' (I := Model n) hq).comp q (hF' q)).contDiffAt
  have hK (q : ℝ × ℝ) (hq : F q ∈ T.baseSet) : ContDiffAt ℝ ∞ K q :=
    ((chartConnectionSmooth g cov hLC hq).comp q (hF' q)).contDiffAt
  have hcS (q : ℝ × ℝ) (hq : F q ∈ T.baseSet) : tangentCoord x (F q) (S q) = A q := by
    have h := deriv_comp_curve ((contMDiffAt_extChartAt' (I := Model n) (n := ∞) hq).mdifferentiableAt (by simp))
      ((hs q.2).mdifferentiableAt (by simp) (x := q.1))
    have hh := sliceDerivS ((hf q hq).differentiableAt (by simp))
    rw [show tangentCoord x (F q) = mfderiv (Model n) 𝓘(ℝ, Euc n) φ (F q) from
      TangentBundle.continuousLinearMapAt_trivializationAt (I := Model n) hq]
    exact h.symm.trans hh
  have hcU (q : ℝ × ℝ) (hq : F q ∈ T.baseSet) : tangentCoord x (F q) (U q) = B q := by
    have h := deriv_comp_curve ((contMDiffAt_extChartAt' (I := Model n) (n := ∞) hq).mdifferentiableAt (by simp))
      ((ht q.1).mdifferentiableAt (by simp) (x := q.2))
    have hh := sliceDerivT ((hf q hq).differentiableAt (by simp))
    rw [show tangentCoord x (F q) = mfderiv (Model n) 𝓘(ℝ, Euc n) φ (F q) from
      TangentBundle.continuousLinearMapAt_trivializationAt (I := Model n) hq]
    exact h.symm.trans hh
  have hQ (q : ℝ × ℝ) (hq : F q ∈ T.baseSet) :
      tangentCoord x (F q) (derivativeAlong cov (fun s ↦ F (s, q.2)) (fun s ↦ U (s, q.2)) q.1) = Q q := by
    have hE : (fun s ↦ tangentCoord x (F (s, q.2)) (U (s, q.2))) =ᶠ[nhds q.1]
        fun s ↦ B (s, q.2) := by
      filter_upwards [(hs q.2).continuous.continuousAt.eventually_mem (T.open_baseSet.mem_nhds hq)] with s hs'
      exact hcU (s, q.2) hs'
    have hUs : ContMDiffAt 𝓘(ℝ, ℝ) ((Model n).prod 𝓘(ℝ, Euc n)) ∞
        (fun s ↦ (⟨F (s, q.2), U (s, q.2)⟩ : TangentBundle (Model n) M)) q.1 :=
      (variationJacobiSmooth (F ∘ Prod.swap) hSw q.2) q.1
    rw [derivAlongChart cov (fun s ↦ F (s, q.2)) (fun s ↦ U (s, q.2)) q.1 hq hUs,
      hE.deriv_eq, sliceDerivS ((partialTSmooth (hf q hq)).differentiableAt (by simp))]
    change _ + chartConnection cov x (F q) (tangentCoord x (F q) (U q))
      (tangentCoord x (F q) (S q)) = _
    rw [hcS q hq, hcU q hq]
    rfl
  have hH (q : ℝ × ℝ) (hq : F q ∈ T.baseSet) : H q = 0 := by
    have hE : (fun t ↦ tangentCoord x (F (q.1, t)) (U (q.1, t))) =ᶠ[nhds q.2]
        fun t ↦ B (q.1, t) := by
      filter_upwards [(ht q.1).continuous.continuousAt.eventually_mem (T.open_baseSet.mem_nhds hq)] with t ht'
      exact hcU (q.1, t) ht'
    have he := derivAlongChart cov (fun t ↦ F (q.1, t)) (velocity (fun t ↦ F (q.1, t)))
      q.2 hq (velocitySmooth _ (ht q.1) q.2)
    rw [(hFG q.1).2 q.2, map_zero, hE.deriv_eq,
      sliceDerivT ((partialTSmooth (hf q hq)).differentiableAt (by simp))] at he
    change 0 = _ + chartConnection cov x (F q) (tangentCoord x (F q) (U q))
      (tangentCoord x (F q) (U q)) at he
    rw [hcU q hq] at he
    exact he.symm
  have hPC : (fun w ↦ tangentCoord x (c w) (P w)) =ᶠ[nhds v] fun w ↦ Q (0, w) := by
    filter_upwards [(ht 0).continuous.continuousAt.eventually_mem (T.open_baseSet.mem_nhds hx)] with w hw
    change tangentCoord x (c w) (derivativeAlong cov c J w) = _
    rw [variationTorsion g cov hLC F hF 0 w]
    exact hQ (0, w) hw
  have hA := partialSSmooth (hf p hx)
  have hB := partialTSmooth (hf p hx)
  have hQd : ContDiffAt ℝ ∞ Q p :=
    (partialSSmooth hB).add (((hK p hx).clm_apply hB).clm_apply hA)
  have hQs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc n) ∞ (fun w ↦ Q (0, w)) v :=
    hQd.contMDiffAt.comp v (contMDiff_const.prodMk_space contMDiff_id).contMDiffAt
  have hPs : ContMDiffAt 𝓘(ℝ, ℝ) ((Model n).prod 𝓘(ℝ, Euc n)) ∞
      (fun w ↦ (⟨c w, P w⟩ : TangentBundle (Model n) M)) v := by
    refine (T.contMDiffAt_iff (T.mem_source.mpr hx)).mpr ⟨ht 0 v, hQs.congr_of_eventuallyEq ?_⟩
    filter_upwards [hPC, (ht 0).continuous.continuousAt.eventually_mem (T.open_baseSet.mem_nhds hx)] with w hq hw
    exact (T.continuousLinearMapAt_apply_of_mem ℝ hw (P w)).symm.trans hq
  refine ⟨hPs, ?_⟩
  have hDx := derivAlongChart cov c P v hx hPs
  rw [hPC.deriv_eq, sliceDerivT (hQd.differentiableAt (by simp))] at hDx
  have hU := hcU p hx
  change tangentCoord x x (velocity c v) = B p at hU
  have hS := hcS p hx
  change tangentCoord x x (J v) = A p at hS
  change tangentCoord x x (derivativeAlong cov c P v) = partialT Q p +
    K p (tangentCoord x x (P v)) (tangentCoord x x (velocity c v)) at hDx
  have hP0 : tangentCoord x x (P v) = Q p := hPC.self_of_nhds
  rw [hP0, hU] at hDx
  have hHs : ContDiffAt ℝ ∞ H p :=
    (partialTSmooth hB).add (((hK p hx).clm_apply hB).clm_apply hB)
  have hHs0 : partialS H p = 0 := by
    rw [← sliceDerivS (hHs.differentiableAt (by simp))]
    have he : (fun s ↦ H (s, v)) =ᶠ[nhds (0 : ℝ)] fun _ ↦ (0 : Euc n) := by
      filter_upwards [(hs v).continuous.continuousAt.eventually_mem (T.open_baseSet.mem_nhds hx)] with s hs'
      exact hH (s, v) hs'
    exact he.deriv_eq.trans (deriv_const _ _)
  have hcK := (chartConnectionSmooth g cov hLC hx).mdifferentiableAt (by simp)
  have hsK : partialS K p = mvfderiv (Model n) (chartConnection cov x) x (J v) :=
    (sliceDerivS ((hK p hx).differentiableAt (by simp))).symm.trans
      (deriv_comp_curve hcK ((hs v).mdifferentiableAt (by simp) (x := 0)))
  have htK : partialT K p = mvfderiv (Model n) (chartConnection cov x) x (velocity c v) :=
    (sliceDerivT ((hK p hx).differentiableAt (by simp))).symm.trans
      (deriv_comp_curve hcK ((ht 0).mdifferentiableAt (by simp) (x := v)))
  have hcalc := chartJacobiCalculation f K p (hf p hx) (hK p hx)
  change partialT Q p + K p (Q p) (B p) - (partialS H p + K p (H p) (A p)) = _ at hcalc
  rw [hH p hx, hHs0, map_zero, ContinuousLinearMap.zero_apply, add_zero, sub_zero, hsK, htK] at hcalc
  have hinj : Function.Injective (tangentCoord (n := n) x x) :=
    Function.LeftInverse.injective (T.symmL_continuousLinearMapAt hx)
  apply hinj
  change tangentCoord x x (derivativeAlong cov c P v) =
    tangentCoord x x (-curvature cov (J v) (velocity c v) (velocity c v))
  rw [hDx, hcalc, map_neg, curvatureInChart g cov hLC, chartCurvature, hS, hU]
  dsimp only [A, B, K, Function.comp_apply, x]
  abel

private theorem componentBound (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (a b c : Fin n → ℝ) (hR : (∑ i, ∑ j, ∑ k, ∑ l, R i j k l ^ 2) ≤ 1) :
    2 * (-(∑ i, ∑ j, ∑ k, ∑ l, R i j k l * (a i * (b j * (b k * c l))))) ≤
      (∑ i, b i ^ 2) * ((∑ i, a i ^ 2) + ∑ i, c i ^ 2) := by
  let I := Fin n × Fin n × Fin n × Fin n
  let f : I → ℝ := fun i ↦ R i.1 i.2.1 i.2.2.1 i.2.2.2
  let h : I → ℝ := fun i ↦ a i.1 * (b i.2.1 * (b i.2.2.1 * c i.2.2.2))
  let A := ∑ i, a i ^ 2
  let B := ∑ i, b i ^ 2
  let C := ∑ i, c i ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hf : (∑ i, f i ^ 2) ≤ 1 := by
    simpa only [I, f, Fintype.sum_prod_type] using hR
  have hh : (∑ i, h i ^ 2) = A * (B * (B * C)) := by
    simp only [I, h, A, B, C, Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  have hp := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f h
  have hsq : (∑ i, f i * h i) ^ 2 ≤ A * (B * (B * C)) := hp.trans
    (by rw [hh]; exact (mul_le_mul_of_nonneg_right hf (by positivity)).trans_eq (one_mul _))
  have hPair : 4 * A * C ≤ (A + C) ^ 2 := by nlinarith [sq_nonneg (A - C)]
  have hS : (2 * (-(∑ i, f i * h i))) ^ 2 ≤ (B * (A + C)) ^ 2 := calc
    _ = 4 * (∑ i, f i * h i) ^ 2 := by ring
    _ ≤ 4 * (A * (B * (B * C))) := by gcongr
    _ = B ^ 2 * (4 * A * C) := by ring
    _ ≤ B ^ 2 * (A + C) ^ 2 := by gcongr
    _ = _ := by ring
  have hPos : 0 ≤ B * (A + C) := mul_nonneg hB (add_nonneg hA hC)
  have hFinal : 2 * (-(∑ i, f i * h i)) ≤ B * (A + C) := by
    by_cases hnon : 0 ≤ 2 * (-(∑ i, f i * h i))
    · exact (sq_le_sq₀ hnon hPos).mp hS
    · exact (le_of_not_ge hnon).trans hPos
  simpa only [I, f, h, A, B, C, Fintype.sum_prod_type] using hFinal

open scoped InnerProductSpace in
private theorem curvatureCross (g : Metric n M) (cov : Connection n M)
    (hLC : IsLeviCivita g cov) (hR : CurvatureBound g cov)
    (x : M) (v w z : TangentSpace (Model n) x) :
    2 * g.inner x w (-curvature cov v z z) ≤
      g.inner x z z * (g.inner x v v + g.inner x w w) := by
  letI : FiniteDimensional ℝ (TangentSpace (Model n) x) := by
    change FiniteDimensional ℝ (Euc n)
    infer_instance
  letI : RiemannianBundle (TangentSpace (Model n) : M → Type) := ⟨g.toRiemannianMetric⟩
  have hn : Module.finrank ℝ (TangentSpace (Model n) x) = n := finrank_euclideanSpace_fin
  let e := (stdOrthonormalBasis ℝ (TangentSpace (Model n) x)).reindex (finCongr hn)
  let R (i j k l : Fin n) := g.inner x (curvature cov (e i) (e j) (e k)) (e l)
  have hR' : (∑ i, ∑ j, ∑ k, ∑ l, R i j k l ^ 2) ≤ 1 :=
    hR x e.toBasis (fun i j ↦ e.inner_eq_ite i j)
  have hnSq (y : TangentSpace (Model n) x) : (∑ i, e.repr y i ^ 2) = g.inner x y y := by
    calc
      _ = ∑ i, ⟪y, e i⟫_ℝ * ⟪e i, y⟫_ℝ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_two, e.repr_apply_apply, real_inner_comm y (e i)]
      _ = _ := e.sum_inner_mul_inner y y
  have hRexp : g.inner x (curvature cov v z z) w =
      ∑ i, ∑ j, ∑ k, ∑ l, R i j k l * (e.repr v i * (e.repr z j * (e.repr z k * e.repr w l))) := by
    obtain ⟨hfirst, hsecond, hthird⟩ := curvatureLinear g cov hLC x
    have expand (L : TangentSpace (Model n) x →ₗ[ℝ] ℝ) (q : TangentSpace (Model n) x) :
        L q = ∑ i, e.repr q i * L (e i) := by
      conv_lhs => rw [← e.toBasis.sum_repr q]
      simp only [map_sum, map_smul, smul_eq_mul] <;> rfl
    have h₁ : g.inner x (curvature cov v z z) w =
        ∑ i, e.repr v i * g.inner x (curvature cov (e i) z z) w := by
      exact expand (((g.inner x).flip w).toLinearMap.comp (IsLinearMap.mk' _ (hfirst z z))) v
    have h₂ (a : TangentSpace (Model n) x) : g.inner x (curvature cov a z z) w =
        ∑ j, e.repr z j * g.inner x (curvature cov a (e j) z) w := by
      exact expand (((g.inner x).flip w).toLinearMap.comp (IsLinearMap.mk' _ (hsecond a z))) z
    have h₃ (a b : TangentSpace (Model n) x) : g.inner x (curvature cov a b z) w =
        ∑ k, e.repr z k * g.inner x (curvature cov a b (e k)) w := by
      exact expand (((g.inner x).flip w).toLinearMap.comp (IsLinearMap.mk' _ (hthird a b))) z
    rw [h₁]
    simp_rw [h₂, h₃]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show g.inner x (curvature cov (e i) (e j) (e k)) w = ∑ l, e.repr w l * R i j k l from
      expand (g.inner x (curvature cov (e i) (e j) (e k))).toLinearMap w]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hc := componentBound R (e.repr v) (e.repr z) (e.repr w) hR'
  rw [← hRexp, hnSq, hnSq, hnSq] at hc
  simpa only [map_neg, g.symm x w (curvature cov v z z)] using hc

private noncomputable def variation (exp : TangentBundle (Model n) M → M) (γ : ℝ → M)
    (V W : (t : ℝ) → TangentSpace (Model n) (γ t)) (t a : ℝ) (p : ℝ × ℝ) : M :=
  let x := t + p.1 * a
  exp ⟨γ x, p.2 • (V x + p.1 • W x)⟩

private theorem variationSmooth (cov : Connection n M) (exp : TangentBundle (Model n) M → M)
    (hExp : IsExponential cov exp) (γ : ℝ → M)
    (V W : (t : ℝ) → TangentSpace (Model n) (γ t)) (g : Metric n M)
    (hV : IsParallelNormal g cov γ V) (hW : IsParallelNormal g cov γ W) (t a : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (Model n) ∞ (variation exp γ V W t a) := by
  let q : ℝ × ℝ → ℝ := fun p ↦ t + p.1 * a
  have hq : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ q :=
    contMDiff_const.add (contMDiff_fst.mul contMDiff_const)
  have hv := hV.1.comp hq
  have hw := hW.1.comp hq
  refine hExp.1.comp ?_
  intro p
  obtain ⟨hg, hvp⟩ := contMDiffAt_totalSpace.mp (hv p)
  have hwp := (contMDiffAt_totalSpace.mp (hw p)).2
  refine contMDiffAt_totalSpace.mpr ⟨hg, ?_⟩
  let T := trivializationAt (Euc n) (TangentSpace (Model n) : M → Type) (γ (q p))
  have hsmooth := (contMDiffAt_snd (p := p)).smul
    (hvp.add ((contMDiffAt_fst (p := p)).smul hwp))
  refine hsmooth.congr_of_eventuallyEq ?_
  have hmem : ∀ᶠ x in nhds p, γ (q x) ∈ T.baseSet :=
    hg.continuousAt.eventually_mem
      (T.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _))
  filter_upwards [hmem] with x hx
  change (T ⟨γ (q x), x.2 • (V (q x) + x.1 • W (q x))⟩).2 =
    x.2 • ((T ⟨γ (q x), V (q x)⟩).2 + x.1 • (T ⟨γ (q x), W (q x)⟩).2)
  simp only [← T.continuousLinearMapAt_apply_of_mem ℝ hx, map_smul, map_add]

private theorem derivativeAlong_congr (cov : Connection n M) {c d : ℝ → M} (hd : c = d)
    {X : (s : ℝ) → TangentSpace (Model n) (c s)} {Y : (s : ℝ) → TangentSpace (Model n) (d s)}
    (hXY : ∀ s, HEq (X s) (Y s)) (s : ℝ) :
    HEq (derivativeAlong cov c X s) (derivativeAlong cov d Y s) := by
  subst d
  have h : X = Y := funext fun x ↦ eq_of_heq (hXY x)
  subst Y
  rfl

private theorem variationInitial (g : Metric n M) (cov : Connection n M)
    (exp : TangentBundle (Model n) M → M) (hExp : IsExponential cov exp)
    (γ : ℝ → M) (hγ : IsGeodesic cov γ)
    (hunit : ∀ t, g.inner (γ t) (velocity γ t) (velocity γ t) = 1)
    (V W : (t : ℝ) → TangentSpace (Model n) (γ t))
    (hV : IsParallelNormal g cov γ V) (hW : IsParallelNormal g cov γ W) (t a : ℝ) :
    let F := variation exp γ V W t a
    let c := fun v ↦ F (0, v)
    let J := fun v ↦ velocity (n := n) (fun s ↦ F (s, v)) 0
    let P := derivativeAlong cov c J
    P 0 = derivativeAlong cov (fun s ↦ F (s, 0))
      (fun s ↦ velocity (n := n) (fun v ↦ F (s, v)) 0) 0 →
    g.inner (c 0) (J 0) (J 0) + g.inner (c 0) (P 0) (P 0) =
      a ^ 2 + g.inner (γ t) (W t) (W t) := by
  dsimp only
  intro hTorsion
  let F := variation exp γ V W t a
  let q : ℝ → ℝ := fun s ↦ t + s * a
  let d : ℝ → M := γ ∘ q
  let Y : (s : ℝ) → TangentSpace (Model n) (d s) := fun s ↦ V (q s) + s • W (q s)
  have hex (s : ℝ) := hExp.2 (γ (q s)) (Y s)
  choose hb hg hvel using hex
  have hd : (fun s : ℝ ↦ F (s, 0)) = d := funext hb
  have hq0 : q 0 = t := by simp [q]
  have hd0 : d 0 = γ t := congrArg γ hq0
  have hF0 : F (0, 0) = γ t := (hb 0).trans hd0
  have hqD : HasDerivAt q a 0 := by
    simpa only [q, id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add t
  have hqM := hqD.hasFDerivAt.hasMFDerivAt
  have hVelD : velocity (n := n) d 0 = a • velocity γ t := by
    have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) (Model n) γ (q 0) := hγ.1.mdifferentiableAt (by simp)
    have hMD := hγd.hasMFDerivAt.comp 0 hqM
    change velocity (n := n) (γ ∘ q) 0 = _
    rw [velocity, hMD.mfderiv]
    change mfderiv 𝓘(ℝ, ℝ) (Model n) γ (q 0) ((1 : ℝ) * a) = _
    have hh : (1 : ℝ) * a = a • (1 : ℝ) := (one_mul a).trans (mul_one a).symm
    rw [hh]
    exact ((mfderiv 𝓘(ℝ, ℝ) (Model n) γ (q 0)).map_smul a (1 : ℝ)).trans
      (congrArg (fun x : ℝ ↦ a • velocity (n := n) γ x) hq0)
  have hY (s : ℝ) : HEq (velocity (n := n) (fun v ↦ F (s, v)) 0) (Y s) :=
    (eqRec_heq (hb s) _).symm.trans (heq_of_eq (hvel s))
  have hP := derivativeAlong_congr cov hd hY 0
  have hP' : derivativeAlong cov d Y 0 = W t := by
    let T := trivializationAt (Euc n) (TangentSpace (Model n) : M → Type) (γ t)
    let A : ℝ → Euc n := fun s ↦ T.continuousLinearMapAt ℝ (γ s) (V s)
    let B : ℝ → Euc n := fun s ↦ T.continuousLinearMapAt ℝ (γ s) (W s)
    have hmem : ∀ᶠ s in nhds t, γ s ∈ T.baseSet := (hγ.1.continuous.continuousAt : ContinuousAt γ t).eventually_mem
      (T.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _))
    have hAd : DifferentiableAt ℝ A t := by
      have h := (contMDiffAt_totalSpace.mp (hV.1 t)).2
      apply ((h.congr_of_eventuallyEq ?_).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).differentiableAt
      filter_upwards [hmem] with s hs using T.continuousLinearMapAt_apply_of_mem ℝ hs (V s)
    have hBd : DifferentiableAt ℝ B t := by
      have h := (contMDiffAt_totalSpace.mp (hW.1 t)).2
      apply ((h.congr_of_eventuallyEq ?_).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).differentiableAt
      filter_upwards [hmem] with s hs using T.continuousLinearMapAt_apply_of_mem ℝ hs (W s)
    have hC : deriv (fun s ↦ T.continuousLinearMapAt ℝ (d s) (Y s)) 0 =
        a • deriv A t + B t := by
      have ha := HasDerivAt.scomp_of_eq (0 : ℝ) hAd.hasDerivAt hqD hq0.symm
      have hb' := HasDerivAt.scomp_of_eq (0 : ℝ) hBd.hasDerivAt hqD hq0.symm
      have hc := (hasDerivAt_id (0 : ℝ)).fun_smul hb'
      have h := ha.fun_add hc
      simp only [d, Y, map_add, map_smul]
      change deriv (fun s ↦ A (q s) + s • B (q s)) 0 = _
      have h' : deriv (fun s ↦ A (q s) + s • B (q s)) 0 = a • deriv A t + B (q 0) := by
        simpa only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, id_eq,
          zero_smul, one_smul, zero_add] using h.deriv
      exact h'.trans (congrArg (a • deriv A t + ·) (congrArg B hq0))
    have hY0 : Y 0 = V t := by
      change V (q 0) + (0 : ℝ) • W (q 0) = V t
      rw [zero_smul, add_zero]
      exact congrArg (fun s : ℝ ↦ (V s : Euc n)) hq0
    change (trivializationAt (Euc n) (TangentSpace (Model n) : M → Type) (γ (q 0))).symmL ℝ
      (γ (q 0)) (deriv (fun s ↦ (trivializationAt (Euc n) (TangentSpace (Model n) : M → Type)
        (γ (q 0))).continuousLinearMapAt ℝ (d s) (Y s)) 0) +
      cov (FiberBundle.extend (Euc n) (Y 0)) (γ (q 0)) (velocity d 0) = _
    let A0 (x : M) : Euc n :=
      let T' := trivializationAt (Euc n) (TangentSpace (Model n) : M → Type) x
      T'.symmL ℝ x (deriv (fun s ↦ T'.continuousLinearMapAt ℝ (d s) (Y s)) 0)
    let B0 (x : M) : Euc n := cov (FiberBundle.extend (Euc n) (x := x) (Y 0)) x (velocity d 0)
    change A0 (γ (q 0)) + B0 (γ (q 0)) = (W t : Euc n)
    have hx0 : γ (q 0) = γ t := hd0
    rw [congrArg A0 hx0, congrArg B0 hx0]
    dsimp only [B0]
    rw [hY0, hVelD]
    change T.symmL ℝ (γ t) (deriv (fun s ↦ T.continuousLinearMapAt ℝ (d s) (Y s)) 0) +
      cov (FiberBundle.extend (Euc n) (V t)) (γ t) (a • velocity γ t) = _
    rw [hC]
    simp only [map_add, map_smul]
    change a • T.symmL ℝ (γ t) (deriv A t) + T.symmL ℝ (γ t) (B t) +
      a • cov (FiberBundle.extend (Euc n) (V t)) (γ t) (velocity γ t) = _
    rw [T.symmL_continuousLinearMapAt (FiberBundle.mem_baseSet_trivializationAt _ _ _) (W t),
      add_right_comm, ← smul_add]
    change a • derivativeAlong cov γ V t + W t = _
    rw [(hV.2 t).1, smul_zero, zero_add]
  have hP0 : derivativeAlong cov (fun v ↦ F (0, v))
      (fun v ↦ velocity (n := n) (fun s ↦ F (s, v)) 0) 0 = W t :=
    hTorsion.trans (eq_of_heq (hP.trans (heq_of_eq hP')))
  change g.inner (F (0, 0)) (velocity (fun s ↦ F (s, 0)) 0) (velocity (fun s ↦ F (s, 0)) 0) +
    g.inner (F (0, 0)) _ _ = _
  rw [hP0, hd, hVelD, hF0]
  simp [map_smul, hunit, pow_two]

end Geometry

theorem OMA.solution : type_of% @OMA.S_mo_423024.main := by
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  intro n M _ _ _ _ _ g cov exp hLC hExp hR L hL0 hL hInj γ hγ hperiod hunit
    r hr hr0 V W hV hW t a hsmall
  let F := variation exp γ V W t a
  let c := fun v ↦ F (0, v)
  let J := fun v ↦ velocity (n := n) (fun s ↦ F (s, v)) 0
  let P := derivativeAlong cov c J
  let U := velocity (n := n) c
  have hFG (s : ℝ) : IsGeodesic cov (fun v ↦ F (s, v)) :=
    (hExp.2 (γ (t + s * a)) (V (t + s * a) + s • W (t + s * a))).choose_spec.1
  have hc : IsGeodesic cov c := hFG 0
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (Model n) ∞ F :=
    variationSmooth cov exp hExp γ V W g hV hW t a
  obtain ⟨hJ, hP, hJac⟩ := jacobiVariation g cov hLC F hF hFG
  have hU := velocitySmooth c hc.1
  have hSpeed (v : ℝ) : g.inner (c v) (U v) (U v) = g.inner (γ t) (V t) (V t) := by
    have hD (s : ℝ) : HasDerivAt (fun x ↦ g.inner (c x) (U x) (U x)) 0 s := by
      simpa only [U, hc.2, map_zero, mul_zero] using metricAlong g cov hLC c U hU s
    rw [show g.inner (c v) (U v) (U v) = g.inner (c 0) (U 0) (U 0) from
      is_const_of_deriv_eq_zero (fun s ↦ (hD s).differentiableAt) (fun s ↦ (hD s).deriv) v 0]
    have h := hExp.2 (γ t) (V t)
    obtain ⟨hbase, _, hVel⟩ := h
    have hc' : c = fun s : ℝ ↦ exp ⟨γ t, s • V t⟩ := by
      funext s
      dsimp only [c, F, variation]
      have hz : t + (0 : ℝ) * a = t := by ring
      simp only [zero_smul, add_zero]
      exact congrArg (fun q : ℝ ↦ exp ⟨γ q, s • V q⟩) hz
    have hc0 : c 0 = γ t := by rw [hc']; exact hbase
    have hVel' : velocity (n := n) c 0 = V t := by
      rw [hc']
      exact eq_of_heq ((eqRec_heq hbase _).symm.trans (heq_of_eq hVel))
    change g.inner (c 0) (velocity c 0) (velocity c 0) = _
    rw [hc0, hVel']
  let E : ℝ → ℝ := fun v ↦ g.inner (c v) (J v) (J v) + g.inner (c v) (P v) (P v)
  let E' : ℝ → ℝ := fun v ↦ 2 * g.inner (c v) (J v) (P v) +
    2 * g.inner (c v) (P v) (-curvature cov (J v) (U v) (U v))
  have hD (s : ℝ) : HasDerivAt E (E' s) s := by
    have hd := (metricAlong g cov hLC c J hJ s).add (metricAlong g cov hLC c P hP s)
    change HasDerivAt E _ s at hd
    have hJs : derivativeAlong cov c P s = -curvature cov (J s) (U s) (U s) := hJac s
    rw [hJs] at hd
    exact hd
  have hEn (s : ℝ) : 0 ≤ E s := add_nonneg (metricNonneg g _ _) (metricNonneg g _ _)
  have hbound (s : ℝ) : E' s ≤ (5 / 4) * E s := by
    have hCross := metricCross g (c s) (J s) (P s)
    have hCurv := curvatureCross g cov hLC hR (c s) (J s) (P s) (U s)
    have hq : g.inner (c s) (U s) (U s) ≤ 1 / 4 := by
      rw [hSpeed]
      have hr' : r ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by gcongr
      linarith
    have hmul := mul_le_mul_of_nonneg_right hq (hEn s)
    change _ ≤ E s at hCross
    change _ ≤ g.inner (c s) (U s) (U s) * E s at hCurv
    dsimp only [E']
    linarith
  have hinit : E 0 = a ^ 2 + g.inner (γ t) (W t) (W t) :=
    variationInitial g cov exp hExp γ hγ hunit V W hV hW t a (variationTorsion g cov hLC F hF 0 0)
  have hfinal : pullbackEnergy g exp γ V W t a = g.inner (c 1) (J 1) (J 1) := by
    unfold pullbackEnergy
    have hcurve : (fun s : ℝ ↦ exp ⟨γ (t + s * a), V (t + s * a) + s • W (t + s * a)⟩) =
        fun s ↦ F (s, 1) := by
      funext s
      simp [F, variation]
    rw [hcurve]
  rw [hfinal, ← hinit]
  exact (le_add_of_nonneg_right (metricNonneg g (c 1) (P 1))).trans
    (energyGrowth hD (fun s _ ↦ hbound s) (hEn 0))
