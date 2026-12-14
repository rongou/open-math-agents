import OMAStatements.S_mo_153972

/- Crux. For every natural number n, every smooth manifold M modeled on
BaseModel n with no boundary, every chart center a of its cotangent bundle, and every coordinate
z in the target of the extended chart at a, the pullback by that inverse chart
of the constant pointwise canonical two-form is the canonical two-form on
BaseModel n × (BaseModel n →L[ℝ] ℝ). The canonical two-form is the exterior
derivative of the one-form at (q,p) sending a vector (u,v) to p u. -/

open OMA.S_mo_153972
open Set Filter Bundle ContinuousAlternatingMap MeasureTheory
open scoped Manifold ContDiff Topology BigOperators ENNReal

private theorem alt_comp
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} (a : ContinuousAlternatingMap ℝ G ℝ (Fin k))
    (f : F →L[ℝ] G) (g : E →L[ℝ] F) :
    (a.compContinuousLinearMap f).compContinuousLinearMap g =
      a.compContinuousLinearMap (f.comp g) := by
  ext v
  rfl

private theorem alt_id
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (a : ContinuousAlternatingMap ℝ E ℝ (Fin k)) :
    a.compContinuousLinearMap (ContinuousLinearMap.id ℝ E) = a := by
  ext v
  rfl

private theorem smoothness_two : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr le_top

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
private theorem chartwise_extDeriv
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ X]
    (form : E → ContinuousAlternatingMap ℝ E ℝ (Fin 1))
    (hform : Differentiable ℝ form)
    (θ : (x : X) → ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin 1))
    (hθ : ∀ a x : X, x ∈ (extChartAt I a).source →
      (form (extChartAt I a x)).compContinuousLinearMap
        (mfderiv I 𝓘(ℝ, E) (extChartAt I a) x) = θ x)
    (omega : ContinuousAlternatingMap ℝ E ℝ (Fin 2))
    (homega : ∀ z, extDeriv form z = omega)
    (a : X) (z : E) (hz : z ∈ (extChartAt I a).target) :
    formInChart I (fun _ ↦ omega) a z = omega := by
  let e := extChartAt I a
  let y := e.symm z
  let e' := extChartAt I y
  let g : E → E := e' ∘ e.symm
  have hi (w : E) (hw : w ∈ e.target) :
      ContMDiffAt 𝓘(ℝ, E) I ∞ e.symm w :=
    (contMDiffWithinAt_extChartAt_symm_target a hw).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hw)
  have hd (w : E) (hw : w ∈ e.target) (hw' : e.symm w ∈ e'.source) :
      fderiv ℝ g w =
        (mfderiv I 𝓘(ℝ, E) e' (e.symm w)).comp
          (mfderiv 𝓘(ℝ, E) I e.symm w) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp w
      (mdifferentiableAt_extChartAt (I := I) (x := y)
        (by simpa only [e', extChartAt_source] using hw'))
      ((hi w hw).mdifferentiableAt (by simp))
  have hz' : e.symm z ∈ e'.source := mem_extChartAt_source y
  have hEq : (fun w ↦ (form (g w)).compContinuousLinearMap (fderiv ℝ g w))
      =ᶠ[𝓝 z] form := by
    have hnear : ∀ᶠ w in 𝓝 z, e.symm w ∈ e'.source :=
      (hi z hz).continuousAt.eventually_mem ((isOpen_extChartAt_source y).mem_nhds hz')
    filter_upwards [(isOpen_extChartAt_target a).mem_nhds hz, hnear] with w hw hw'
    have hc := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := I) (x := a) hw
    rw [I.range_eq_univ, mfderivWithin_univ] at hc
    have h₁ : (form (e (e.symm w))).compContinuousLinearMap
        (mfderiv I 𝓘(ℝ, E) e (e.symm w)) = θ (e.symm w) :=
      hθ a (e.symm w) (e.map_target hw)
    have h₂ : (form (g w)).compContinuousLinearMap
        (mfderiv I 𝓘(ℝ, E) e' (e.symm w)) = θ (e.symm w) :=
      hθ y (e.symm w) hw'
    change (form (g w)).compContinuousLinearMap (fderiv ℝ g w) = form w
    let d : E →L[ℝ] TangentSpace I (e.symm w) := mfderiv 𝓘(ℝ, E) I e.symm w
    let d' : TangentSpace I (e.symm w) →L[ℝ] E := mfderiv I 𝓘(ℝ, E) e' (e.symm w)
    let d₁ : TangentSpace I (e.symm w) →L[ℝ] E := mfderiv I 𝓘(ℝ, E) e (e.symm w)
    have hcd : d₁.comp d = ContinuousLinearMap.id ℝ E := hc
    have ht : fderiv ℝ g w = d'.comp d := hd w hw hw'
    change (form (g w)).compContinuousLinearMap d' = θ (e.symm w) at h₂
    change (form (e (e.symm w))).compContinuousLinearMap d₁ = θ (e.symm w) at h₁
    rw [ht]
    calc
      _ = ((form (g w)).compContinuousLinearMap d').compContinuousLinearMap d := by
        ext v
        rfl
      _ = ((form (e (e.symm w))).compContinuousLinearMap d₁).compContinuousLinearMap d := by
        rw [h₁, h₂]
      _ = (form (e (e.symm w))).compContinuousLinearMap (d₁.comp d) := by
        ext v
        rfl
      _ = _ := by rw [hcd, alt_id, e.right_inv hw]
  have hg : ContDiffAt ℝ ∞ g z :=
    ((contMDiffAt_extChartAt (I := I) (x := y) (n := ∞)).comp z (hi z hz)).contDiffAt
  have h := (hEq.extDeriv_eq).symm.trans
    (extDeriv_pullback (hform (g z)) hg smoothness_two)
  rw [homega, homega, hd z hz hz'] at h
  rw [show mfderiv I 𝓘(ℝ, E) e' (e.symm z) = ContinuousLinearMap.id ℝ E
    from mfderiv_extChartAt_self (I := I) (x := y)] at h
  ext v
  exact DFunLike.congr_fun h.symm v

private abbrev CotE (n : ℕ) := BaseModel n × (BaseModel n →L[ℝ] ℝ)

private noncomputable def tautologicalCLM {n : ℕ} :
    CotE n →L[ℝ] ContinuousAlternatingMap ℝ (CotE n) ℝ (Fin 1) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
    ∘L ((ContinuousLinearMap.compL ℝ (CotE n) (BaseModel n) ℝ).flip
      (ContinuousLinearMap.fst ℝ (BaseModel n) (BaseModel n →L[ℝ] ℝ)))
    ∘L ContinuousLinearMap.snd ℝ (BaseModel n) (BaseModel n →L[ℝ] ℝ)

private noncomputable def canonical {n : ℕ} :
    ContinuousAlternatingMap ℝ (CotE n) ℝ (Fin 2) :=
  extDeriv (tautologicalCLM (n := n)) 0

private theorem extDeriv_tautological {n : ℕ} (z : CotE n) :
    extDeriv (tautologicalCLM (n := n)) z = canonical := by
  simp [canonical, extDeriv, ContinuousLinearMap.fderiv]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
private theorem canonical_apply {n : ℕ} (u v : CotE n) :
    canonical ![u, v] = u.2 v.1 - v.2 u.1 := by
  rw [canonical, extDeriv, ContinuousLinearMap.fderiv, alternatizeUncurryFin_apply,
    Fin.sum_univ_two]
  have h (x y : CotE n) (w : Fin 1 → CotE n) (hw : w 0 = y) :
      (tautologicalCLM x) w = x.2 y.1 := by
    change x.2 (w 0).1 = _
    rw [hw]
  have h₀ := h (![u, v] 0) v (Fin.removeNth 0 ![u, v]) (by rfl)
  have h₁ := h (![u, v] 1) u (Fin.removeNth 1 ![u, v]) (by rfl)
  rw [h₀, h₁]
  simp [sub_eq_add_neg, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem alt_pair
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ContinuousAlternatingMap ℝ F ℝ (Fin 2)) (f : E →L[ℝ] F) (u v : E) :
    (a.compContinuousLinearMap f) ![u, v] = a ![f u, f v] := by
  change (a fun i ↦ f (![u, v] i)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

-- Put the second block of ball coordinates in the base and the first in the dual fiber.
private noncomputable def ballCotangentEquiv (n : ℕ) : BallModel n ≃L[ℝ] CotE n :=
  EuclideanSpace.sumEquivProd.trans <|
    (ContinuousLinearEquiv.prodComm ℝ (BaseModel n) (BaseModel n)).trans <|
      (ContinuousLinearEquiv.refl ℝ (BaseModel n)).prodCongr
        (InnerProductSpace.toDual ℝ (BaseModel n)).toContinuousLinearEquiv

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 450000 in
private theorem ballCotangent_pairing {n : ℕ} (u v : BallModel n) :
    (canonical (n := n)) ![ballCotangentEquiv n u, ballCotangentEquiv n v] =
      standardPairing u v := by
  rw [canonical_apply]
  change inner ℝ ((EuclideanSpace.sumEquivProd u).1 : BaseModel n)
      ((EuclideanSpace.sumEquivProd v).2 : BaseModel n) -
    inner ℝ ((EuclideanSpace.sumEquivProd v).1 : BaseModel n)
      ((EuclideanSpace.sumEquivProd u).2 : BaseModel n) = _
  rw [PiLp.inner_apply, PiLp.inner_apply, standardPairing, Finset.sum_sub_distrib]
  simp only [RCLike.inner_apply, conj_trivial]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change v (Sum.inr i) * u (Sum.inl i) = u (Sum.inl i) * v (Sum.inr i)
  exact mul_comm _ _

private noncomputable abbrev ballBasis (n : ℕ) := PiLp.basisFun 2 ℝ (Fin n ⊕ Fin n)

private theorem J_pairing {n : ℕ} (u v : BallModel n) :
    Matrix.toBilin (ballBasis n) (Matrix.J (Fin n) ℝ) u v = -standardPairing u v := by
  rw [Matrix.toBilin_apply]
  simp [Matrix.J,
    Fintype.sum_sum_type, Matrix.one_apply, standardPairing, Finset.sum_sub_distrib]
  ring

open scoped Matrix in
private theorem det_pairing {n : ℕ} (d : BallModel n →L[ℝ] BallModel n)
    (hd : ∀ u v, standardPairing (d u) (d v) = standardPairing u v) :
    LinearMap.det d.toLinearMap = 1 := by
  let J := Matrix.J (Fin n) ℝ
  let S := Matrix.toBilin (ballBasis n) J
  let A := LinearMap.toMatrix (ballBasis n) (ballBasis n) d.toLinearMap
  have hS : S.comp d.toLinearMap d.toLinearMap = S := by
    ext u v
    change S (d u) (d v) = S u v
    simp only [S, J, J_pairing, hd]
  have hmat := congrArg (LinearMap.BilinForm.toMatrix (ballBasis n)) hS
  rw [LinearMap.BilinForm.toMatrix_comp (ballBasis n) (ballBasis n)] at hmat
  have hJ : LinearMap.BilinForm.toMatrix (ballBasis n) S = J :=
    LinearMap.BilinForm.toMatrix_toBilin _ _
  rw [hJ] at hmat
  have hA : Aᵀ ∈ Matrix.symplecticGroup (Fin n) ℝ := by
    rw [SymplecticGroup.mem_iff, Matrix.transpose_transpose]
    exact hmat
  have hdet := SymplecticGroup.det_eq_one hA
  rw [Matrix.det_transpose] at hdet
  exact (LinearMap.det_toMatrix (ballBasis n) d.toLinearMap).symm.trans hdet

private theorem chart_image_volume {n : ℕ} (s : Set (BallModel n))
    (hs : MeasurableSet s) (g : BallModel n → BallModel n)
    (hg : ∀ z ∈ s, DifferentiableAt ℝ g z)
    (hi : InjOn g s)
    (hp : ∀ z ∈ s, ∀ u v, standardPairing (fderiv ℝ g z u) (fderiv ℝ g z v) =
      standardPairing u v) :
    volume s = volume (g '' s) := by
  have h := lintegral_abs_det_fderiv_eq_addHaar_image (μ := volume) hs
    (fun z hz ↦ (hg z hz).hasFDerivAt.hasFDerivWithinAt (s := s)) hi
  rw [← h]
  calc
    _ = ∫⁻ _ in s, (1 : ℝ≥0∞) ∂volume := by simp
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hs] with z hz
      rw [show (fderiv ℝ g z).det = 1 from det_pairing _ (hp z hz)]
      simp

private theorem radius_bound {n : ℕ} (hn : 0 < n) (L : ℝ≥0∞) (hL : L < ⊤)
    (r : ℝ) (hr : 0 < r) (h : volume (Metric.ball (0 : BallModel n) r) ≤ L) :
    Real.pi * r ^ 2 ≤ max 1 (L.toReal * (n.factorial : ℝ)) := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
  have hd : Module.finrank ℝ (BallModel n) = 2 * n := by simp [BallModel, two_mul]
  rw [InnerProductSpace.volume_ball_of_dim_even hd, hd, pow_mul] at h
  have hh := ENNReal.toReal_mono (ne_of_lt hL) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi ^ n / (n.factorial : ℝ))] at hh
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hp : (Real.pi * r ^ 2) ^ n ≤ L.toReal * n.factorial := by
    rw [mul_pow]
    have hh' : (r ^ 2) ^ n * Real.pi ^ n / n.factorial ≤ L.toReal := by
      simpa only [mul_div_assoc] using hh
    rw [mul_comm (Real.pi ^ n)]
    exact (div_le_iff₀ hf).mp hh'
  by_cases h₁ : Real.pi * r ^ 2 ≤ 1
  · exact h₁.trans (le_max_left ..)
  · have h₂ := pow_le_pow_right₀ (le_of_not_ge h₁) (Nat.one_le_iff_ne_zero.mpr hn.ne')
    rw [pow_one] at h₂
    exact h₂.trans (hp.trans (le_max_right ..))

section Cotangent

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (BaseModel n) M]
  [IsManifold 𝓘(ℝ, BaseModel n) ∞ M]

private abbrev CotFiber (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (BaseModel n) M] (x : M) :=
  TangentSpace 𝓘(ℝ, BaseModel n) x →L[ℝ] Bundle.Trivial M ℝ x

private theorem cotChart_fst (a x : CotangentBundle n M) :
    (extChartAt (CotangentModel n) a x).1 = extChartAt 𝓘(ℝ, BaseModel n) a.1 x.1 := by
  rw [FiberBundle.extChartAt]
  rfl

private theorem cotChart_snd (a x : CotangentBundle n M)
    (hx : x.1 ∈ (chartAt (BaseModel n) a.1).source) :
    (extChartAt (CotangentModel n) a x).2 =
      x.2.comp (mfderiv 𝓘(ℝ, BaseModel n) 𝓘(ℝ, BaseModel n)
        (extChartAt 𝓘(ℝ, BaseModel n) a.1).symm
        (extChartAt 𝓘(ℝ, BaseModel n) a.1 x.1)) := by
  rw [FiberBundle.extChartAt]
  change (trivializationAt (BaseModel n →L[ℝ] ℝ) (CotFiber n) a.1 x).2 = _
  rw [hom_trivializationAt_apply]
  simp [ContinuousLinearMap.inCoordinates, Bundle.Trivial.fiberBundle_trivializationAt',
    TangentBundle.symmL_trivializationAt hx, mfderivWithin_univ]
  rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
private theorem cotangent_glues (a x : CotangentBundle n M)
    (hx : x ∈ (extChartAt (CotangentModel n) a).source) :
    (tautologicalCLM (extChartAt (CotangentModel n) a x)).compContinuousLinearMap
      (mfderiv (CotangentModel n) 𝓘(ℝ, CotE n) (extChartAt (CotangentModel n) a) x) =
    ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (CotangentModel n) x) ℝ (0 : Fin 1)
      (x.2.comp (mfderiv (CotangentModel n) 𝓘(ℝ, BaseModel n)
        (fun p : CotangentBundle n M ↦ p.1) x)) := by
  let e := extChartAt (CotangentModel n) a
  let b := extChartAt 𝓘(ℝ, BaseModel n) a.1
  let p : CotangentBundle n M → M := TotalSpace.proj
  have hb : x.1 ∈ b.source := by
    rw [FiberBundle.extChartAt, PartialEquiv.trans_source] at hx
    exact hx.2.1
  have he' : MDifferentiableAt (CotangentModel n) 𝓘(ℝ, CotE n) e x :=
    mdifferentiableAt_extChartAt (I := CotangentModel n) (x := a)
      (by simpa only [extChartAt_source] using hx)
  have hb' : MDifferentiableAt 𝓘(ℝ, BaseModel n) 𝓘(ℝ, BaseModel n) b (p x) :=
    mdifferentiableAt_extChartAt (I := 𝓘(ℝ, BaseModel n)) (x := a.1)
      (by simpa only [b, extChartAt_source] using hb)
  have hp : MDifferentiableAt (CotangentModel n) 𝓘(ℝ, BaseModel n) p x :=
    (contMDiffAt_proj (IB := 𝓘(ℝ, BaseModel n)) (n := ∞) (CotFiber n)).mdifferentiableAt
      (by simp)
  let fstMap : CotE n →L[ℝ] BaseModel n :=
    ContinuousLinearMap.fst ℝ (BaseModel n) (BaseModel n →L[ℝ] ℝ)
  have hf : MDifferentiableAt 𝓘(ℝ, CotE n) 𝓘(ℝ, BaseModel n) fstMap (e x) :=
    fstMap.mdifferentiableAt
  have hd : (ContinuousLinearMap.fst ℝ (BaseModel n) (BaseModel n →L[ℝ] ℝ)).comp
      (mfderiv (CotangentModel n) 𝓘(ℝ, CotE n) e x) =
      (mfderiv 𝓘(ℝ, BaseModel n) 𝓘(ℝ, BaseModel n) b (p x)).comp
      (mfderiv (CotangentModel n) 𝓘(ℝ, BaseModel n) p x) := by
    have hfst : mfderiv 𝓘(ℝ, CotE n) 𝓘(ℝ, BaseModel n) fstMap (e x) = fstMap :=
      ContinuousLinearMap.mfderiv_eq fstMap
    have hd₁ := mfderiv_comp x hf he'
    have hd₂ := mfderiv_comp x hb' hp
    let d : TangentSpace (CotangentModel n) x →L[ℝ] CotE n :=
      mfderiv (CotangentModel n) 𝓘(ℝ, CotE n) e x
    let df : CotE n →L[ℝ] BaseModel n := mfderiv 𝓘(ℝ, CotE n) 𝓘(ℝ, BaseModel n) fstMap (e x)
    change df = fstMap at hfst
    change _ = df.comp d at hd₁
    change fstMap.comp d = _
    rw [← hfst, ← hd₁, ← hd₂]
    congr 1
  have hi := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := 𝓘(ℝ, BaseModel n)) (x := a.1) hb
  rw [(modelWithCornersSelf ℝ (BaseModel n)).range_eq_univ, mfderivWithin_univ] at hi
  ext v
  change (e x).2 ((mfderiv (CotangentModel n) 𝓘(ℝ, CotE n) e x (v 0)).1) =
    x.2 (mfderiv (CotangentModel n) 𝓘(ℝ, BaseModel n) p x (v 0))
  rw [cotChart_snd a x (by simpa only [b, extChartAt_source] using hb)]
  change x.2 ((mfderiv 𝓘(ℝ, BaseModel n) 𝓘(ℝ, BaseModel n) b.symm (b (p x)))
    (((ContinuousLinearMap.fst ℝ (BaseModel n) (BaseModel n →L[ℝ] ℝ)).comp
      (mfderiv (CotangentModel n) 𝓘(ℝ, CotE n) e x)) (v 0))) = _
  rw [hd]
  change x.2 (((mfderiv 𝓘(ℝ, BaseModel n) 𝓘(ℝ, BaseModel n) b.symm (b (p x))).comp
    (mfderiv 𝓘(ℝ, BaseModel n) 𝓘(ℝ, BaseModel n) b (p x)))
      (mfderiv (CotangentModel n) 𝓘(ℝ, BaseModel n) p x (v 0))) = _
  rw [hi]
  rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
private theorem canonical_in_chart (a : CotangentBundle n M) (z : CotE n)
    (hz : z ∈ (extChartAt (CotangentModel n) a).target) :
    formInChart (CotangentModel n) (fun _ ↦ canonical) a z = canonical := by
  apply chartwise_extDeriv (E := CotE n) (CotangentModel n)
    (fun w : CotE n ↦ tautologicalCLM (n := n) w) _ _ cotangent_glues canonical
    extDeriv_tautological a z hz
  exact ContinuousLinearMap.differentiable (𝕜 := ℝ) (E := CotE n)
    (F := ContinuousAlternatingMap ℝ (CotE n) ℝ (Fin 1)) (tautologicalCLM (n := n))

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
private theorem canonical_symplectic :
    IsSymplectic (CotangentModel n)
      (fun _ : CotangentBundle n M ↦ canonical) := by
  constructor
  · intro a
    have heq := fun z hz ↦ canonical_in_chart a z hz
    refine ⟨contDiffOn_const.congr heq, ?_⟩
    intro z hz
    have hev : formInChart (CotangentModel n) (fun _ : CotangentBundle n M ↦ canonical) a
        =ᶠ[𝓝 z] fun _ ↦ canonical := by
      filter_upwards [(isOpen_extChartAt_target (I := CotangentModel n) a).mem_nhds hz] with w hw
      exact heq w hw
    rw [hev.extDeriv_eq]
    simp only [extDeriv, fderiv_fun_const]
    exact (alternatizeUncurryFinCLM ℝ (CotE n) ℝ).map_zero
  · intro x u hu
    change ∀ v : CotE n, canonical (n := n) ![(u : CotE n), v] = 0 at hu
    let u' : CotE n := u
    change ∀ v : CotE n, canonical (n := n) ![u', v] = 0 at hu
    have h₂ : u.2 = 0 := by
      ext w
      have ht := (canonical_apply u' (w, 0)).symm.trans (hu (w, 0))
      simpa using ht
    have h₁ : u.1 = 0 := by
      have ht := (canonical_apply u' (0, innerSL ℝ u.1)).symm.trans
        (hu (0, innerSL ℝ u.1))
      simpa [u', real_inner_self_eq_norm_sq] using ht
    exact Prod.ext h₁ h₂

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 700000 in
private theorem canonical_forward (a x : CotangentBundle n M)
    (hx : x ∈ (extChartAt (CotangentModel n) a).source) :
    (canonical (n := n)).compContinuousLinearMap
      (mfderiv (CotangentModel n) 𝓘(ℝ, CotE n) (extChartAt (CotangentModel n) a) x) =
      canonical (n := n) := by
  let I := CotangentModel n
  let e := extChartAt I a
  let d : CotE n →L[ℝ] CotE n := mfderiv I 𝓘(ℝ, CotE n) e x
  let di : CotE n →L[ℝ] CotE n := mfderiv 𝓘(ℝ, CotE n) I e.symm (e x)
  have h := canonical_in_chart a (e x) (e.map_source hx)
  have hh : (canonical (n := n)).compContinuousLinearMap di = canonical := by
    ext v
    exact DFunLike.congr_fun h v
  have hd := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) (x := a) hx
  rw [I.range_eq_univ, mfderivWithin_univ] at hd
  have hid : di.comp d = ContinuousLinearMap.id ℝ (CotE n) := hd
  change (canonical (n := n)).compContinuousLinearMap d = canonical
  calc
    _ = ((canonical (n := n)).compContinuousLinearMap di).compContinuousLinearMap d := by rw [hh]
    _ = _ := by rw [alt_comp, hid, alt_id]

private theorem contDiffAt_extDeriv_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ContinuousAlternatingMap ℝ E ℝ (Fin 1)} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (extDeriv f) x := by
  let A := alternatizeUncurryFinCLM ℝ E ℝ (n := 1)
  have hA : ContDiff ℝ ∞ (fun d : E →L[ℝ] ContinuousAlternatingMap ℝ E ℝ (Fin 1) ↦ A d) := by
    fun_prop
  change ContDiffAt ℝ ∞ ((fun d ↦ A d) ∘ fderiv ℝ f) x
  exact hA.contDiffAt.comp x (hf.fderiv_right (m := ∞) (by simp))

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
private theorem smooth_exact_pullback (g : CotE n → CotE n) (z : CotE n)
    (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (fun w ↦ (canonical (n := n)).compContinuousLinearMap (fderiv ℝ g w)) z ∧
    extDeriv (fun w ↦ (canonical (n := n)).compContinuousLinearMap (fderiv ℝ g w)) z = 0 := by
  let eta := fun w ↦ (tautologicalCLM (n := n) (g w)).compContinuousLinearMap (fderiv ℝ g w)
  let fstMap := ContinuousLinearMap.fst ℝ (BaseModel n) (BaseModel n →L[ℝ] ℝ)
  let toAlt : (CotE n →L[ℝ] ℝ) →L[ℝ] ContinuousAlternatingMap ℝ (CotE n) ℝ (Fin 1) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have hderiv : ContDiffAt ℝ ∞ (fun w ↦ fderiv ℝ g w) z :=
    hg.fderiv_right (by simp)
  have hfst : ContDiffAt ℝ ∞ (fun w ↦ fstMap.comp (fderiv ℝ g w)) z :=
    contDiffAt_const.clm_comp hderiv
  have heta : ContDiffAt ℝ ∞ eta z := by
    have ha := hg.snd.clm_comp hfst
    have hto : ContDiffAt ℝ ∞ toAlt ((g z).2.comp (fstMap.comp (fderiv ℝ g z))) :=
      (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := CotE n →L[ℝ] ℝ)
        (F := ContinuousAlternatingMap ℝ (CotE n) ℝ (Fin 1)) toAlt).contDiffAt
    convert hto.comp z ha using 2
    funext w
    ext v
    rfl
  have hEq : extDeriv eta =ᶠ[𝓝 z]
      (fun w ↦ (canonical (n := n)).compContinuousLinearMap (fderiv ℝ g w)) := by
    have htwo : (2 : WithTop ℕ∞) < (∞ : WithTop ℕ∞) := by
      exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2)
    filter_upwards [(hg.of_le htwo.le).eventually htwo.ne] with w hw
    have ht : DifferentiableAt ℝ (fun v : CotE n ↦ tautologicalCLM (n := n) v) (g w) :=
      (ContinuousLinearMap.differentiable (𝕜 := ℝ) (E := CotE n)
        (F := ContinuousAlternatingMap ℝ (CotE n) ℝ (Fin 1)) (tautologicalCLM (n := n))) (g w)
    change extDeriv (fun v ↦ (tautologicalCLM (n := n) (g v)).compContinuousLinearMap
      (fderiv ℝ g v)) w = _
    rw [extDeriv_pullback ht hw (by rw [minSmoothness_of_isRCLikeNormedField]),
      extDeriv_tautological]
  constructor
  · exact (contDiffAt_extDeriv_one heta).congr_of_eventuallyEq hEq.symm
  · rw [← hEq.extDeriv_eq]
    exact extDeriv_extDeriv_apply heta smoothness_two

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
private theorem canonical_compressed (c : CotangentBundle n M → CotangentBundle n M)
    (hc : ContMDiff (CotangentModel n) (CotangentModel n) ∞ c)
    (hd : ∀ x, Function.Bijective (mfderiv (CotangentModel n) (CotangentModel n) c x)) :
    IsSymplectic (CotangentModel n)
      (fun x ↦ (canonical (n := n)).compContinuousLinearMap
        (mfderiv (CotangentModel n) (CotangentModel n) c x)) := by
  let I := CotangentModel n
  let sigma : TwoForm (X := CotangentBundle n M) I :=
    fun x ↦ (canonical (n := n)).compContinuousLinearMap (mfderiv I I c x)
  change IsSymplectic I sigma
  constructor
  · intro a
    let e := extChartAt I a
    have local_exact (z : CotE n) (hz : z ∈ e.target) :
        ContDiffAt ℝ ∞ (formInChart I sigma a) z ∧
        extDeriv (formInChart I sigma a) z = 0 := by
      let y := c (e.symm z)
      let b := extChartAt I y
      let g : CotE n → CotE n := fun w ↦ b (c (e.symm w))
      have hi (w : CotE n) (hw : w ∈ e.target) : ContMDiffAt 𝓘(ℝ, CotE n) I ∞ e.symm w :=
        (contMDiffWithinAt_extChartAt_symm_target a hw).contMDiffAt
          ((isOpen_extChartAt_target (I := I) a).mem_nhds hw)
      have ho : ContMDiffAt I 𝓘(ℝ, CotE n) ∞ b y := contMDiffAt_extChartAt
      have hc' (w : CotE n) (hw : w ∈ e.target) :
          ContMDiffAt 𝓘(ℝ, CotE n) I ∞ (c ∘ e.symm) w := hc.contMDiffAt.comp w (hi w hw)
      have hg : ContDiffAt ℝ ∞ g z := (ho.comp z (hc' z hz)).contDiffAt
      have hnear : ∀ᶠ w in 𝓝 z, c (e.symm w) ∈ b.source :=
        (hc' z hz).continuousAt.eventually_mem
          ((isOpen_extChartAt_source (I := I) y).mem_nhds (mem_extChartAt_source (I := I) y))
      have hEq : formInChart I sigma a =ᶠ[𝓝 z]
          (fun w ↦ (canonical (n := n)).compContinuousLinearMap (fderiv ℝ g w)) := by
        filter_upwards [(isOpen_extChartAt_target (I := I) a).mem_nhds hz, hnear] with w hw hw'
        have hci := (hc' w hw).mdifferentiableAt (by simp)
        have hb := mdifferentiableAt_extChartAt (I := I) (x := y)
          (by simpa only [b, extChartAt_source] using hw')
        have he := (hi w hw).mdifferentiableAt (by simp)
        let d : CotE n →L[ℝ] CotE n := mfderiv 𝓘(ℝ, CotE n) I e.symm w
        let dc : CotE n →L[ℝ] CotE n := mfderiv I I c (e.symm w)
        let db : CotE n →L[ℝ] CotE n := mfderiv I 𝓘(ℝ, CotE n) b (c (e.symm w))
        have ht : fderiv ℝ g w = db.comp (dc.comp d) := by
          have h₁ := mfderiv_comp w hb hci
          have h₂ := mfderiv_comp w (hc.contMDiffAt.mdifferentiableAt (by simp)) he
          rw [mfderiv_eq_fderiv] at h₁
          change fderiv ℝ g w = db.comp _ at h₁
          change _ = dc.comp d at h₂
          rw [h₁, h₂]
        have hcan : (canonical (n := n)).compContinuousLinearMap db = canonical :=
          canonical_forward y (c (e.symm w)) hw'
        rw [ht, ← alt_comp, hcan, ← alt_comp]
        ext v
        rfl
      have h := smooth_exact_pullback g z hg
      exact ⟨h.1.congr_of_eventuallyEq hEq, hEq.extDeriv_eq.trans h.2⟩
    exact ⟨fun z hz ↦ (local_exact z hz).1.contDiffWithinAt,
      fun z hz ↦ (local_exact z hz).2⟩
  · intro x u hu
    apply (hd x).1
    rw [_root_.map_zero]
    apply (canonical_symplectic (n := n) (M := M)).2 (c x)
    intro v
    obtain ⟨w, rfl⟩ := (hd x).2 v
    let d : CotE n →L[ℝ] CotE n := mfderiv I I c x
    change (canonical (n := n)) ![d u, d w] = 0
    exact (alt_pair (canonical (n := n)) d (u : CotE n) (w : CotE n)).symm.trans (hu w)

private noncomputable def fiberScale (t : ℝ) (x : CotangentBundle n M) : CotangentBundle n M :=
  ⟨x.1, t • x.2⟩

private theorem cotChart_source (a x : CotangentBundle n M) :
    x ∈ (extChartAt (CotangentModel n) a).source ↔
      x.1 ∈ (extChartAt 𝓘(ℝ, BaseModel n) a.1).source := by
  rw [FiberBundle.extChartAt, PartialEquiv.trans_source]
  change x ∈ (trivializationAt (BaseModel n →L[ℝ] ℝ) (CotFiber n) a.1).source ∧
    (trivializationAt (BaseModel n →L[ℝ] ℝ) (CotFiber n) a.1 x).1 ∈
      (extChartAt 𝓘(ℝ, BaseModel n) a.1).source ∧ True ↔ _
  rw [Trivialization.mem_source]
  constructor
  · rintro ⟨hx, h, -⟩
    rwa [Trivialization.coe_fst' _ hx] at h
  · intro hx
    have h : x.1 ∈ (trivializationAt (BaseModel n →L[ℝ] ℝ) (CotFiber n) a.1).baseSet := by
      simpa only [hom_trivializationAt_baseSet, Bundle.Trivial.fiberBundle_trivializationAt',
        TangentBundle.trivializationAt_baseSet, Bundle.Trivial.trivialization_baseSet, inter_univ, extChartAt_source] using hx
    exact ⟨h, by rwa [Trivialization.coe_fst' _ h], trivial⟩

private theorem cotChart_scale (a x : CotangentBundle n M) (t : ℝ)
    (hx : x.1 ∈ (extChartAt 𝓘(ℝ, BaseModel n) a.1).source) :
    (extChartAt (CotangentModel n) a (fiberScale t x)).2 =
      t • (extChartAt (CotangentModel n) a x).2 := by
  have h : x.1 ∈ (chartAt (BaseModel n) a.1).source := by
    rwa [extChartAt_source] at hx
  rw [cotChart_snd a (fiberScale t x) h, cotChart_snd a x h]
  rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 750000 in
private theorem contMDiffAt_fiberScale (a : CotangentBundle n M → ℝ) (x : CotangentBundle n M)
    (ha : ContMDiffAt (CotangentModel n) 𝓘(ℝ, ℝ) ∞ a x) :
    ContMDiffAt (CotangentModel n) (CotangentModel n) ∞ (fun y ↦ fiberScale (a y) y) x := by
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨contMDiffAt_proj (IB := 𝓘(ℝ, BaseModel n)) (n := ∞) (CotFiber n), ?_⟩
  let e := extChartAt (CotangentModel n) x
  have hchart : ContMDiffAt (CotangentModel n) 𝓘(ℝ, CotE n) ∞ e x :=
    contMDiffAt_extChartAt
  have hsnd : ContMDiffAt (CotangentModel n) 𝓘(ℝ, BaseModel n →L[ℝ] ℝ) ∞
      (fun y ↦ (e y).2) x := by
    let sndMap : CotE n →L[ℝ] (BaseModel n →L[ℝ] ℝ) := ContinuousLinearMap.snd ℝ _ _
    have hs : ContMDiffAt 𝓘(ℝ, CotE n) 𝓘(ℝ, BaseModel n →L[ℝ] ℝ) ∞ sndMap (e x) :=
      sndMap.contMDiffAt
    exact hs.comp x hchart
  have h := ha.smul hsnd
  apply h.congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source (I := CotangentModel n) x).mem_nhds
    (mem_extChartAt_source (I := CotangentModel n) x)] with y hy
  exact cotChart_scale x y (a y) ((cotChart_source x y).mp hy)

-- Average the squared fiber norms using a partition subordinate to bounded base charts.
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1300000 in
private theorem quadratic_cover [T2Space M] [CompactSpace M] :
    ∃ (q : CotangentBundle n M → ℝ),
      ContMDiff (CotangentModel n) 𝓘(ℝ, ℝ) ∞ q ∧
      (∀ x, 0 ≤ q x) ∧
      (∀ t x, q (fiberScale t x) = t ^ 2 * q x) ∧
      ∃ (t : Finset M) (a : t → CotangentBundle n M) (R : t → ℝ),
        ∀ x, q x < 1 → ∃ i, x ∈ (extChartAt (CotangentModel n) (a i)).source ∧
          ‖extChartAt (CotangentModel n) (a i) x‖ < R i := by
  classical
  let I := 𝓘(ℝ, BaseModel n)
  let J := CotangentModel n
  let U (m : M) := (extChartAt I m).source ∩
    (extChartAt I m) ⁻¹' Metric.ball (extChartAt I m m) 1
  have ho (m : M) : IsOpen (U m) :=
    (continuousOn_extChartAt (I := I) m).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := I) m) Metric.isOpen_ball
  have hU : (univ : Set M) ⊆ ⋃ m, U m := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_extChartAt_source (I := I) x,
      Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U ho hU
  have ht' : (univ : Set M) ⊆ ⋃ i : t, U i := by
    intro x hx
    obtain ⟨m, hm⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hm', hmx⟩ := mem_iUnion.mp hm
    exact mem_iUnion.mpr ⟨⟨m, hm'⟩, hmx⟩
  obtain ⟨rho, hrho⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i : t ↦ U i) (fun i ↦ ho i) ht'
  let a : t → CotangentBundle n M := fun i ↦ ⟨i, 0⟩
  let r (i : t) (x : CotangentBundle n M) :=
    ‖(extChartAt J (a i) x).2‖ ^ 2
  let q (x : CotangentBundle n M) := ∑ i : t, rho i x.1 * r i x
  have hproj : ContMDiff J I ∞ (fun x : CotangentBundle n M ↦ x.1) :=
    contMDiff_proj (IB := I) (n := ∞) (CotFiber n)
  have hsub (i : t) (x : CotangentBundle n M) (h : rho i x.1 ≠ 0) : x.1 ∈ U i :=
    hrho i (subset_tsupport _ h)
  refine ⟨q, ?_, ?_, ?_, t, a, fun i ↦ ‖extChartAt I (i : M) (i : M)‖ + 2, ?_⟩
  · intro x
    apply ContMDiffAt.sum
    intro i _
    by_cases hi : x.1 ∈ tsupport (rho i)
    · have hxs : x ∈ (extChartAt J (a i)).source :=
        (cotChart_source (a i) x).mpr (hrho i hi).1
      have hchart : ContMDiffAt J 𝓘(ℝ, CotE n) ∞ (extChartAt J (a i)) x :=
        contMDiffAt_extChartAt' (I := J) (x := a i) (n := ∞)
          (by simpa only [J, extChartAt_source] using hxs)
      let sndMap : CotE n →L[ℝ] (BaseModel n →L[ℝ] ℝ) := ContinuousLinearMap.snd ℝ _ _
      have hs : ContMDiffAt 𝓘(ℝ, CotE n) 𝓘(ℝ, BaseModel n →L[ℝ] ℝ) ∞
          sndMap (extChartAt J (a i) x) := sndMap.contMDiffAt
      have hsd := hs.comp x hchart
      let e : (BaseModel n →L[ℝ] ℝ) ≃ₗᵢ[ℝ] BaseModel n :=
        (InnerProductSpace.toDual ℝ (BaseModel n)).symm
      have he : ContMDiffAt J 𝓘(ℝ, BaseModel n) ∞
          (fun y ↦ e (extChartAt J (a i) y).2) x :=
        e.toContinuousLinearEquiv.toContinuousLinearMap.contMDiffAt.comp x hsd
      have hh := (contDiff_norm_sq (𝕜 := ℝ) (E := BaseModel n)).contDiffAt.contMDiffAt.comp x he
      have hr : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (r i) x := by
        simpa only [Function.comp_def, r, LinearIsometryEquiv.norm_map] using hh
      exact ((rho i).contMDiff.contMDiffAt.comp x hproj.contMDiffAt).mul hr
    · have hnear : ∀ᶠ y : CotangentBundle n M in 𝓝 x, y.1 ∉ tsupport (rho i) :=
        hproj.continuous.continuousAt.eventually_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hi)
      apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hnear] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  · intro x
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (rho.nonneg i x.1) (sq_nonneg _)
  · intro k x
    change (∑ i : t, rho i x.1 * r i (fiberScale k x)) = k ^ 2 * ∑ i : t, rho i x.1 * r i x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : rho i x.1 = 0
    · simp [hi]
    · have hh : (extChartAt J (a i) (fiberScale k x)).2 =
          k • (extChartAt J (a i) x).2 := cotChart_scale (a i) x k (hsub i x hi).1
      simp only [r, hh, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
  · intro x hx
    have hw : ∑ i : t, rho i x.1 = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using rho.sum_eq_one (mem_univ x.1)
    have h : ∃ i : t, rho i x.1 ≠ 0 ∧ r i x < 1 := by
      by_contra! h
      apply not_le_of_gt hx
      change 1 ≤ ∑ i : t, rho i x.1 * r i x
      rw [← hw]
      exact Finset.sum_le_sum fun i _ ↦ by
        by_cases hi : rho i x.1 = 0
        · simp [hi]
        · exact le_mul_of_one_le_right (rho.nonneg i x.1) (h i hi)
    obtain ⟨i, hi, hri⟩ := h
    have hs := hsub i x hi
    refine ⟨i, (cotChart_source (a i) x).mpr hs.1, ?_⟩
    rw [Prod.norm_def, max_lt_iff]
    constructor
    · rw [cotChart_fst]
      have hnorm := Metric.mem_ball.mp hs.2
      rw [dist_eq_norm] at hnorm
      have hlo := norm_sub_norm_le (extChartAt I (i : M) x.1) (extChartAt I (i : M) (i : M))
      change ‖extChartAt I (i : M) x.1‖ < _
      linarith
    · change ‖(extChartAt J (a i) x).2‖ ^ 2 < 1 at hri
      have hlt : ‖(extChartAt J (a i) x).2‖ < 1 := by nlinarith
      linarith [norm_nonneg (extChartAt I (i : M) (i : M))]

-- Radial compression maps the entire bundle into the sublevel q < 1.
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1300000 in
private theorem compress [T2Space M] [CompactSpace M] :
    ∃ c : CotangentBundle n M → CotangentBundle n M,
      ContMDiff (CotangentModel n) (CotangentModel n) ∞ c ∧ Function.Injective c ∧
      (∀ x, Function.Bijective (mfderiv (CotangentModel n) (CotangentModel n) c x)) ∧
      ∃ (t : Finset M) (a : t → CotangentBundle n M) (R : t → ℝ),
        ∀ x, ∃ i, c x ∈ (extChartAt (CotangentModel n) (a i)).source ∧
          ‖extChartAt (CotangentModel n) (a i) (c x)‖ < R i := by
  obtain ⟨q, hq, hq₀, hscale, t, a, R, hcover⟩ := quadratic_cover (n := n) (M := M)
  let J := CotangentModel n
  let c (x : CotangentBundle n M) := fiberScale (√(1 + q x))⁻¹ x
  let inv (y : CotangentBundle n M) := fiberScale (√(1 - q y))⁻¹ y
  have hc : ContMDiff J J ∞ c := by
    intro x
    apply contMDiffAt_fiberScale
    have hpos : 0 < 1 + q x := by linarith [hq₀ x]
    have h₁ : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun y ↦ 1 + q y) x :=
      contMDiffAt_const.add hq.contMDiffAt
    exact ((Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp x h₁).inv₀
      (Real.sqrt_pos_of_pos hpos).ne'
  have hratio (x : CotangentBundle n M) : q (c x) = q x / (1 + q x) := by
    dsimp [c]
    rw [hscale, inv_pow, Real.sq_sqrt (by linarith [hq₀ x])]
    rw [div_eq_mul_inv, mul_comm]
  have hlt (x : CotangentBundle n M) : q (c x) < 1 := by
    rw [hratio, div_lt_one (by linarith [hq₀ x])]
    linarith
  have hi (x : CotangentBundle n M) : ContMDiffAt J J ∞ inv (c x) := by
    apply contMDiffAt_fiberScale
    have hp : 0 < 1 - q (c x) := sub_pos.mpr (hlt x)
    have h₁ : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun y ↦ 1 - q y) (c x) :=
      contMDiffAt_const.sub hq.contMDiffAt
    exact ((Real.contDiffAt_sqrt hp.ne').contMDiffAt.comp (c x) h₁).inv₀
      (Real.sqrt_pos_of_pos hp).ne'
  have hleft : Function.LeftInverse inv c := by
    intro x
    have hp : 0 < 1 + q x := by linarith [hq₀ x]
    have hm : 0 < 1 - q (c x) := sub_pos.mpr (hlt x)
    have hmul : (1 - q (c x)) * (1 + q x) = 1 := by
      rw [hratio]
      field_simp
      ring
    have hs : √(1 - q (c x)) * √(1 + q x) = 1 := by
      rw [← Real.sqrt_mul hm.le, hmul, Real.sqrt_one]
    have hfactor : (√(1 - q (c x)))⁻¹ * (√(1 + q x))⁻¹ = 1 := by
      rw [← mul_inv, hs, inv_one]
    have hmul' (r s : ℝ) (y : CotangentBundle n M) :
        fiberScale r (fiberScale s y) = fiberScale (r * s) y := by
      rcases y with ⟨m, p⟩
      exact congrArg (TotalSpace.mk m) (mul_smul r s p).symm
    change fiberScale (√(1 - q (c x)))⁻¹ (fiberScale (√(1 + q x))⁻¹ x) = x
    rw [hmul', hfactor]
    rcases x with ⟨m, p⟩
    exact congrArg (TotalSpace.mk m) (one_smul ℝ p)
  refine ⟨c, hc, hleft.injective, ?_, t, a, R, fun x ↦ hcover (c x) (hlt x)⟩
  intro x
  let d : CotE n →L[ℝ] CotE n := mfderiv J J c x
  let di : CotE n →L[ℝ] CotE n := mfderiv J J inv (c x)
  have h := mfderiv_comp x ((hi x).mdifferentiableAt (by simp))
    (hc.contMDiffAt.mdifferentiableAt (by simp))
  have hcomp : inv ∘ c = id := funext hleft
  rw [hcomp, mfderiv_id] at h
  have hd : di.comp d = ContinuousLinearMap.id ℝ (CotE n) := h.symm
  have hdinj : Function.Injective d := Function.LeftInverse.injective
    (fun v ↦ DFunLike.congr_fun hd v)
  exact ⟨hdinj, LinearMap.surjective_of_injective (f := d.toLinearMap) hdinj⟩

-- Bound the volume of the domain by summing the volumes of its chart images.
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1100000 in
private theorem bounded_chart_volume {ι : Type*} [Fintype ι]
    (a : ι → CotangentBundle n M) (R : ι → ℝ)
    (B : Set (BallModel n)) (hB : IsOpen B)
    (f : BallModel n → CotangentBundle n M)
    (hf : ContMDiffOn 𝓘(ℝ, BallModel n) (CotangentModel n) ∞ f B)
    (hi : InjOn f B)
    (hp : ∀ z ∈ B, ∀ u v : BallModel n,
      let d : BallModel n →L[ℝ] CotE n :=
        mfderiv 𝓘(ℝ, BallModel n) (CotangentModel n) f z
      (canonical (n := n)) ![d u, d v] = standardPairing u v)
    (hcover : ∀ z ∈ B, ∃ i, f z ∈ (extChartAt (CotangentModel n) (a i)).source ∧
      ‖extChartAt (CotangentModel n) (a i) (f z)‖ < R i) :
    volume B ≤ ∑ i, volume (Metric.ball (0 : BallModel n)
      (‖(ballCotangentEquiv n).symm.toContinuousLinearMap‖ * R i + 1)) := by
  let I := 𝓘(ℝ, BallModel n)
  let J := CotangentModel n
  let e := ballCotangentEquiv n
  let b i := extChartAt J (a i)
  let k (i : ι) (z : BallModel n) := b i (f z)
  let g (i : ι) (z : BallModel n) := e.symm (k i z)
  let s (i : ι) := {z ∈ B | f z ∈ (b i).source ∧ ‖k i z‖ < R i}
  have hfat (z : BallModel n) (hz : z ∈ B) : ContMDiffAt I J ∞ f z :=
    (hf z hz).contMDiffAt (hB.mem_nhds hz)
  have hchart (i : ι) (z : BallModel n) (hz : z ∈ s i) :
      ContMDiffAt J 𝓘(ℝ, CotE n) ∞ (b i) (f z) :=
    contMDiffAt_extChartAt' (I := J) (x := a i)
      (by simpa only [J, b, extChartAt_source] using hz.2.1)
  have hkat (i : ι) (z : BallModel n) (hz : z ∈ s i) : ContDiffAt ℝ ∞ (k i) z :=
    ((hchart i z hz).comp z (hfat z hz.1)).contDiffAt
  have hgs (i : ι) (z : BallModel n) (hz : z ∈ s i) : DifferentiableAt ℝ (g i) z :=
    e.symm.differentiableAt.comp z ((hkat i z hz).differentiableAt (by simp))
  have hso (i : ι) : IsOpen (s i) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hh : ∀ᶠ w in 𝓝 z, f w ∈ (b i).source :=
      (hfat z hz.1).continuousAt.eventually_mem
        ((isOpen_extChartAt_source (I := J) (a i)).mem_nhds hz.2.1)
    have hn : ∀ᶠ w in 𝓝 z, ‖k i w‖ < R i :=
      (hkat i z hz).continuousAt.norm.eventually_lt continuousAt_const hz.2.2
    filter_upwards [hB.mem_nhds hz.1, hh, hn] with w hw hw' hw''
    exact ⟨hw, hw', hw''⟩
  have hscover : B ⊆ ⋃ i, s i := by
    intro z hz
    obtain ⟨i, h₁, h₂⟩ := hcover z hz
    exact mem_iUnion.mpr ⟨i, hz, h₁, h₂⟩
  have hvol (i : ι) : volume (s i) = volume (g i '' s i) := by
    apply chart_image_volume (s i) (hso i).measurableSet (g i) (hgs i)
    · intro z hz w hw hzw
      apply hi hz.1 hw.1
      apply (b i).injOn hz.2.1 hw.2.1
      exact e.symm.injective hzw
    · intro z hz u v
      let df : BallModel n →L[ℝ] CotE n := mfderiv I J f z
      let db : CotE n →L[ℝ] CotE n := mfderiv J 𝓘(ℝ, CotE n) (b i) (f z)
      have hd : fderiv ℝ (k i) z = db.comp df := by
        rw [← mfderiv_eq_fderiv]
        exact mfderiv_comp z ((hchart i z hz).mdifferentiableAt (by simp))
          ((hfat z hz.1).mdifferentiableAt (by simp))
      have hdg : fderiv ℝ (g i) z = e.symm.toContinuousLinearMap.comp (db.comp df) := by
        have h := ((e.symm.toContinuousLinearMap.hasFDerivAt).comp z
          ((hkat i z hz).differentiableAt (by simp)).hasFDerivAt).fderiv
        rw [hd] at h
        exact h
      have hcan : (canonical (n := n)).compContinuousLinearMap db = canonical :=
        canonical_forward (a i) (f z) hz.2.1
      rw [hdg]
      calc
        _ = (canonical (n := n)) ![db (df u), db (df v)] := by
          rw [← ballCotangent_pairing]
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            ContinuousLinearEquiv.apply_symm_apply, e]
        _ = (canonical (n := n)) ![df u, df v] := by
          have ht := DFunLike.congr_fun hcan ![df u, df v]
          rwa [alt_pair] at ht
        _ = _ := hp z hz.1 u v
  calc
    _ ≤ volume (⋃ i, s i) := measure_mono hscover
    _ ≤ ∑ i, volume (s i) := measure_iUnion_fintype_le volume s
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [hvol]
      apply measure_mono
      rintro w ⟨z, hz, rfl⟩
      rw [Metric.mem_ball, dist_zero_right]
      have h := e.symm.toContinuousLinearMap.le_opNorm_of_le hz.2.2.le
      exact lt_of_le_of_lt h (lt_add_one _)

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1200000 in
private theorem finite_width_of_compression
    (c : CotangentBundle n M → CotangentBundle n M)
    (hc : ContMDiff (CotangentModel n) (CotangentModel n) ∞ c)
    (hi : Function.Injective c)
    (t : Finset M) (a : t → CotangentBundle n M) (R : t → ℝ)
    (hcover : ∀ x, ∃ i, c x ∈ (extChartAt (CotangentModel n) (a i)).source ∧
      ‖extChartAt (CotangentModel n) (a i) (c x)‖ < R i)
    (hn : 0 < n) :
    BddAbove {v : ℝ | ∃ r > 0, v = Real.pi * r ^ 2 ∧ AdmitsSymplecticBall
      (n := n) (M := M) (fun x ↦ (canonical (n := n)).compContinuousLinearMap
        (mfderiv (CotangentModel n) (CotangentModel n) c x)) r} := by
  let L : ℝ≥0∞ := ∑ i : t, volume (Metric.ball (0 : BallModel n)
    (‖(ballCotangentEquiv n).symm.toContinuousLinearMap‖ * R i + 1))
  have hL : L < ⊤ := by
    apply ENNReal.sum_lt_top.mpr
    intro i _
    exact measure_ball_lt_top
  refine ⟨max 1 (L.toReal * (n.factorial : ℝ)), ?_⟩
  rintro _ ⟨r, hr, rfl, f, hf, he, hp⟩
  let B := Metric.ball (0 : BallModel n) r
  let I := 𝓘(ℝ, BallModel n)
  let J := CotangentModel n
  have hh : ContMDiffOn I J ∞ (c ∘ f) B := hc.comp_contMDiffOn hf
  have hinj : InjOn (c ∘ f) B := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (he.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (hi hxy))
  apply radius_bound hn L hL r hr
  apply bounded_chart_volume a R B Metric.isOpen_ball (c ∘ f) hh hinj
  · intro z hz u v
    let df : BallModel n →L[ℝ] CotE n := mfderiv I J f z
    let dc : CotE n →L[ℝ] CotE n := mfderiv J J c (f z)
    have hfat : ContMDiffAt I J ∞ f z :=
      (hf z hz).contMDiffAt (Metric.isOpen_ball.mem_nhds hz)
    have hd : (mfderiv I J (c ∘ f) z : BallModel n →L[ℝ] CotE n) = dc.comp df :=
      mfderiv_comp z (hc.contMDiffAt.mdifferentiableAt (by simp)) (hfat.mdifferentiableAt (by simp))
    change (canonical (n := n)) ![(mfderiv I J (c ∘ f) z : BallModel n →L[ℝ] CotE n) u,
      (mfderiv I J (c ∘ f) z : BallModel n →L[ℝ] CotE n) v] = _
    rw [hd]
    have ht : ((canonical (n := n)).compContinuousLinearMap dc) ![df u, df v] =
        standardPairing u v := hp z hz u v
    rw [alt_pair] at ht
    exact ht
  · exact fun z _ ↦ hcover (f z)

end Cotangent

theorem OMA.solution : type_of% @OMA.S_mo_153972.main := by
  intro n hn M _ _ _ _ _ _
  obtain ⟨c, hc, hi, hd, t, a, R, hcover⟩ := compress (n := n) (M := M)
  exact ⟨_, canonical_compressed c hc hd, finite_width_of_compression c hc hi t a R hcover hn⟩
