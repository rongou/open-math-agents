import OMAStatements.S_mo_442432

/- Crux (moving-frame ODE). For every finite-dimensional real normed space E,
every n : ℕ and s : ℝ, all L : ℝ → (E →L[ℝ] E), a : ℝ → E, and
F, F' : Fin n → ℝ → E, assume L and each F' i are continuous at s,
and the F i s are linearly independent. Assume that for all t sufficiently near s,
the derivative of a at t is L t (a t), and for each i the derivative of F i at t
is F' i t with F' i t - L t (F i t) in the span of all F j t.
Then for all t sufficiently near s, a t belongs to the span of all F i t
if and only if a s belongs to the span of all F i s. -/

open scoped Manifold ContDiff Topology NNReal
open Set Filter ContinuousLinearMap

open OMA.S_mo_442432

namespace OMA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem propagate {J : Set ℝ} (hJ : IsOpen J) (hc : IsPreconnected J)
    {P : ℝ → Prop} (hl : ∀ s ∈ J, ∀ᶠ t in 𝓝 s, P t ↔ P s)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hp : P a) : P b := by
  let S : Set ℝ := {s ∈ J | P s}
  let T : Set ℝ := {s ∈ J | ¬ P s}
  have hS : IsOpen S := isOpen_iff_mem_nhds.mpr (fun s hs => by
    filter_upwards [hJ.mem_nhds hs.1, hl s hs.1] with t ht he
    exact ⟨ht, he.mpr hs.2⟩)
  have hT : IsOpen T := isOpen_iff_mem_nhds.mpr (fun s hs => by
    filter_upwards [hJ.mem_nhds hs.1, hl s hs.1] with t ht he
    exact ⟨ht, fun ht' => hs.2 (he.mp ht')⟩)
  apply (hc.subset_left_of_subset_union hS hT ?_ ?_ ⟨a, ha, ⟨ha, hp⟩⟩ hb).2
  · exact disjoint_left.mpr (fun _ hs ht => ht.2 hs.2)
  · intro t ht
    by_cases h : P t
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr ⟨ht, h⟩

private theorem zero_ode {L : ℝ → E →L[ℝ] E} {u : ℝ → E} {s : ℝ}
    (hL : ContinuousAt L s) (hu : ∀ᶠ t in 𝓝 s, HasDerivAt u (L t (u t)) t) :
    ∀ᶠ t in 𝓝 s, u t = 0 ↔ u s = 0 := by
  have hbound : ∀ᶠ t in 𝓝 s, ‖L t‖ < ‖L s‖ + 1 :=
    hL.norm.eventually (gt_mem_nhds (lt_add_one _))
  let K : ℝ≥0 := ⟨‖L s‖ + 1, by positivity⟩
  have hl : ∀ᶠ t in 𝓝 s, LipschitzOnWith K (L t) (univ : Set E) := by
    filter_upwards [hbound] with t ht
    exact ((show LipschitzWith ‖L t‖₊ (L t) from (L t).lipschitz).weaken (show ‖L t‖₊ ≤ K from le_of_lt ht)).lipschitzOnWith
  by_cases hs : u s = 0
  · have h := ODE_solution_unique_of_eventually (s := fun _ => univ) (g := fun _ => 0) hl
        (hu.mono (fun t ht => ⟨ht, mem_univ _⟩))
        (Eventually.of_forall (fun t => ⟨by simpa using (hasDerivAt_const t (0 : E)), mem_univ _⟩))
        hs
    exact h.mono (fun t ht => iff_of_true ht hs)
  · have hn := ((mem_of_mem_nhds hu).continuousAt).eventually (compl_singleton_mem_nhds_iff.mpr hs)
    exact hn.mono (fun t ht => iff_of_false ht hs)

-- Differentiate the spatial derivative by commuting the two directions of differentiation.
private theorem variational {G : ℝ × E → E} {X : E → E} {s : ℝ} {z : E}
    (hG : ContDiffAt ℝ 2 G (s,z)) (hX : DifferentiableAt ℝ X (G (s,z)))
    (hEq : ∀ᶠ p in 𝓝 (s,z), HasDerivAt (fun t => G (t,p.2)) (X (G p)) p.1)
    (v : E) :
    HasDerivAt (fun t => fderiv ℝ (fun y => G (t,y)) z v)
      (fderiv ℝ X (G (s,z)) (fderiv ℝ (fun y => G (s,y)) z v)) s := by
  let e : ℝ × E := (1,0)
  let w : ℝ × E := (0,v)
  have hn : ∀ᶠ p in 𝓝 (s,z), ContDiffAt ℝ 2 G p :=
    hG.eventually (by norm_num)
  have ht (p : ℝ × E) (hp : DifferentiableAt ℝ G p) :
      HasDerivAt (fun t => G (t,p.2)) (fderiv ℝ G p e) p.1 := by
    have ha : HasDerivAt (fun t : ℝ => (t,p.2)) e p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact hp.hasFDerivAt.comp_hasDerivAt p.1 ha
  have hsp (p : ℝ × E) (hp : DifferentiableAt ℝ G p) :
      fderiv ℝ (fun y => G (p.1,y)) p.2 v = fderiv ℝ G p w := by
    have ha : HasFDerivAt (fun y : E => (p.1,y)) (ContinuousLinearMap.inr ℝ ℝ E) p.2 :=
      hasFDerivAt_prodMk_right p.1 p.2
    exact congrArg (fun A : E →L[ℝ] E => A v) (hp.hasFDerivAt.comp p.2 ha).fderiv
  have hXG : (fun p => fderiv ℝ G p e) =ᶠ[𝓝 (s,z)] X ∘ G := by
    filter_upwards [hn, hEq] with p hp hq
    exact (ht p (hp.differentiableAt two_ne_zero)).unique hq
  have hd := ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have he := (ContinuousLinearMap.apply ℝ E e).hasFDerivAt.comp (s,z) hd
  have hx := hX.hasFDerivAt.comp (s,z) (hG.differentiableAt two_ne_zero).hasFDerivAt
  have hid := congrArg (fun A : ℝ × E →L[ℝ] E => A w) (he.congr_of_eventuallyEq hXG.symm).fderiv
  rw [hx.fderiv] at hid
  have hew := (hG.isSymmSndFDerivAt (by simp)).eq e w
  have ha : HasDerivAt (fun t : ℝ => (t,z)) e s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
  have hv := ((ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp (s,z) hd).comp_hasDerivAt s ha
  have hh : (fun t => fderiv ℝ (fun y => G (t,y)) z v) =ᶠ[𝓝 s]
      (fun t => fderiv ℝ G (t,z) w) := by
    filter_upwards [(ha.continuousAt.tendsto.eventually hn)] with t hp
    exact hsp (t,z) (hp.differentiableAt two_ne_zero)
  apply (hv.congr_of_eventuallyEq hh).congr_deriv
  change fderiv ℝ (fderiv ℝ G) (s,z) e w = _
  rw [hew]
  change fderiv ℝ X (G (s,z)) (fderiv ℝ G (s,z) w) =
    fderiv ℝ (fderiv ℝ G) (s,z) w e at hid
  rw [← hid, hsp (s,z) (hG.differentiableAt two_ne_zero)]


private theorem moving_frame [FiniteDimensional ℝ E] {n : ℕ}
    {s : ℝ} {L : ℝ → E →L[ℝ] E} {a : ℝ → E}
    {F F' : Fin n → ℝ → E}
    (hL : ContinuousAt L s)
    (ha : ∀ᶠ t in 𝓝 s, HasDerivAt a (L t (a t)) t)
    (hF : ∀ᶠ t in 𝓝 s, ∀ i, HasDerivAt (F i) (F' i t) t)
    (hF' : ∀ i, ContinuousAt (F' i) s)
    (hli : LinearIndependent ℝ (fun i => F i s))
    (hbr : ∀ᶠ t in 𝓝 s, ∀ i, F' i t - L t (F i t) ∈ Submodule.span ℝ (range (fun j => F j t))) :
    ∀ᶠ t in 𝓝 s, a t ∈ Submodule.span ℝ (range (fun i => F i t)) ↔
      a s ∈ Submodule.span ℝ (range (fun i => F i s)) := by
  classical
  let S := Submodule.span ℝ (range (fun i => F i s))
  obtain ⟨T, hST⟩ := S.exists_isCompl
  let P : E →L[ℝ] E := (T.projection S hST.symm).toContinuousLinearMap
  have hP (x : E) : P x = 0 ↔ x ∈ S := T.projection_apply_eq_zero_iff hST.symm
  have hm (x : E) : x - P x ∈ S := T.sub_projection_mem hST.symm x
  let b := Module.Basis.span hli
  let c (i : Fin n) : E →L[ℝ] ℝ :=
    ((b.coord i).comp (S.projectionOnto T hST)).toContinuousLinearMap
  have hc (i j : Fin n) : c i (F j s) = if i = j then 1 else 0 := by
    have hj : (b j : E) = F j s := Module.Basis.coe_span_apply hli j
    rw [← hj]
    change b.coord i (S.projectionOnto T hST (b j : E)) = _
    rw [Submodule.projectionOnto_apply_left]
    simp [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
  -- Extend the moving basis to an operator on the ambient space.
  let R (t : ℝ) : E →L[ℝ] E :=
    1 + ∑ i, (c i).smulRight (F i t - F i s)
  let D (t : ℝ) : E →L[ℝ] E := ∑ i, (c i).smulRight (F' i t)
  have hR (t : ℝ) (j : Fin n) : R t (F j s) = F j t := by
    simp [R, hc]
  have hD (t : ℝ) (j : Fin n) : D t (F j s) = F' j t := by
    simp [D, hc]
  have hRs : R s = 1 := by simp [R]
  have hRD : ∀ᶠ t in 𝓝 s, HasDerivAt R (D t) t := by
    filter_upwards [hF] with t ht
    have hs : HasDerivAt (fun t => ∑ i, (c i).smulRight (F i t - F i s)) (D t) t := by
      apply HasDerivAt.fun_sum
      intro i _
      exact ((smulRightL ℝ E E (c i)).hasFDerivAt.comp_hasDerivAt t ((ht i).sub_const _))
    show HasDerivAt (fun r => (1 : E →L[ℝ] E) + ∑ i, (c i).smulRight (F i r - F i s)) (D t) t
    exact hs.const_add 1
  have hDc : ContinuousAt D s := by
    exact tendsto_finsetSum Finset.univ fun i _ =>
      (smulRightL ℝ E E (c i)).continuous.continuousAt.comp (hF' i)
  have hus : IsUnit (R s) := by rw [hRs]; exact isUnit_one
  have hu : ∀ᶠ t in 𝓝 s, IsUnit (R t) :=
    (mem_of_mem_nhds hRD).continuousAt.eventually
      (Units.isOpen.mem_nhds hus)
  let B (t : ℝ) : E →L[ℝ] E := Ring.inverse (R t)
  have hBinv (t : ℝ) (ht : IsUnit (R t)) (x : E) : B t (R t x) = x :=
    congrArg (fun Q : E →L[ℝ] E => Q x) (Ring.inverse_mul_cancel (R t) ht)
  have hRinv (t : ℝ) (ht : IsUnit (R t)) (x : E) : R t (B t x) = x :=
    congrArg (fun Q : E →L[ℝ] E => Q x) (Ring.mul_inverse_cancel (R t) ht)
  have hBd (t : ℝ) (ht : IsUnit (R t)) (hd : DifferentiableAt ℝ R t) :
      DifferentiableAt ℝ B t :=
    (differentiableAt_inverse (𝕜 := ℝ) ht).comp t hd
  let z (t : ℝ) := B t (a t)
  let C (t : ℝ) : E →L[ℝ] E := P.comp ((B t).comp ((L t).comp (R t) - D t))
  have hCc : ContinuousAt C s := by
    have hr := (mem_of_mem_nhds hRD).continuousAt
    have hb := (hBd s hus (mem_of_mem_nhds hRD).differentiableAt).continuousAt
    dsimp [C]
    fun_prop
  have hmap (t : ℝ) : S.map (R t).toLinearMap = Submodule.span ℝ (range (fun i => F i t)) := by
    rw [show S = Submodule.span ℝ (range (fun i => F i s)) from rfl, Submodule.map_span, ← range_comp]
    change Submodule.span ℝ (range (fun i => R t (F i s))) = _
    rw [show (fun i => R t (F i s)) = (fun i => F i t) from funext (hR t)]
  have hmem (t : ℝ) (ht : IsUnit (R t)) (x : E) :
      B t x ∈ S ↔ x ∈ Submodule.span ℝ (range (fun i => F i t)) := by
    rw [← hmap]
    constructor
    · intro hx
      exact ⟨B t x, hx, hRinv t ht x⟩
    · rintro ⟨y, hy, rfl⟩
      rw [show B t ((R t).toLinearMap y) = y from hBinv t ht y]
      exact hy
  -- The projection transverse to the initial span solves a homogeneous linear ODE.
  have hsol : ∀ᶠ t in 𝓝 s, HasDerivAt (fun t => P (z t)) (C t (P (z t))) t := by
    filter_upwards [hu, hRD, ha, hbr, eventually_eventually_nhds.mpr hu] with t ht hrt hat hbt htu
    have hza : (fun r => R r (z r)) =ᶠ[𝓝 t] a :=
      htu.mono (fun r hr => hRinv r hr (a r))
    have hz : DifferentiableAt ℝ z t :=
      (hBd t ht hrt.differentiableAt).clm_apply hat.differentiableAt
    have he := ((hrt.clm_apply hz.hasDerivAt).congr_of_eventuallyEq hza.symm).unique hat
    have he' : R t (deriv z t) = L t (a t) - D t (z t) := eq_sub_of_add_eq' he
    have hz' : deriv z t = B t (L t (R t (z t)) - D t (z t)) := by
      rw [hRinv t ht, ← he', hBinv t ht]
    have hzero : ∀ x ∈ S, C t x = 0 := by
      change S ≤ LinearMap.ker (C t).toLinearMap
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change P (B t (L t (R t (F i s)) - D t (F i s))) = 0
      rw [hR, hD, hP, hmem t ht, ← neg_sub]
      exact Submodule.neg_mem _ (hbt i)
    have hf : C t (P (z t)) = C t (z t) := by
      have hh := hzero _ (hm (z t))
      rwa [map_sub, sub_eq_zero, eq_comm] at hh
    rw [hf]
    exact (P.hasFDerivAt.comp_hasDerivAt t hz.hasDerivAt).congr_deriv (congrArg P hz')
  filter_upwards [zero_ode hCc hsol, hu] with t ht htu
  simpa only [hP, z, hmem t htu, hmem s hus] using ht

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

-- The bracket hypothesis applies to sections extended by a bump function.
private theorem global_frame [FiniteDimensional ℝ E] [T2Space M]
    {H : (x : M) → Submodule ℝ (TangentSpace 𝓘(ℝ,E) x)}
    {n : ℕ} {W : Set M} {p : M} (hW : IsOpen W) (hp : p ∈ W)
    {F : Fin n → (y : M) → TangentSpace 𝓘(ℝ,E) y}
    (hF : ∀ i, ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞
      (fun y => (⟨y, F i y⟩ : TangentBundle 𝓘(ℝ,E) M)) W)
    (hspan : ∀ y ∈ W, LinearIndependent ℝ (fun i => F i y) ∧
      Submodule.span ℝ (range (fun i => F i y)) = H y) :
    ∃ V : Fin n → (y : M) → TangentSpace 𝓘(ℝ,E) y,
      (∀ i, IsSmoothSection H (V i)) ∧
      ∀ᶠ y in 𝓝 p, LinearIndependent ℝ (fun i => V i y) ∧
        Submodule.span ℝ (range (fun i => V i y)) = H y := by
  have : HasContDiffBump E := inferInstance
  obtain ⟨b, _, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ,E)) p).mem_iff.mp
    (hW.mem_nhds hp)
  let V (i : Fin n) (y : M) := b y • F i y
  refine ⟨V, fun i => ⟨b.contMDiff.contMDiffOn.smul_section_of_tsupport hW hb (hF i), ?_⟩, ?_⟩
  · intro y
    by_cases hy : y ∈ W
    · apply (H y).smul_mem
      rw [← (hspan y hy).2]
      exact Submodule.subset_span (mem_range_self i)
    · have hz : b y = 0 := image_eq_zero_of_notMem_tsupport (fun hz => hy (hb hz))
      simp [V, hz]
  · filter_upwards [hW.mem_nhds hp, b.eventuallyEq_one] with y hy hb'
    have he : (fun i => V i y) = fun i => F i y := by
      funext i
      change b y • F i y = F i y
      rw [show b y = 1 from hb', one_smul]
    rw [he]
    exact hspan y hy

private noncomputable def chartField (p : M) (V : (y : M) → TangentSpace 𝓘(ℝ, E) y) : E → E :=
  VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm V

private theorem chartField_eq (p : M) (V : (y : M) → TangentSpace 𝓘(ℝ, E) y) {y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) p).source) :
    chartField p V (extChartAt 𝓘(ℝ, E) p y) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) y (V y) := by
  have ht := (extChartAt 𝓘(ℝ, E) p).map_source hy
  have h := isInvertible_mfderivWithin_extChartAt_symm ht
  have he := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hy
  rw [show range 𝓘(ℝ, E) = univ from by simp, mfderivWithin_univ] at h he
  rw [chartField, VectorField.mpullback_apply, (extChartAt 𝓘(ℝ, E) p).left_inv hy]
  exact h.inverse_apply_eq.mpr (congrArg (fun A : E →L[ℝ] E => A (V y)) he).symm

private theorem chartField_smooth [FiniteDimensional ℝ E] (p : M)
    (V : (y : M) → TangentSpace 𝓘(ℝ, E) y)
    (hV : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞ (fun y => (⟨y,V y⟩ : TangentBundle 𝓘(ℝ, E) M)))
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    ContDiffAt ℝ 2 (chartField p V) z := by
  have hf := (contMDiffOn_extChartAt_symm (n := ∞) p z hz).contMDiffAt
    (extChartAt_target_mem_nhds' hz)
  have hi := isInvertible_mfderivWithin_extChartAt_symm hz
  rw [show range 𝓘(ℝ, E) = univ from by simp, mfderivWithin_univ] at hi
  have hv := contMDiffAt_infty.mp (hV ((extChartAt 𝓘(ℝ, E) p).symm z)) 2
  have hf3 := contMDiffAt_infty.mp hf 3
  exact contMDiffAt_vectorSpace_iff_contDiffAt.mp
    (hv.mpullback_vectorField_preimage hf3 hi (by norm_num))

private theorem chartField_bracket [FiniteDimensional ℝ E] (p : M)
    (K V : (y : M) → TangentSpace 𝓘(ℝ, E) y)
    (hK : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞ (fun y => (⟨y,K y⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hV : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞ (fun y => (⟨y,V y⟩ : TangentBundle 𝓘(ℝ, E) M)))
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    chartField p (VectorField.mlieBracket 𝓘(ℝ, E) K V) z =
      fderiv ℝ (chartField p V) z (chartField p K z) -
        fderiv ℝ (chartField p K) z (chartField p V z) := by
  have hf := (contMDiffOn_extChartAt_symm (n := ∞) p z hz).contMDiffAt
    (extChartAt_target_mem_nhds' hz)
  have : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hkd := (contMDiffAt_infty.mp (hK ((extChartAt 𝓘(ℝ, E) p).symm z)) 1).mdifferentiableAt one_ne_zero
  have hvd := (contMDiffAt_infty.mp (hV ((extChartAt 𝓘(ℝ, E) p).symm z)) 1).mdifferentiableAt one_ne_zero
  rw [chartField, VectorField.mpullback_mlieBracket hkd hvd (contMDiffAt_infty.mp hf 2) (by simp)]
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  change fderivWithin ℝ (chartField p V) univ z (chartField p K z) -
    fderivWithin ℝ (chartField p K) univ z (chartField p V z) = _
  rw [fderivWithin_univ, fderivWithin_univ]

-- Fix a source chart at the initial point and a target chart at the chosen time.
private theorem flow_chart [FiniteDimensional ℝ E]
    {K : (x : M) → TangentSpace 𝓘(ℝ,E) x}
    (hK : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞
      (fun x => (⟨x, K x⟩ : TangentBundle 𝓘(ℝ,E) M)))
    {J : Set ℝ} {U : Set M} {φ : ℝ × M → M} (hFlow : IsFlowOn K J U φ)
    {s : ℝ} {x : M} (hs : s ∈ J) (hx : x ∈ U) (v : E) :
    let p := φ (s,x)
    let c := extChartAt 𝓘(ℝ,E) p
    let d := extChartAt 𝓘(ℝ,E) x
    let z := d x
    let G := fun r : ℝ × E => c (φ (r.1, d.symm r.2))
    let X := chartField p K
    let γ := fun t : ℝ => G (t,z)
    let L := fun t : ℝ => fderiv ℝ X (γ t)
    let a := fun t : ℝ => fderiv ℝ (fun y => G (t,y)) z v
    ContinuousAt (fun t : ℝ => φ (t,x)) s ∧ ContinuousAt L s ∧
      ∀ᶠ t in 𝓝 s, φ (t,x) ∈ c.source ∧ γ t = c (φ (t,x)) ∧
        HasDerivAt γ (X (γ t)) t ∧ HasDerivAt a (L t (a t)) t ∧
        a t = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c (φ (t,x))
          (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun y => φ (t,y)) x v) := by
  dsimp only
  let p := φ (s,x)
  let c := extChartAt 𝓘(ℝ,E) p
  let d := extChartAt 𝓘(ℝ,E) x
  let z := d x
  let q (r : ℝ × E) : ℝ × M := (r.1, d.symm r.2)
  let G (r : ℝ × E) : E := c (φ (q r))
  let X := chartField p K
  let γ (t : ℝ) : E := G (t,z)
  let L (t : ℝ) := fderiv ℝ X (γ t)
  let a (t : ℝ) := fderiv ℝ (fun y => G (t,y)) z v
  change ContinuousAt (fun t : ℝ => φ (t,x)) s ∧ ContinuousAt L s ∧
    ∀ᶠ t in 𝓝 s, φ (t,x) ∈ c.source ∧ γ t = c (φ (t,x)) ∧
      HasDerivAt γ (X (γ t)) t ∧ HasDerivAt a (L t (a t)) t ∧
      a t = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c (φ (t,x))
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun y => φ (t,y)) x v)
  rcases hFlow with ⟨hJ, _, _, hU, hφ, hInt⟩
  have hp : p ∈ c.source := mem_extChartAt_source p
  have hz : z ∈ d.target := d.map_source (mem_extChartAt_source x)
  have hdz : d.symm z = x := d.left_inv (mem_extChartAt_source x)
  have hqeq (t : ℝ) : q (t,z) = (t,x) := by simp [q, hdz]
  have hγ (t : ℝ) : γ t = c (φ (t,x)) := by simp [γ, G, hqeq]
  have hq (r : ℝ × E) (hr : r.2 ∈ d.target) :
      ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) ∞ q r :=
    contMDiffAt_id.prodMap' ((contMDiffOn_extChartAt_symm (n := ∞) x _ hr).contMDiffAt
      (extChartAt_target_mem_nhds' hr))
  have hφ' (r : ℝ × M) (hr : r ∈ J ×ˢ U) :
      ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ φ r :=
    (hφ r hr).contMDiffAt ((hJ.prod hU).mem_nhds hr)
  have hgood : ∀ᶠ r in 𝓝 (s,z), r.2 ∈ d.target ∧ q r ∈ J ×ˢ U ∧ φ (q r) ∈ c.source := by
    have hsx : q (s,z) ∈ J ×ˢ U := by rw [hqeq]; exact ⟨hs,hx⟩
    have hsp : φ (q (s,z)) ∈ c.source := by rw [hqeq]; exact hp
    exact (continuous_snd.continuousAt.eventually (extChartAt_target_mem_nhds' hz)).and
      (((hq (s,z) hz).continuousAt.eventually ((hJ.prod hU).mem_nhds hsx)).and
        (((hφ' _ hsx).continuousAt.comp (hq (s,z) hz).continuousAt).eventually
          ((isOpen_extChartAt_source p).mem_nhds hsp)))
  have hg (r : ℝ × E) (hd : r.2 ∈ d.target) (hprod : q r ∈ J ×ˢ U)
      (hc : φ (q r) ∈ c.source) : ContDiffAt ℝ ∞ G r := by
    have hc0 : φ (q r) ∈ (chartAt E p).source := by
      simpa only [c, extChartAt_source] using hc
    have hchart := contMDiffAt_extChartAt' (I := 𝓘(ℝ,E)) (n := ∞) hc0
    have hcomp := hchart.comp r ((hφ' _ hprod).comp r (hq r hd))
    have hh : ContMDiffAt 𝓘(ℝ,ℝ × E) 𝓘(ℝ,E) ∞ G r := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hcomp
    exact hh.contDiffAt
  have haxis (r : ℝ × E) (hprod : q r ∈ J ×ˢ U) (hc : φ (q r) ∈ c.source) :
      HasDerivAt (fun t => G (t,r.2)) (X (G r)) r.1 := by
    have hcurve := ((hInt _ hprod.2).2 r.1 hprod.1).hasMFDerivAt (hJ.mem_nhds hprod.1)
    have hc0 : φ (q r) ∈ (chartAt E p).source := by
      simpa only [c, extChartAt_source] using hc
    have hh := (hasMFDerivAt_extChartAt (I := 𝓘(ℝ,E)) hc0).comp r.1 hcurve
    apply hasDerivAt_iff_hasFDerivAt.mpr
    apply hasMFDerivAt_iff_hasFDerivAt.mp
    apply hh.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro u
    let w : ℝ := u
    change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c (φ (q r)) (w • K (φ (q r))) = w • X (G r)
    let b : E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c (φ (q r)) (K (φ (q r)))
    have hb : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c (φ (q r)) (w • K (φ (q r))) : E) = w • b :=
      map_smul (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c (φ (q r))) w (K (φ (q r)))
    exact hb.trans (congrArg (fun b : E => w • b) (chartField_eq p K hc).symm)
  have hpair : Continuous (fun t : ℝ => (t,z)) := continuous_id.prodMk continuous_const
  have hgt := hpair.continuousAt (x := s) |>.tendsto.eventually hgood
  have hga := hpair.continuousAt (x := s) |>.tendsto.eventually (eventually_eventually_nhds.mpr hgood)
  have hgs := mem_of_mem_nhds hgt
  have hXs (t : ℝ) (ht : φ (t,x) ∈ c.source) : ContDiffAt ℝ 2 X (γ t) := by
    rw [hγ]
    exact chartField_smooth p K hK (c.map_source ht)
  have hsmooth : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (fun t => φ (t,x)) s :=
    (hφ' (s,x) ⟨hs,hx⟩).comp s (contMDiffAt_id.prodMk contMDiffAt_const)
  refine ⟨hsmooth.continuousAt, ?_, ?_⟩
  · have hcs : φ (s,x) ∈ c.source := hp
    exact ((hXs s hcs).fderiv_right (m := 1) (by norm_num)).continuousAt.comp
      (haxis (s,z) hgs.2.1 hgs.2.2).continuousAt
  filter_upwards [hgt, hga] with t ht hnear
  have hct : φ (t,x) ∈ c.source := by simpa only [hqeq] using ht.2.2
  have hder := haxis (t,z) ht.2.1 ht.2.2
  refine ⟨hct, hγ t, hder, ?_, ?_⟩
  · apply variational ((hg (t,z) ht.1 ht.2.1 ht.2.2).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
      ((hXs t hct).differentiableAt two_ne_zero) (hnear.mono fun r hr => haxis r hr.2.1 hr.2.2) v
  have htx : (t,x) ∈ J ×ˢ U := by simpa only [hqeq] using ht.2.1
  have hslice : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (fun y => φ (t,y)) x :=
    ((hφ' (t,x) htx).comp x (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hd' := (contMDiffOn_extChartAt_symm (n := ∞) x z hz).contMDiffAt
    (extChartAt_target_mem_nhds' hz) |>.mdifferentiableAt (by simp)
  have hct0 : φ (t,x) ∈ (chartAt E p).source := by
    simpa only [c, extChartAt_source] using hct
  have hc' := mdifferentiableAt_extChartAt (I := 𝓘(ℝ,E)) hct0
  have hd0 : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) d.symm z = ContinuousLinearMap.id ℝ E := by
    have hd0 := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ,E)) (x := x)
    rw [show range (𝓘(ℝ,E)) = univ from by simp, mfderivWithin_univ] at hd0
    exact hd0
  have hslice' : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (fun y => φ (t,y)) (d.symm z) := by
    rwa [hdz]
  have hc'' : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) c (φ (t,d.symm z)) := by
    rwa [hdz]
  have he := mfderiv_comp z hc'' (hslice'.comp z hd')
  have he' := mfderiv_comp z hslice' hd'
  change fderiv ℝ (c ∘ ((fun y => φ (t,y)) ∘ d.symm)) z v = _
  rw [← mfderiv_eq_fderiv, he, he', hd0]
  exact congrArg (fun y : M => (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c (φ (t,y))
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun w => φ (t,w)) y v) : E)) hdz
private theorem local_transport [FiniteDimensional ℝ E] [T2Space M]
    {H : (x : M) → Submodule ℝ (TangentSpace 𝓘(ℝ,E) x)}
    {K : (x : M) → TangentSpace 𝓘(ℝ,E) x}
    (hK : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞
      (fun x => (⟨x,K x⟩ : TangentBundle 𝓘(ℝ,E) M)))
    (hbr : ∀ V, IsSmoothSection H V →
      IsSmoothSection H (VectorField.mlieBracket 𝓘(ℝ,E) K V))
    {n : ℕ} (hH : ∀ p : M, ∃ (W : Set M)
      (V : Fin n → (y : M) → TangentSpace 𝓘(ℝ,E) y),
      IsOpen W ∧ p ∈ W ∧
      (∀ i, ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞
        (fun y => (⟨y, V i y⟩ : TangentBundle 𝓘(ℝ,E) M)) W) ∧
      ∀ y ∈ W, LinearIndependent ℝ (fun i => V i y) ∧
        Submodule.span ℝ (range (fun i => V i y)) = H y)
    {J : Set ℝ} {U : Set M} {φ : ℝ × M → M} (hFlow : IsFlowOn K J U φ)
    {s : ℝ} {x : M} (hs : s ∈ J) (hx : x ∈ U) (v : E) :
    let A (t : ℝ) : TangentSpace 𝓘(ℝ,E) x →L[ℝ] TangentSpace 𝓘(ℝ,E) (φ (t,x)) := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun y => φ (t,y)) x
    ∀ᶠ t in 𝓝 s, (A t v ∈ H (φ (t,x)) ↔ A s v ∈ H (φ (s,x))) ∧
      (A t v = 0 ↔ A s v = 0) := by
  dsimp only
  let A (t : ℝ) : TangentSpace 𝓘(ℝ,E) x →L[ℝ] TangentSpace 𝓘(ℝ,E) (φ (t,x)) := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun y => φ (t,y)) x
  change ∀ᶠ t in 𝓝 s, (A t v ∈ H (φ (t,x)) ↔ A s v ∈ H (φ (s,x))) ∧
    (A t v = 0 ↔ A s v = 0)
  let p := φ (s,x)
  let c := extChartAt 𝓘(ℝ,E) p
  let d := extChartAt 𝓘(ℝ,E) x
  let z := d x
  let G (r : ℝ × E) : E := c (φ (r.1, d.symm r.2))
  let X := chartField p K
  let γ (t : ℝ) : E := G (t,z)
  let L (t : ℝ) := fderiv ℝ X (γ t)
  let a (t : ℝ) := fderiv ℝ (fun y => G (t,y)) z v
  let B (t : ℝ) : TangentSpace 𝓘(ℝ,E) (φ (t,x)) →L[ℝ]
      TangentSpace 𝓘(ℝ,E) (c (φ (t,x))) := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c (φ (t,x))
  have hgeo : ContinuousAt (fun t : ℝ => φ (t,x)) s ∧ ContinuousAt L s ∧
      ∀ᶠ t in 𝓝 s, φ (t,x) ∈ c.source ∧ γ t = c (φ (t,x)) ∧
        HasDerivAt γ (X (γ t)) t ∧ HasDerivAt a (L t (a t)) t ∧ a t = B t (A t v) :=
    flow_chart hK hFlow hs hx v
  obtain ⟨hγc, hL, hg⟩ := hgeo
  obtain ⟨W, V₀, hW, hp, hV₀, hspan₀⟩ := hH p
  obtain ⟨V, hV, hspan⟩ := global_frame hW hp hV₀ hspan₀
  have hspan' := hγc.tendsto.eventually hspan
  let F (i : Fin n) (t : ℝ) := chartField p (V i) (γ t)
  let F' (i : Fin n) (t : ℝ) := fderiv ℝ (chartField p (V i)) (γ t) (X (γ t))
  have hVB (t : ℝ) (ht : φ (t,x) ∈ c.source) (hγ : γ t = c (φ (t,x))) (i : Fin n) :
      F i t = B t (V i (φ (t,x))) := by
    change chartField p (V i) (γ t) = _
    rw [hγ]
    exact chartField_eq p (V i) ht
  have hB (t : ℝ) (ht : φ (t,x) ∈ c.source) : Function.Injective (B t) := by
    obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt ht
    unfold B
    rw [← he]
    exact e.injective
  have hF : ∀ᶠ t in 𝓝 s, ∀ i, HasDerivAt (F i) (F' i t) t := by
    filter_upwards [hg] with t ht i
    have hsm : ContDiffAt ℝ 2 (chartField p (V i)) (γ t) := by
      rw [ht.2.1]
      exact chartField_smooth p (V i) (hV i).1 (c.map_source ht.1)
    exact ((hsm.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t ht.2.2.1)
  have hXc : ContinuousAt X (γ s) := by
    have ht := mem_of_mem_nhds hg
    rw [ht.2.1]
    exact (chartField_smooth p K hK (c.map_source ht.1)).continuousAt
  have hγ' : ContinuousAt γ s := (mem_of_mem_nhds hg).2.2.1.continuousAt
  have hF' (i : Fin n) : ContinuousAt (F' i) s := by
    have ht := mem_of_mem_nhds hg
    have hsm : ContDiffAt ℝ 2 (chartField p (V i)) (γ s) := by
      rw [ht.2.1]
      exact chartField_smooth p (V i) (hV i).1 (c.map_source ht.1)
    exact (((hsm.fderiv_right (m := 1) (by norm_num)).continuousAt.comp hγ').clm_apply
      (hXc.comp hγ'))
  have hli : LinearIndependent ℝ (fun i => F i s) := by
    have ht := mem_of_mem_nhds hg
    have he : (fun i => F i s) = fun i => (B s).toLinearMap (V i p) :=
      funext (hVB s ht.1 ht.2.1)
    rw [he]
    exact (mem_of_mem_nhds hspan').1.map' _ (LinearMap.ker_eq_bot.mpr (hB s ht.1))
  have hmap : ∀ᶠ t in 𝓝 s, (H (φ (t,x))).map (B t).toLinearMap =
      Submodule.span ℝ (range (fun i => F i t)) := by
    filter_upwards [hg, hspan'] with t ht hst
    rw [← hst.2, Submodule.map_span, ← range_comp]
    change Submodule.span ℝ (range (fun i => B t (V i (φ (t,x))))) = _
    exact congrArg (fun f : Fin n → E => Submodule.span ℝ (range f))
      (funext (hVB t ht.1 ht.2.1)).symm
  have hbr' : ∀ᶠ t in 𝓝 s, ∀ i, F' i t - L t (F i t) ∈
      Submodule.span ℝ (range (fun i => F i t)) := by
    filter_upwards [hg, hmap] with t ht hmt i
    have hz : γ t ∈ c.target := ht.2.1 ▸ c.map_source ht.1
    have hb := chartField_bracket p K (V i) hK (hV i).1 hz
    change chartField p (VectorField.mlieBracket 𝓘(ℝ,E) K (V i)) (γ t) =
      F' i t - L t (F i t) at hb
    rw [← hb, ht.2.1, chartField_eq p _ ht.1, ← hmt]
    exact ⟨_, (hbr (V i) (hV i)).2 (φ (t,x)), rfl⟩
  have ha : ∀ᶠ t in 𝓝 s, HasDerivAt a (L t (a t)) t := hg.mono fun t ht => ht.2.2.2.1
  have hmove := moving_frame hL ha hF hF' hli hbr'
  have hzero := zero_ode hL ha
  have hmem (t : ℝ) (ht : φ (t,x) ∈ c.source) (he : a t = B t (A t v))
      (hm : (H (φ (t,x))).map (B t).toLinearMap = Submodule.span ℝ (range (fun i => F i t))) :
      (a t ∈ Submodule.span ℝ (range (fun i => F i t)) ↔ A t v ∈ H (φ (t,x))) ∧
      (a t = 0 ↔ A t v = 0) := by
    rw [he, ← hm]
    constructor
    · constructor
      · rintro ⟨w, hw, heq⟩
        rw [← hB t ht heq]
        exact hw
      · intro hv
        exact ⟨_, hv, rfl⟩
    · exact (hB t ht).eq_iff' ((B t).map_zero)
  have hgs := mem_of_mem_nhds hg
  have hms := hmem s hgs.1 hgs.2.2.2.2 hmap.self_of_nhds
  filter_upwards [hmove, hzero, hg, hmap] with t hm hz ht hmt
  have hmt' := hmem t ht.1 ht.2.2.2.2 hmt
  exact ⟨hmt'.1.symm.trans (hm.trans hms.1), hmt'.2.symm.trans (hz.trans hms.2)⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_442432.main := by
  intro E instNorm instSpace M instTop instChart instSmooth
    instFD instT2 instSC H hSub K hK hbr J U φ hFlow t ht x hx
  rcases hSub with ⟨n, hH⟩
  have ⟨hJ, hconn, h0, hU, _, hInt⟩ := hFlow
  let A := fun t : ℝ => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => φ (t,y)) x
  change (H x).map (A t).toLinearMap = H (φ (t,x))
  have hA0 : A 0 = ContinuousLinearMap.id ℝ _ := by
    have he : (fun y => φ (0,y)) =ᶠ[𝓝 x] id := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (hInt y hy).1
    have he' := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) he
    rw [mfderiv_id] at he'
    exact he'
  have hA0v (v : E) : (A 0 v : E) = v :=
    congrArg (fun f : TangentSpace 𝓘(ℝ,E) x →L[ℝ] TangentSpace 𝓘(ℝ,E) (φ (0,x)) => (f v : E)) hA0
  let H₀ (y : M) : Submodule ℝ E := H y
  have hH₀ : H₀ (φ (0,x)) = H₀ x := congrArg H₀ (hInt x hx).1
  have hl := fun (v : E) (s : ℝ) (hs : s ∈ J) => OMA.local_transport hK hbr hH hFlow (s := s) hs hx v
  -- Propagate membership and injectivity from time zero along the interval.
  have hle : (H x).map (A t).toLinearMap ≤ H (φ (t,x)) := by
    rintro _ ⟨v, hv, rfl⟩
    have hbase : A 0 v ∈ H (φ (0,x)) := by
      have hv' : (v : E) ∈ H₀ (φ (0,x)) := hH₀.symm ▸ (show (v : E) ∈ H₀ x from hv)
      exact (hA0v v).symm ▸ hv'
    exact OMA.propagate hJ hconn.isPreconnected
      (fun s hs => (hl v s hs).mono fun r hr => hr.1) h0 ht hbase
  have hinj : Function.Injective (A t).toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hzero : A t v = 0 := hv
    have hbase : A 0 v = 0 := OMA.propagate hJ hconn.isPreconnected
      (fun s hs => (hl v s hs).mono fun r hr => hr.2) ht h0 hzero
    exact (hA0v v).symm.trans (show (A 0 v : E) = (0 : E) from hbase)
  have hrank (y : _) : Module.finrank ℝ (H y) = n := by
    obtain ⟨W, V, _, hy, _, hs⟩ := hH y
    rw [← (hs y hy).2, finrank_span_eq_card (hs y hy).1, Fintype.card_fin]
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) (φ (t,x))) := instFD
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [← (Submodule.equivMapOfInjective (A t).toLinearMap hinj (H x)).finrank_eq, hrank, hrank]
