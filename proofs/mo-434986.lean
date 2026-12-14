/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Toolbloxindex (upstream commit 9050e311973ccf87de9f9ee35de2fb827ef9fcc9).
Proof from @evstki (PR #206687, commit 2a14f47189e64fa309f06f7f68905fd41ec5e712).
Source: https://github.com/lefttosolve2/open-math-agents/blob/2a14f47189e64fa309f06f7f68905fd41ec5e712/proofs/mo-434986.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_434986

namespace Mo434986

open Set MeasureTheory OMA.S_mo_434986
open scoped InnerProductSpace ContDiff

variable {d : ℕ} {Ω : Set (Ambient d)}

lemma inner_eq_integral (a b : DomainL2 Ω) :
    ⟪a, b⟫_ℝ = ∫ x, a x * b x ∂domainMeasure Ω := by
  simp only [L2.inner_def, Real.inner_apply]

lemma weak_iff (μ : ℝ) (f : DomainL2 Ω) (u : H1 Ω) :
    IsWeakNeumannSolution μ f u ↔ ∀ v : H1 Ω,
      ∑ i, ⟪u.grad i, v.grad i⟫_ℝ =
        μ * ⟪u.value, v.value⟫_ℝ + ⟪f, v.value⟫_ℝ := by
  unfold IsWeakNeumannSolution
  apply forall_congr'
  intro v
  have h (a b : DomainL2 Ω) :
      Integrable (fun x => a x * b x) (domainMeasure Ω) :=
    (Lp.memLp a).integrable_mul (Lp.memLp b)
  simp_rw [inner_eq_integral, add_mul, mul_assoc]
  rw [integral_finsetSum Finset.univ (fun i _ => h (u.grad i) (v.grad i)),
    integral_add ((h u.value v.value).const_mul μ) (h f v.value), integral_const_mul]

lemma orthogonal_of_solution {μ : ℝ} {f : DomainL2 Ω} {u : H1 Ω}
    (hu : IsWeakNeumannSolution μ f u) {v : H1 Ω} (hv : IsNeumannEigenfunction μ v) :
    ⟪f, v.value⟫_ℝ = 0 := by
  have h := (weak_iff ..).mp hu v
  have h' := (weak_iff ..).mp hv.2 u
  simp only [inner_zero_left, add_zero] at h'
  simp_rw [real_inner_comm (u.grad _) (v.grad _)] at h'
  rw [real_inner_comm u.value v.value] at h'
  linarith

abbrev Fields (Ω : Set (Ambient d)) := PiLp 2 (fun _ : Fin (d + 2) => DomainL2 Ω)

def GraphCondition (z : Fields Ω) : Prop :=
  ∀ (i : Fin (d + 1)) (φ : Ambient d → ℝ)
    (_ : ContDiff ℝ ∞ φ) (_ : HasCompactSupport φ), tsupport φ ⊆ Ω →
    ∀ (g b : DomainL2 Ω), (⇑g =ᵐ[domainMeasure Ω] φ) →
      (⇑b =ᵐ[domainMeasure Ω] fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) →
      ⟪z 0, b⟫_ℝ + ⟪z i.succ, g⟫_ℝ = 0

def graph (Ω : Set (Ambient d)) : Submodule ℝ (Fields Ω) where
  carrier := {z | GraphCondition z}
  zero_mem' := by
    intro i φ _ _ _ g b _ _
    simp
  add_mem' := by
    intro x y hx hy i φ hφ hc hs g b hg hb
    change ⟪x 0 + y 0, b⟫_ℝ + ⟪x i.succ + y i.succ, g⟫_ℝ = 0
    simp only [inner_add_left]
    linarith [hx i φ hφ hc hs g b hg hb, hy i φ hφ hc hs g b hg hb]
  smul_mem' := by
    intro c x hx i φ hφ hc hs g b hg hb
    change ⟪c • x 0, b⟫_ℝ + ⟪c • x i.succ, g⟫_ℝ = 0
    rw [real_inner_smul_left, real_inner_smul_left, ← mul_add, hx i φ hφ hc hs g b hg hb, mul_zero]

lemma graph_closed (Ω : Set (Ambient d)) : IsClosed (graph Ω : Set (Fields Ω)) := by
  change IsClosed {z : Fields Ω | GraphCondition z}
  unfold GraphCondition
  simp only [Set.ofPred_forall]
  repeat' apply isClosed_iInter <;> intro
  apply isClosed_eq _ continuous_const
  exact ((PiLp.continuous_apply 2 _ 0).inner continuous_const).add
    ((PiLp.continuous_apply 2 _ _).inner continuous_const)

instance (Ω : Set (Ambient d)) : CompleteSpace (graph Ω) := (graph_closed Ω).completeSpace_coe

lemma integral_mul_rep (x y : DomainL2 Ω) {f : Ambient d → ℝ}
    (hf : ⇑y =ᵐ[domainMeasure Ω] f) :
    ⟪x, y⟫_ℝ = ∫ t, x t * f t ∂domainMeasure Ω := by
  rw [inner_eq_integral]
  apply integral_congr_ae
  filter_upwards [hf] with t ht
  rw [ht]

def fieldsOf (u : H1 Ω) : Fields Ω := WithLp.toLp 2 (Fin.cons u.value u.grad)

lemma fieldsOf_mem (u : H1 Ω) : fieldsOf u ∈ graph Ω := by
  intro i φ hφ hc hs g b hg hb
  change ⟪Fin.cons (α := fun _ => DomainL2 Ω) u.value u.grad 0, b⟫_ℝ + ⟪Fin.cons (α := fun _ => DomainL2 Ω) u.value u.grad i.succ, g⟫_ℝ = 0
  rw [Fin.cons_zero, Fin.cons_succ, integral_mul_rep _ _ hb, integral_mul_rep _ _ hg,
    u.weakDerivative i φ hφ hc hs, neg_add_cancel]

def toGraph (u : H1 Ω) : graph Ω := ⟨fieldsOf u, fieldsOf_mem u⟩

def ofGraph (z : graph Ω) : H1 Ω where
  value := z.1 0
  grad i := z.1 i.succ
  weakDerivative i φ hφ hc hs := by
    let a : Ambient d := EuclideanSpace.single i 1
    let : IsFiniteMeasureOnCompacts (domainMeasure Ω) := by unfold domainMeasure; infer_instance
    have hg : MemLp φ 2 (domainMeasure Ω) := hφ.continuous.memLp_of_hasCompactSupport hc
    have hb : MemLp (fun x => fderiv ℝ φ x a) 2 (domainMeasure Ω) :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hc.fderiv_apply ℝ a)
    have hz := z.2 i φ hφ hc hs (hg.toLp φ) (hb.toLp _) hg.coeFn_toLp hb.coeFn_toLp
    rw [integral_mul_rep _ _ hb.coeFn_toLp, integral_mul_rep _ _ hg.coeFn_toLp] at hz
    exact eq_neg_of_add_eq_zero_left hz

lemma graph_inner (x y : graph Ω) :
    ⟪x, y⟫_ℝ = ⟪x.1 0, y.1 0⟫_ℝ + ∑ i : Fin (d + 1), ⟪x.1 i.succ, y.1 i.succ⟫_ℝ := by
  change ⟪x.1, y.1⟫_ℝ = _
  rw [PiLp.inner_apply, Fin.sum_univ_succ]

lemma resolvent_inner {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (J : E →L[ℝ] F) (c : ℝ) (u v : E) :
    ⟪u - c • J.adjoint (J u), v⟫_ℝ = ⟪u, v⟫_ℝ - c * ⟪J u, J v⟫_ℝ := by
  rw [inner_sub_left, real_inner_smul_left, J.adjoint_inner_left]

set_option maxHeartbeats 800000 in
lemma weak_graph_iff (μ : ℝ) (f : DomainL2 Ω) (u : graph Ω) (J : graph Ω →L[ℝ] DomainL2 Ω)
    (hJ : ∀ z, J z = z.1 0) :
    IsWeakNeumannSolution μ f (ofGraph u) ↔
      u - (μ + 1) • J.adjoint (J u) = J.adjoint f := by
  rw [weak_iff]
  constructor
  · intro h
    apply ext_inner_right ℝ
    intro v
    have e := h (ofGraph v)
    change ∑ i : Fin (d + 1), ⟪u.1 i.succ, v.1 i.succ⟫_ℝ =
      μ * ⟪u.1 0, v.1 0⟫_ℝ + ⟪f, v.1 0⟫_ℝ at e
    simp only [resolvent_inner J, J.adjoint_inner_left]
    simp only [hJ, graph_inner u]
    linarith
  · intro h v
    have e := congrArg (fun z : graph Ω => ⟪z, toGraph v⟫_ℝ) h
    simp only [resolvent_inner J, J.adjoint_inner_left] at e
    simp only [hJ, graph_inner u] at e
    change ⟪u.1 0, v.value⟫_ℝ + ∑ i : Fin (d + 1), ⟪u.1 i.succ, v.grad i⟫_ℝ -
      (μ + 1) * ⟪u.1 0, v.value⟫_ℝ = ⟪f, v.value⟫_ℝ at e
    change ∑ i : Fin (d + 1), ⟪u.1 i.succ, v.grad i⟫_ℝ =
      μ * ⟪u.1 0, v.value⟫_ℝ + ⟪f, v.value⟫_ℝ
    linarith

lemma fredholm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hc : IsCompactOperator T) (hs : T.toLinearMap.IsSymmetric)
    (b : E) (hb : ∀ z, T z = z → ⟪b, z⟫_ℝ = 0) : ∃ x, x - T x = b := by
  let V := Module.End.eigenspace T.toLinearMap 1
  let K := Vᗮ
  have hv (z : E) : z ∈ V ↔ T z = z := by
    simp [V]
  have hi : ∀ x ∈ K, T x ∈ K := by
    intro x hx z hz
    rw [← hs.apply_clm z x, (hv z).mp hz]
    exact hx z hz
  let S : K →L[ℝ] K := T.restrict hi
  have hclosed : IsClosed (K : Set E) := V.isClosed_orthogonal
  let : CompleteSpace K := hclosed.completeSpace_coe
  have hS : IsCompactOperator S := IsCompactOperator.restrict (f := T.toLinearMap) hc hi hclosed
  have hn : ¬ Module.End.HasEigenvalue S.toLinearMap 1 := by
    intro h
    obtain ⟨x, hx, hne⟩ := h.exists_hasEigenvector
    have he := Module.End.mem_eigenspace_iff.mp hx
    rw [one_smul] at he
    have hxV := (hv x).mpr (congrArg Subtype.val he)
    exact hne (Subtype.ext (inner_self_eq_zero.mp (x.property x hxV)))
  have hr := (hS.hasEigenvalue_or_mem_resolventSet one_ne_zero).resolve_left hn
  rw [spectrum.mem_resolventSet_iff, map_one, ContinuousLinearMap.isUnit_iff_bijective] at hr
  have hbK : b ∈ K := (V.mem_orthogonal' b).mpr fun z hz => hb z ((hv z).mp hz)
  obtain ⟨x, hx⟩ := hr.2 (⟨b, hbK⟩ : K)
  exact ⟨x, congrArg Subtype.val hx⟩

set_option maxHeartbeats 800000 in
lemma alternative_of_compact (J : graph Ω →L[ℝ] DomainL2 Ω) (hJ : ∀ z, J z = z.1 0)
    (hc : IsCompactOperator J) (μ : ℝ) (f : DomainL2 Ω) :
    (∃ u : H1 Ω, IsWeakNeumannSolution μ f u) ↔
      ∀ v : H1 Ω, IsNeumannEigenfunction μ v → ⟪f, v.value⟫_ℝ = 0 := by
  constructor
  · rintro ⟨u, hu⟩ v hv
    exact orthogonal_of_solution hu hv
  · intro h
    let T : graph Ω →L[ℝ] graph Ω := (μ + 1) • J.adjoint.comp J
    have hcT : IsCompactOperator T := (hc.clm_comp J.adjoint).smul (μ + 1)
    have hs : T.toLinearMap.IsSymmetric := by
      intro x y
      change ⟪(μ + 1) • J.adjoint (J x), y⟫_ℝ = ⟪x, (μ + 1) • J.adjoint (J y)⟫_ℝ
      rw [real_inner_smul_left (J.adjoint (J x)) y (μ + 1), real_inner_smul_right x (J.adjoint (J y)) (μ + 1),
        ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    obtain ⟨x, hx⟩ := fredholm T hcT hs (J.adjoint f) (by
      intro z hz
      rw [ContinuousLinearMap.adjoint_inner_left, hJ]
      by_cases h0 : z.1 0 = 0
      · rw [h0, inner_zero_right]
      · apply h (ofGraph z)
        refine ⟨h0, (weak_graph_iff μ 0 z J hJ).mpr ?_⟩
        change z - T z = _
        rw [hz, sub_self, map_zero])
    exact ⟨ofGraph x, (weak_graph_iff μ f x J hJ).mpr hx⟩

end Mo434986

namespace Mo434986

open Set MeasureTheory OMA.S_mo_434986
open scoped ContDiff ENNReal Convolution Topology

variable {d : ℕ} {Ω : Set (Ambient d)}

lemma ext_memLp (hΩ : MeasurableSet Ω) (u : DomainL2 Ω) :
    MemLp (Ω.indicator (u : Ambient d → ℝ)) 2 volume :=
  (memLp_indicator_iff_restrict hΩ).2 (Lp.memLp u)

lemma mollify_eq (hΩ : MeasurableSet Ω) (k : Ambient d → ℝ) (u : DomainL2 Ω) (x : Ambient d) :
    (Ω.indicator u ⋆ k) x = ∫ y, u y * k (x - y) ∂domainMeasure Ω := by
  change (∫ y, Ω.indicator (u : Ambient d → ℝ) y * k (x-y)) = ∫ y in Ω, u y * k (x-y)
  rw [← integral_indicator hΩ]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y ↦ (Set.indicator_mul_left Ω (u : Ambient d → ℝ) (fun z ↦ k (x-z)) (i := y)).symm

lemma mollify_coordinate (hΩ : MeasurableSet Ω) (k : Ambient d → ℝ)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (u : H1 Ω) (x : Ambient d)
    (hx : ∀ y, x - y ∈ tsupport k → y ∈ Ω) (i : Fin (d + 1)) :
    fderiv ℝ ((Ω.indicator u.value ⋆ k)) x (EuclideanSpace.single i 1) = (Ω.indicator (u.grad i) ⋆ k) x := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hi := (ext_memLp hΩ u.value).locallyIntegrable (by norm_num)
  have hk1 : ContDiff ℝ 1 k := hk.of_le (by simp)
  have hd := hc.hasFDerivAt_convolution_right L hi hk1 x
  have hd' : ContDiff ℝ ∞ (fun y ↦ k (x - y)) := hk.comp (contDiff_const.sub contDiff_id)
  have hc' : HasCompactSupport (fun y ↦ k (x - y)) := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hs : tsupport (fun y ↦ k (x - y)) ⊆ Ω := by
    intro y hy
    exact hx y (tsupport_comp_subset_preimage (f := fun z ↦ x - z) k
      (continuous_const.sub continuous_id) hy)
  have hw := u.weakDerivative i _ hd' hc' hs
  have hder (y : Ambient d) : fderiv ℝ (fun z ↦ k (x - z)) y =
      -(fderiv ℝ k (x - y)) := by
    have H := ((hk.differentiable (by simp)).differentiableAt (x := x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    simpa [Function.comp_def] using H.fderiv
  simp only [hder, neg_apply, mul_neg, integral_neg, neg_inj] at hw
  change fderiv ℝ ((Ω.indicator (u.value : Ambient d → ℝ)) ⋆[L, volume] k) x _ = _
  rw [hd.fderiv, convolution_precompR_apply L hi (hc.fderiv ℝ) (hk1.continuous_fderiv one_ne_zero)]
  exact (mollify_eq hΩ _ u.value x).trans (hw.trans (mollify_eq hΩ _ (u.grad i) x).symm)

lemma mollify_fderiv (hΩ : MeasurableSet Ω) (k : Ambient d → ℝ)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (u : H1 Ω) (x v : Ambient d)
    (hx : ∀ y, x - y ∈ tsupport k → y ∈ Ω) :
    fderiv ℝ ((Ω.indicator u.value ⋆ k)) x v = ∑ i, v i * (Ω.indicator (u.grad i) ⋆ k) x := by
  have hv : ∑ i, v i • EuclideanSpace.single i 1 = v := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [← hv, map_sum]
  simp [mollify_coordinate hΩ k hk hc u x hx]

lemma weighted_square_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w μ)
    (h1 : ∫ x, w x ∂μ = 1) (ha : Integrable (fun x ↦ a x * w x) μ)
    (ha2 : Integrable (fun x ↦ a x ^ 2 * w x) μ) :
    (∫ x, a x * w x ∂μ) ^ 2 ≤ ∫ x, a x ^ 2 * w x ∂μ := by
  let m := ∫ x, a x * w x ∂μ
  have hh (x : X) : 0 ≤ (a x ^ 2 * w x - (2*m) * (a x * w x)) + m^2 * w x := by
    nlinarith only [mul_nonneg (sq_nonneg (a x - m)) (hw x)]
  have it := integral_nonneg (μ := μ) (f := fun x ↦ a x ^ 2 * w x - (2*m) * (a x * w x) + m^2 * w x) hh
  have hab : Integrable (fun x ↦ a x ^ 2 * w x - (2*m) * (a x * w x)) μ := ha2.sub (ha.const_mul _)
  rw [integral_add hab (hi.const_mul (m^2)), integral_sub ha2 (ha.const_mul (2*m)),
    integral_const_mul, integral_const_mul, h1] at it
  change m ^ 2 ≤ _
  change 0 ≤ _ - 2 * m * m + m ^ 2 * 1 at it
  linarith

lemma mollify_sq_bound (hΩ : MeasurableSet Ω) (k : Ambient d → ℝ)
    (hk : Continuous k) (hc : HasCompactSupport k) (hp : ∀ x, 0 ≤ k x)
    (hn : ∫ x, k x = 1) (u : DomainL2 Ω) (x : Ambient d) :
    (Ω.indicator u ⋆ k) x ^ 2 ≤
      ((fun y ↦ (Ω.indicator (u : Ambient d → ℝ) y)^2) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k) x := by
  let a := Ω.indicator (u : Ambient d → ℝ)
  have hi := (ext_memLp hΩ u).locallyIntegrable (by norm_num)
  have h2 := (ext_memLp hΩ u).integrable_sq.locallyIntegrable
  apply weighted_square_le a (fun y ↦ k (x-y)) (fun y ↦ hp _) ((hk.integrable_of_hasCompactSupport hc).comp_sub_left x)
  · rwa [integral_sub_left_eq_self]
  · exact hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hi hk x
  · exact hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) h2 hk x

lemma mollify_sq_integrable_le (hΩ : MeasurableSet Ω) (k : Ambient d → ℝ)
    (hk : Continuous k) (hc : HasCompactSupport k) (hp : ∀ x, 0 ≤ k x)
    (hn : ∫ x, k x = 1) (u : DomainL2 Ω) :
    Integrable (fun x ↦ (Ω.indicator u ⋆ k) x ^ 2) ∧ (∫ x, (Ω.indicator u ⋆ k) x ^ 2) ≤ ‖u‖ ^ 2 := by
  let a := Ω.indicator (u : Ambient d → ℝ)
  let a2 := fun y ↦ a y ^ 2
  let b := a2 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k
  have hia : Integrable a2 := (ext_memLp hΩ u).integrable_sq
  have hik : Integrable k := hk.integrable_of_hasCompactSupport hc
  have hib : Integrable b := hia.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hik
  have hle (x) : (Ω.indicator u ⋆ k) x ^ 2 ≤ b x := mollify_sq_bound hΩ k hk hc hp hn u x
  have hc' : Continuous ((Ω.indicator u ⋆ k)) := hc.continuous_convolution_right _ ((ext_memLp hΩ u).locallyIntegrable (by norm_num)) hk
  have hsq := hib.mono' (hc'.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hle x)
  refine ⟨hsq, (integral_mono hsq hib hle).trans_eq ?_⟩
  rw [show (∫ x, b x) = _ from integral_convolution _ hia hik, hn]
  change (∫ y, a y ^ 2) * 1 = _
  rw [mul_one]
  have hpow (x : Ambient d) : a x ^ 2 = Ω.indicator (fun y ↦ u y ^ 2) x := by
    by_cases hx : x ∈ Ω <;> simp [a, hx]
  simp_rw [hpow]
  rw [integral_indicator hΩ, ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [domainMeasure, sq]

lemma mollify_segment (hΩ : MeasurableSet Ω) (k : Ambient d → ℝ)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (u : H1 Ω) (x v : Ambient d)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, ∀ y, x + t • v - y ∈ tsupport k → y ∈ Ω) :
    ((Ω.indicator u.value ⋆ k) (x+v) - (Ω.indicator u.value ⋆ k) x)^2 ≤
      ∫ t in Ioc (0:ℝ) 1, ‖v‖^2 * ∑ i, (Ω.indicator (u.grad i) ⋆ k) (x+t•v)^2 := by
  let G (t : ℝ) := ∑ i, v i * (Ω.indicator (u.grad i) ⋆ k) (x+t•v)
  have hcM (w : DomainL2 Ω) : Continuous ((Ω.indicator w ⋆ k)) :=
    hc.continuous_convolution_right _ ((ext_memLp hΩ w).locallyIntegrable (by norm_num)) hk.continuous
  have hcG : Continuous G := by
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul ((hcM _).comp
      (continuous_const.add (continuous_id.smul continuous_const)))
  have diff : Differentiable ℝ ((Ω.indicator u.value ⋆ k)) :=
    (hc.contDiff_convolution_right (n := 1) (ContinuousLinearMap.lsmul ℝ ℝ) ((ext_memLp hΩ u.value).locallyIntegrable (by norm_num)) (hk.of_le (by simp))).differentiable one_ne_zero
  have hD (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun s : ℝ ↦ (Ω.indicator u.value ⋆ k) (x+s•v)) (G t) t := by
    have H := (diff (x+t•v)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const v).const_add x)
    simpa [Function.comp_def, mollify_fderiv hΩ k hk hc u _ _ (hx t (by simpa using ht)), G] using H
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hcG.intervalIntegrable _ _)
  simp only [one_smul, zero_smul, add_zero, intervalIntegral.integral_of_le zero_le_one] at H
  rw [← H]
  have hJ := weighted_square_le (μ := volume.restrict (Ioc (0:ℝ) 1)) G (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) (integrable_const _) (by simp)
    (by simpa [IntegrableOn] using (hcG.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self)
    (by simp only [mul_one]; exact (show Continuous (fun t ↦ G t ^ 2) from hcG.pow 2).integrableOn_Ioc)
  simp only [mul_one] at hJ
  apply hJ.trans
  have hb : Continuous (fun t : ℝ ↦ ‖v‖^2 * ∑ i, (Ω.indicator (u.grad i) ⋆ k) (x+t•v)^2) := by
    apply continuous_const.mul
    exact continuous_finsetSum _ fun i _ ↦ ((hcM _).comp (continuous_const.add (continuous_id.smul continuous_const))).pow 2
  apply integral_mono (((hcG.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    (hb.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  intro t
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma translate_average (b : Ambient d → ℝ) (hb : Continuous b) (hi : Integrable b) (v : Ambient d) :
    Integrable (fun x ↦ ∫ t in Ioc (0:ℝ) 1, b (x+t•v)) ∧
      (∫ x, ∫ t in Ioc (0:ℝ) 1, b (x+t•v)) = ∫ x, b x := by
  let f (t : ℝ) (x : Ambient d) := b (x+t•v)
  have cont : Continuous (Function.uncurry f) :=
    hb.comp (continuous_snd.add (continuous_fst.smul continuous_const))
  have hp : Integrable (Function.uncurry f) ((volume.restrict (Ioc (0:ℝ) 1)).prod volume) := by
    apply (integrable_prod_iff cont.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall (fun t ↦ hi.comp_add_right (t•v)), ?_⟩
    change Integrable (fun t : ℝ ↦ ∫ x, ‖b (x+t•v)‖) _
    simp_rw [show ∀ t : ℝ, (∫ x, ‖b (x+t•v)‖) = ∫ x, ‖b x‖ from fun t ↦ integral_add_right_eq_self (fun x ↦ ‖b x‖) (t•v)]
    exact integrable_const _
  refine ⟨hp.swap.integral_prod_left, ?_⟩
  rw [← integral_integral_swap hp]
  simp [f, integral_add_right_eq_self b]

lemma mollify_translate_bound (hΩ : MeasurableSet Ω) (k : Ambient d → ℝ)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (hp : ∀ x, 0 ≤ k x)
    (hn : ∫ x, k x = 1) (u : H1 Ω) (v : Ambient d) (S : Set (Ambient d))
    (hS : MeasurableSet S)
    (hseg : ∀ x ∈ S, ∀ t ∈ Icc (0:ℝ) 1, ∀ y, x + t • v - y ∈ tsupport k → y ∈ Ω) :
    IntegrableOn (fun x ↦ ((Ω.indicator u.value ⋆ k) (x+v) - (Ω.indicator u.value ⋆ k) x)^2) S ∧
    (∫ x in S, ((Ω.indicator u.value ⋆ k) (x+v) - (Ω.indicator u.value ⋆ k) x)^2) ≤
      ‖v‖^2 * ∑ i, ‖u.grad i‖^2 := by
  let b := fun x ↦ ‖v‖^2 * ∑ i, (Ω.indicator (u.grad i) ⋆ k) x ^ 2
  have H (i) := mollify_sq_integrable_le hΩ k hk.continuous hc hp hn (u.grad i)
  have hcM (w : DomainL2 Ω) : Continuous ((Ω.indicator w ⋆ k)) :=
    hc.continuous_convolution_right _ ((ext_memLp hΩ w).locallyIntegrable (by norm_num)) hk.continuous
  have hb : Continuous b := continuous_const.mul (continuous_finsetSum _ (fun i _ ↦ (hcM _).pow 2))
  have hi : Integrable b := (integrable_finsetSum _ (fun i _ ↦ (H i).1)).const_mul _
  have hA := translate_average b hb hi v
  have hle : ∀ᵐ x ∂volume.restrict S, ((Ω.indicator u.value ⋆ k) (x+v) - (Ω.indicator u.value ⋆ k) x)^2 ≤
      ∫ t in Ioc (0:ℝ) 1, b (x+t•v) := by
    filter_upwards [ae_restrict_mem hS] with x hx using mollify_segment hΩ k hk hc u x v (hseg x hx)
  have hsq : IntegrableOn (fun x ↦ ((Ω.indicator u.value ⋆ k) (x+v) - (Ω.indicator u.value ⋆ k) x)^2) S := by
    apply hA.1.integrableOn.mono' ((((hcM _).comp (continuous_id.add continuous_const)).sub (hcM _)).pow 2).aestronglyMeasurable
    filter_upwards [hle] with x hx
    change ‖((Ω.indicator u.value ⋆ k) (x+v) - (Ω.indicator u.value ⋆ k) x)^2‖ ≤ _
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hx
  refine ⟨hsq, (integral_mono_ae hsq hA.1.integrableOn hle).trans ?_⟩
  apply (setIntegral_le_integral hA.1 (Filter.Eventually.of_forall fun x ↦ integral_nonneg
    (f := fun t : ℝ ↦ b (x+t•v)) (fun t ↦ mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))).trans
  rw [hA.2, show (∫ x, b x) = _ from integral_const_mul _ _, integral_finsetSum _ (fun i _ ↦ (H i).1)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦ (H i).2)) (sq_nonneg _)

lemma fatou_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (A : ℕ → X → ℝ) (g : X → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hi : ∀ n, Integrable (A n) μ) (ha : ∀ n x, 0 ≤ A n x)
    (hg : Integrable g μ) (hp : ∀ x, 0 ≤ g x)
    (ht : ∀ᵐ x ∂μ, Filter.Tendsto (fun n ↦ A n x) Filter.atTop (𝓝 (g x)))
    (hb : ∀ n, (∫ x, A n x ∂μ) ≤ C) : (∫ x, g x ∂μ) ≤ C := by
  apply (ENNReal.ofReal_le_ofReal_iff hC).mp
  rw [ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall hp)]
  calc
    _ = ∫⁻ x, Filter.liminf (fun n ↦ ENNReal.ofReal (A n x)) Filter.atTop ∂μ :=
      lintegral_congr_ae (ht.mono fun x hx ↦ (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx).liminf_eq.symm)
    _ ≤ _ := lintegral_liminf_le' (fun n ↦ ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hi n).aemeasurable)
    _ ≤ _ := Filter.liminf_le_of_frequently_le' <| Filter.Frequently.of_forall fun n ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Filter.Eventually.of_forall (ha n))]
      exact ENNReal.ofReal_le_ofReal (hb n)

lemma translate_bound (hΩ : MeasurableSet Ω) (u : H1 Ω) (v : Ambient d) (S : Set (Ambient d))
    (hS : MeasurableSet S) (r : ℝ) (hr : 0 < r)
    (hh : ∀ y ∈ S, ∀ t ∈ Icc (0:ℝ) 1, Metric.closedBall (y + t • v) r ⊆ Ω) :
    (∫ y in S, (Ω.indicator (u.value : Ambient d → ℝ) (y+v) -
      Ω.indicator (u.value : Ambient d → ℝ) y)^2) ≤ ‖v‖^2 * ∑ i, ‖u.grad i‖^2 := by
  let R (n : ℕ) := r * (1 / ((n:ℝ)+1))
  have hR (n) : 0 < R n := mul_pos hr (by positivity)
  let φ (n : ℕ) : ContDiffBump (0 : Ambient d) := ⟨R n/2, R n, by have := hR n; positivity, by have := hR n; linarith⟩
  let k (n : ℕ) := (φ n).normed volume
  let a := Ω.indicator (u.value : Ambient d → ℝ)
  have hc : Filter.Tendsto (fun n ↦ (φ n).rOut) Filter.atTop (𝓝 0) := by
    simpa [φ, R] using tendsto_const_nhds.mul (a := r) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hc' : ∀ᵐ x ∂volume, Filter.Tendsto (fun n ↦ (Ω.indicator u.value ⋆ (k n)) x) Filter.atTop (𝓝 (a x)) := by
    have H := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume) (K := 2) hc
      (Filter.Eventually.of_forall (fun n ↦ by change R n ≤ 2*(R n/2); linarith))
      ((ext_memLp hΩ u.value).locallyIntegrable (by norm_num))
    filter_upwards [H] with x hx
    refine hx.congr (fun n ↦ ?_)
    rw [convolution_eq_swap]
    change (∫ y, k n (x-y) * a y) = ∫ y, a y * k n (x-y)
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hc'' := (measurePreserving_add_right volume v).quasiMeasurePreserving.ae hc'
  have ha := ext_memLp hΩ u.value
  have hag := (ha.comp_measurePreserving (measurePreserving_add_right volume v)).sub ha
  have hb (n : ℕ) := mollify_translate_bound hΩ (k n) ((φ n).contDiff_normed) ((φ n).hasCompactSupport_normed)
    ((φ n).nonneg_normed) ((φ n).integral_normed) u v S hS (by
      intro x hx t ht y hy
      apply hh x hx t ht
      rw [(φ n).tsupport_normed_eq] at hy
      have hRle : R n ≤ r := by
        apply mul_le_of_le_one_right hr.le
        exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm_sub, dist_comm] at hy
      exact hy.trans hRle)
  apply fatou_bound (μ := volume.restrict S)
    (fun n x ↦ ((Ω.indicator u.value ⋆ (k n)) (x+v) - (Ω.indicator u.value ⋆ (k n)) x)^2) _ _ (by positivity)
    (fun n ↦ (hb n).1) (fun _ _ ↦ sq_nonneg _) hag.integrable_sq.integrableOn (fun _ ↦ sq_nonneg _) _ (fun n ↦ (hb n).2)
  filter_upwards [ae_restrict_of_ae hc', ae_restrict_of_ae hc''] with x hx hy
  exact (hy.sub hx).pow 2

lemma memLp_mollify (hΩ : MeasurableSet Ω) (k : Ambient d → ℝ)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (hp : ∀ x, 0 ≤ k x)
    (hn : ∫ x, k x = 1) (u : DomainL2 Ω) : MemLp ((Ω.indicator u ⋆ k)) 2 volume := by
  have H : Continuous ((Ω.indicator u ⋆ k)) :=
    hc.continuous_convolution_right _ ((ext_memLp hΩ u).locallyIntegrable (by norm_num)) hk.continuous
  exact (memLp_two_iff_integrable_sq H.aestronglyMeasurable).2
    (mollify_sq_integrable_le hΩ k hk.continuous hc hp hn u).1

lemma mollify_error_of_translates (hΩ : MeasurableSet Ω) (k : Ambient d → ℝ)
    (hk : Continuous k) (hc : HasCompactSupport k) (hp : ∀ x, 0 ≤ k x)
    (hn : ∫ x, k x = 1) (u : DomainL2 Ω) (K : Set (Ambient d)) (B : ℝ)
    (htr : ∀ v, k v ≠ 0 →
      (∫ y in K, (Ω.indicator (u : Ambient d → ℝ) (y - v) -
        Ω.indicator (u : Ambient d → ℝ) y)^2) ≤ B) :
    (∫ y in K, ((Ω.indicator u ⋆ k) y - Ω.indicator (u : Ambient d → ℝ) y)^2) ≤ B := by
  let a := Ω.indicator (u : Ambient d → ℝ)
  let m := volume.restrict K
  let G (y v : Ambient d) := a (y-v) - a y
  let W (y v : Ambient d) := (G y v)^2 * k v
  have ha : Measurable a := (Lp.stronglyMeasurable u).measurable.indicator hΩ
  have ha2 : MemLp a 2 volume := ext_memLp hΩ u
  have hkI := hk.integrable_of_hasCompactSupport hc (μ := volume)
  have hWm : Measurable (Function.uncurry W) :=
    (((ha.comp (measurable_fst.sub measurable_snd)).sub (ha.comp measurable_fst)).pow_const 2).mul
      (hk.measurable.comp measurable_snd)
  have hpos (y v) : 0 ≤ W y v := mul_nonneg (sq_nonneg _) (hp v)
  have hi (v : Ambient d) : Integrable (fun y => (G y v)^2) m := by
    have H := ha2.comp_measurePreserving (measurePreserving_add_right volume (-v))
    simpa only [G, sub_eq_add_neg, Function.comp_apply, Pi.sub_apply] using (H.sub ha2).integrable_sq.restrict (s := K)
  have hib (v : Ambient d) : (∫ y, W y v ∂m) ≤ B * k v := by
    dsimp [W]
    rw [integral_mul_const]
    by_cases hz : k v = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_right (htr v hz) (hp v)
  have hW : Integrable (Function.uncurry W) (m.prod volume) := by
    apply (integrable_prod_iff' hWm.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall (fun v => (hi v).mul_const (k v)), ?_⟩
    have hm := hWm.stronglyMeasurable.norm.integral_prod_left' (μ := m)
    refine (hkI.const_mul B).mono' hm.aestronglyMeasurable ?_
    apply Filter.Eventually.of_forall
    intro v
    change ‖∫ y, ‖W y v‖ ∂m‖ ≤ _
    simp_rw [Real.norm_of_nonneg (hpos _ v)]
    rw [Real.norm_of_nonneg (integral_nonneg (μ := m) (fun y => hpos y v))]
    exact hib v
  have hM : Continuous ((Ω.indicator u ⋆ k)) :=
    hc.continuous_convolution_right _ (ha2.locallyIntegrable (by norm_num)) hk
  have hmajor : ∀ᵐ y ∂m, ((Ω.indicator u ⋆ k) y - a y)^2 ≤ ∫ v, W y v := by
    filter_upwards [hW.prod_right_ae] with y hy
    have hc1 : MemLp (fun v => a (y-v)) 2 volume :=
      ha2.comp_measurePreserving (volume.measurePreserving_sub_left y)
    have hmul : Integrable (fun v => a (y-v) * k v) :=
      (hc1.locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport hk hc
    have hG : Integrable (fun v => G y v * k v) := by
      apply (hmul.sub (hkI.const_mul (a y))).congr
      exact Filter.Eventually.of_forall fun v => (sub_mul (a (y-v)) (a y) (k v)).symm
    have hj := weighted_square_le (G y) k hp hkI hn hG hy
    have he : (∫ v, G y v * k v) = (Ω.indicator u ⋆ k) y - a y := by
      simp only [G, sub_mul]
      rw [integral_sub hmul (hkI.const_mul (a y)), integral_const_mul, hn, mul_one]
      exact congrArg (· - a y) (convolution_eq_swap (f := a) (g := k) (x := y) (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ)).symm
    rwa [he] at hj
  have hmi : Integrable (fun y => ((Ω.indicator u ⋆ k) y - a y)^2) m :=
    hW.integral_prod_left.mono' ((hM.measurable.sub ha).pow_const 2).aestronglyMeasurable (by
      filter_upwards [hmajor] with y hy
      change ‖((Ω.indicator u ⋆ k) y - a y)^2‖ ≤ ∫ v, W y v
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
  calc
    _ ≤ ∫ y, ∫ v, W y v ∂volume ∂m := integral_mono_ae hmi hW.integral_prod_left hmajor
    _ = ∫ v, ∫ y, W y v ∂m := integral_integral_swap hW
    _ ≤ ∫ v, B * k v := integral_mono hW.swap.integral_prod_left (hkI.const_mul B) hib
    _ = B := by rw [integral_const_mul, hn, mul_one]

lemma interior_mollify_bound (hΩ : MeasurableSet Ω)
    (K : Set (Ambient d)) (hK : IsCompact K) (_hsub : K ⊆ Ω) (η : ℝ) (hη : 0 < η)
    (hseg : ∀ v : Ambient d, ‖v‖ ≤ η → ∀ y ∈ K, ∀ t ∈ Icc (0:ℝ) 1,
      Metric.closedBall (y + t • v) η ⊆ Ω) (k : Ambient d → ℝ)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (hp : ∀ x, 0 ≤ k x)
    (hn : ∫ x, k x = 1) (hs : tsupport k ⊆ Metric.closedBall 0 η) (u : H1 Ω) :
    (∫ y in K, ((Ω.indicator u.value ⋆ k) y - Ω.indicator (u.value : Ambient d → ℝ) y)^2) ≤
      η^2 * ∑ i, ‖u.grad i‖^2 := by
  apply mollify_error_of_translates hΩ k hk.continuous hc hp hn
  intro v hv
  have hnorm : ‖v‖ ≤ η := by
    simpa [Metric.mem_closedBall] using hs (subset_closure (Function.mem_support.mpr hv))
  have hneg : ‖-v‖ ≤ η := by simpa using hnorm
  have H := translate_bound hΩ u (-v) K hK.measurableSet η hη (hseg _ hneg)
  simpa only [sub_eq_add_neg] using H.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hneg 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

end Mo434986

namespace Mo434986

open Set Metric MeasureTheory Filter OMA.S_mo_434986
open scoped NNReal

structure InwardPatch {d : ℕ} (Ω : Set (Ambient d)) where
  piece : Set (Ambient d)
  radius : ℝ
  direction : Ambient d
  measurable_piece : MeasurableSet piece
  piece_sub : piece ⊆ Ω
  radius_pos : 0 < radius
  direction_le : ‖direction‖ ≤ 1
  compact_closure : IsCompact (closure piece)
  shift_mem : ∀ y ∈ closure piece, ∀ t ∈ Ioo 0 radius, y + t • direction ∈ Ω

theorem InwardPatch.shifted_compact {d : ℕ} {Ω : Set (Ambient d)} (P : InwardPatch Ω)
    (t : ℝ) : IsCompact ((fun y => y + t • P.direction) '' closure P.piece) :=
  P.compact_closure.image (continuous_id.add continuous_const)

theorem InwardPatch.segment_clearance {d : ℕ} {Ω : Set (Ambient d)} (P : InwardPatch Ω)
    (hΩ : IsOpen Ω) {δ t : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t) (ht : t < P.radius) :
    ∃ η > 0, ∀ y ∈ (fun z => z + δ • P.direction) '' P.piece, ∀ s ∈ Icc (0 : ℝ) 1,
      closedBall (y + s • ((t - δ) • P.direction)) η ⊆ Ω := by
  let k := (fun z : Ambient d × ℝ => z.1 + z.2 • P.direction) ''
    (closure P.piece ×ˢ Icc δ t)
  have hc : IsCompact k := (P.compact_closure.prod isCompact_Icc).image
    (continuous_fst.add (continuous_snd.smul continuous_const))
  have hk : k ⊆ Ω := by
    rintro _ ⟨⟨y, a⟩, ⟨hy, ha⟩, rfl⟩
    exact P.shift_mem y hy a ⟨hδ.trans_le ha.1, ha.2.trans_lt ht⟩
  obtain ⟨η, hη, hsub⟩ := hc.exists_cthickening_subset_open hΩ hk
  refine ⟨η, hη, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ s hs
  apply Subset.trans (closedBall_subset_cthickening (E := k) _ η) hsub
  refine ⟨(z, δ + s * (t - δ)), ⟨subset_closure hz, ?_⟩, ?_⟩
  · exact ⟨by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hδt)],
      by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hδt)]⟩
  · simp [add_smul, smul_smul, add_assoc]

def chartHorizontal {d : ℕ} (v : Ambient d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => v i.castSucc)

theorem chartHorizontal_continuous {d : ℕ} : Continuous (@chartHorizontal d) :=
  (PiLp.continuous_toLp _ _).comp (continuous_pi fun i => PiLp.continuous_apply _ _ i.castSucc)

theorem chartHorizontal_norm_le {d : ℕ} (v : Ambient d) : ‖chartHorizontal v‖ ≤ ‖v‖ := by
  have hh := EuclideanSpace.real_norm_sq_eq (chartHorizontal v)
  have hv := EuclideanSpace.real_norm_sq_eq v
  rw [Fin.sum_univ_castSucc] at hv
  change ‖chartHorizontal v‖ ^ 2 = ∑ i : Fin d, (v i.castSucc) ^ 2 at hh
  nlinarith [sq_nonneg (v (Fin.last d)), norm_nonneg v]

theorem boundary_inward_patch {d : ℕ} {Ω : Set (Ambient d)}
    (hΩ : IsBoundedLipschitzDomain Ω) (x : Ambient d) (hx : x ∈ frontier Ω) :
    ∃ (U : Set (Ambient d)) (P : InwardPatch Ω), IsOpen U ∧ x ∈ U ∧ P.piece = U ∩ Ω := by
  obtain ⟨q, r, L, g, hr, hL, hchart⟩ := hΩ.2.2.2 x hx
  let U := ball x (r / 4)
  let e := q.symm (EuclideanSpace.single (Fin.last d) 1)
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single]
  obtain ⟨G, hG, hEq⟩ := hL.extend_real
  let Z := fun y : Ambient d => q (y - x)
  have hZ : Continuous Z := q.continuous.comp (continuous_id.sub continuous_const)
  have hh (y : Ambient d) (hy : y ∈ ball x r) : chartHorizontal (Z y) ∈ ball 0 r := by
    rw [mem_ball, dist_zero_right]
    apply (chartHorizontal_norm_le _).trans_lt
    change ‖q (y - x)‖ < r
    rw [q.norm_map]
    exact (dist_eq_norm y x) ▸ mem_ball.mp hy
  have hc : IsClosed {y : Ambient d | G (chartHorizontal (Z y)) ≤ Z y (Fin.last d)} :=
    isClosed_le (hG.continuous.comp (chartHorizontal_continuous.comp hZ))
      ((PiLp.continuous_apply _ _ _).comp hZ)
  have hle : closure (U ∩ Ω) ⊆ {y | G (chartHorizontal (Z y)) ≤ Z y (Fin.last d)} := by
    apply closure_minimal _ hc
    rintro y ⟨hy, hyΩ⟩
    have hyr : y ∈ ball x r := (ball_subset_ball (by linarith : r / 4 ≤ r)) hy
    change G (chartHorizontal (Z y)) ≤ _
    rw [← hEq (hh y hyr)]
    exact ((hchart y hyr).mp hyΩ).le
  have hball : closure (U ∩ Ω) ⊆ closedBall x (r / 4) :=
    closure_minimal (fun _ hy => ball_subset_closedBall hy.1) isClosed_closedBall
  refine ⟨U, ⟨U ∩ Ω, r / 4, e, isOpen_ball.measurableSet.inter hΩ.1.measurableSet,
    inter_subset_right, by positivity, he.le, (hΩ.2.2.1.subset inter_subset_right).isCompact_closure,
    ?_⟩, isOpen_ball, mem_ball_self (by positivity), rfl⟩
  intro y hy t ht
  have hyx := mem_closedBall.mp (hball hy)
  have hby : y + t • e ∈ ball x r := by
    apply lt_of_le_of_lt (dist_triangle _ y x)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le, he, mul_one]
    linarith [ht.2]
  have htrans : Z (y + t • e) = Z y + t • EuclideanSpace.single (Fin.last d) 1 := by
    simp [Z, e]
    abel
  have hhor : chartHorizontal (Z (y + t • e)) = chartHorizontal (Z y) := by
    rw [htrans]
    ext i
    simp [chartHorizontal, EuclideanSpace.single, Fin.castSucc_ne_last]
  apply (hchart (y + t • e) hby).mpr
  change g (chartHorizontal (Z (y + t • e))) < Z (y + t • e) (Fin.last d)
  rw [hEq (hh _ hby), hhor, htrans]
  have hy' := hle hy
  change G (chartHorizontal (Z y)) ≤ Z y (Fin.last d) at hy'
  simpa [EuclideanSpace.single, PiLp.single_apply] using (lt_add_of_le_of_pos hy' ht.1)

theorem finite_inward_cover {d : ℕ} {Ω : Set (Ambient d)} (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ (n : ℕ) (P : Fin n → InwardPatch Ω), Ω ⊆ ⋃ j, (P j).piece := by
  classical
  choose U P hU hxU hP using fun x : frontier Ω => boundary_inward_patch hΩ x x.2
  have hc := hΩ.2.2.1.isCompact_closure
  obtain ⟨J, hJ⟩ := (hc.of_isClosed_subset isClosed_frontier frontier_subset_closure).elim_finite_subcover
    U hU (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  let V := ⋃ i ∈ J, U i
  have hV : IsOpen V := isOpen_biUnion fun i _ => hU i
  let K := closure Ω \ V
  have hK : IsClosed K := isClosed_closure.inter hV.isClosed_compl
  have hKΩ : K ⊆ Ω := by
    intro x hx
    by_contra hn
    exact hx.2 (hJ ⟨hx.1, fun h => hn (interior_subset h)⟩)
  let core : InwardPatch Ω :=
    { piece := K, radius := 1, direction := 0, measurable_piece := hK.measurableSet,
      piece_sub := hKΩ, radius_pos := one_pos, direction_le := by simp,
      compact_closure := by rw [hK.closure_eq]; exact hc.of_isClosed_subset hK sdiff_subset,
      shift_mem := by intro y hy t _; rw [hK.closure_eq] at hy; simpa using hKΩ hy }
  let patches : Option (↥J) → InwardPatch Ω := Option.elim' core fun i => P i.1
  let e := Fintype.equivFin (Option (↥J))
  refine ⟨_, fun j => patches (e.symm j), fun x hx => ?_⟩
  apply mem_iUnion.mpr
  by_cases hv : x ∈ V
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hv
    refine ⟨e (some ⟨i, hi⟩), ?_⟩
    simp only [Equiv.symm_apply_apply]
    change x ∈ (P i).piece
    exact (hP i).symm ▸ ⟨hxi, hx⟩
  · refine ⟨e none, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨subset_closure hx, hv⟩

theorem setIntegral_le_of_segment_clearance {d : ℕ} {Ω S : Set (Ambient d)} {v : Ambient d}
    {f : Ambient d → ℝ} {C : ℝ} (hC : 0 ≤ C) (hΩ : IsOpen Ω) (hS : MeasurableSet S)
    (hseg : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, y + t • v ∈ Ω)
    (h : ∀ T ⊆ S, MeasurableSet T → ∀ r > 0,
      (∀ y ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, closedBall (y + t • v) r ⊆ Ω) →
      (∫ y in T, f y) ≤ C) : (∫ y in S, f y) ≤ C := by
  by_cases hi : IntegrableOn f S
  swap
  · rw [integral_undef hi]
    exact hC
  let a (n : ℕ) := 1 / (n + 1 : ℝ)
  let A (n : ℕ) : Set (Ambient d) := {y | ∀ t : Icc (0 : ℝ) 1, ∀ z : (Ωᶜ : Set (Ambient d)),
      a n ≤ dist (z : Ambient d) (y + (t : ℝ) • v)}
  let T (n : ℕ) := S ∩ A n
  have hm (n : ℕ) : MeasurableSet (T n) := by
    refine hS.inter (IsClosed.measurableSet ?_)
    change IsClosed {y : Ambient d | ∀ t : Icc (0 : ℝ) 1, ∀ z : (Ωᶜ : Set (Ambient d)),
      a n ≤ dist (z : Ambient d) (y + (t : ℝ) • v)}
    simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_const.dist (continuous_id.add continuous_const))
  have hmono : Monotone T := by
    intro m n hmn y hy
    refine ⟨hy.1, fun t z => ?_⟩
    exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)).trans
      (hy.2 t z)
  have heq : ⋃ n, T n = S := by
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro y hy
    let B := (fun t : ℝ => y + t • v) '' Icc (0 : ℝ) 1
    have hc : IsCompact B := isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
    obtain ⟨r, hr, hB⟩ := hc.exists_cthickening_subset_open hΩ (image_subset_iff.mpr (hseg y hy))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    refine mem_iUnion.mpr ⟨n, hy, fun t z => hn.le.trans ?_⟩
    apply le_of_not_gt
    intro hz
    exact z.2 (hB (closedBall_subset_cthickening (mem_image_of_mem _ t.2 : y + (t : ℝ) • v ∈ B)
      r (mem_closedBall.mpr hz.le)))
  have htend := tendsto_setIntegral_of_monotone hm hmono (heq.symm ▸ hi)
  rw [heq] at htend
  apply le_of_tendsto htend (Eventually.of_forall fun n => ?_)
  apply h (T n) inter_subset_left (hm n) (a n / 2) (by dsimp [a]; positivity)
  intro y hy t ht z hz
  by_contra hn
  have hdist := hy.2 ⟨t, ht⟩ ⟨z, hn⟩
  have hp : 0 < a n := by dsimp [a]; positivity
  linarith [mem_closedBall.mp hz]

theorem InwardPatch.segment_mem {d : ℕ} {Ω : Set (Ambient d)} (P : InwardPatch Ω)
    {t : ℝ} (ht : t ∈ Ioo 0 P.radius) (y : Ambient d) (hy : y ∈ P.piece)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : y + s • (t • P.direction) ∈ Ω := by
  rcases hs.1.eq_or_lt with rfl | hspos
  · simpa using P.piece_sub hy
  rw [smul_smul]
  exact P.shift_mem _ (subset_closure hy) _ ⟨mul_pos hspos ht.1,
    (mul_le_of_le_one_left ht.1.le hs.2).trans_lt ht.2⟩

theorem compact_segment_clearance {d : ℕ} {Ω K : Set (Ambient d)} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hsub : K ⊆ Ω) : ∃ η > 0, ∀ v : Ambient d, ‖v‖ ≤ η →
    ∀ y ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, closedBall (y + s • v) η ⊆ Ω := by
  obtain ⟨r, hr, hΩr⟩ := hK.exists_cthickening_subset_open hΩ hsub
  refine ⟨r / 2, half_pos hr, fun v hv y hy s hs z hz => ?_⟩
  apply hΩr (closedBall_subset_cthickening hy r ?_)
  apply mem_closedBall.mpr
  have ha : dist (y + s • v) y ≤ r / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) hs.2).trans hv
  linarith [dist_triangle z (y + s • v) y, mem_closedBall.mp hz]

open scoped ContDiff

theorem InwardPatch.exists_mollifier_approx {d : ℕ} {Ω : Set (Ambient d)} (P : InwardPatch Ω)
    (hΩ : IsOpen Ω) (M : (Ambient d → ℝ) → DomainL2 Ω → Ambient d → ℝ)
    (hM : ∀ k : Ambient d → ℝ, ContDiff ℝ ∞ k → HasCompactSupport k →
      (∀ x, 0 ≤ k x) → (∫ x, k x) = 1 → ∀ w, MemLp (M k w) 2 volume)
    (hmaster : ∀ (u : H1 Ω) (v : Ambient d) (S : Set (Ambient d)), MeasurableSet S →
      ∀ r > 0, (∀ y ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, closedBall (y + s • v) r ⊆ Ω) →
      (∫ y in S, (Ω.indicator (u.value : Ambient d → ℝ) (y + v) -
        Ω.indicator (u.value : Ambient d → ℝ) y)^2) ≤ ‖v‖^2 * ∑ i, ‖u.grad i‖^2)
    (hinterior : ∀ (K : Set (Ambient d)), IsCompact K → K ⊆ Ω → ∀ η > 0,
      (∀ v : Ambient d, ‖v‖ ≤ η → ∀ y ∈ K, ∀ s ∈ Icc (0 : ℝ) 1,
        closedBall (y + s • v) η ⊆ Ω) →
      ∀ k : Ambient d → ℝ, ContDiff ℝ ∞ k → HasCompactSupport k → (∀ x, 0 ≤ k x) →
      (∫ x, k x) = 1 → tsupport k ⊆ closedBall 0 η → ∀ u : H1 Ω,
      (∫ y in K, (M k u.value y - Ω.indicator (u.value : Ambient d → ℝ) y)^2) ≤
        η^2 * ∑ i, ‖u.grad i‖^2)
    {ε : ℝ} (hε : 0 < ε) : ∃ (t : ℝ) (k : Ambient d → ℝ), ContDiff ℝ ∞ k ∧
      HasCompactSupport k ∧ ∀ u : H1 Ω, (∑ i, ‖u.grad i‖^2) ≤ 1 →
      (∫ y in P.piece, (u.value y - M k u.value (y + t • P.direction))^2) ≤ ε := by
  let t := min (P.radius / 2) (Real.sqrt ε / 2)
  have ht : t ∈ Ioo 0 P.radius :=
    ⟨lt_min (half_pos P.radius_pos) (half_pos (Real.sqrt_pos.mpr hε)),
      (min_le_left _ _).trans_lt (half_lt_self P.radius_pos)⟩
  let v := t • P.direction
  let K := (fun y => y + v) '' closure P.piece
  have hc : IsCompact K := P.shifted_compact t
  have hs : K ⊆ Ω := image_subset_iff.mpr (fun y hy => P.shift_mem _ hy _ ht)
  obtain ⟨b, hb, hclear⟩ := compact_segment_clearance hΩ hc hs
  let η := min b t
  have hη : 0 < η := lt_min hb ht.1
  have hηb : η ≤ b := min_le_left _ _
  let B : ContDiffBump (0 : Ambient d) := ⟨η/2, η, half_pos hη, half_lt_self hη⟩
  let k := B.normed volume
  have hk : ContDiff ℝ ∞ k := B.contDiff_normed
  have hkc : HasCompactSupport k := B.hasCompactSupport_normed
  have hkpos : ∀ x, 0 ≤ k x := B.nonneg_normed
  have hkn : (∫ x, k x) = 1 := B.integral_normed
  refine ⟨t, k, hk, hkc, fun u hu => ?_⟩
  let a := Ω.indicator (u.value : Ambient d → ℝ)
  let m := M k u.value
  let E := ∑ i, ‖u.grad i‖^2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha : MemLp a 2 volume := (memLp_indicator_iff_restrict hΩ.measurableSet).mpr (Lp.memLp u.value)
  have hm : MemLp m 2 volume := hM k hk hkc hkpos hkn u.value
  let e := fun y : Ambient d => y + v
  have he : MeasurePreserving e volume volume := measurePreserving_add_right volume v
  have hemb : MeasurableEmbedding e := measurableEmbedding_addRight v
  have hshift : (∫ y in P.piece, (a (e y) - a y)^2) ≤ ‖v‖^2 * E :=
    setIntegral_le_of_segment_clearance (mul_nonneg (sq_nonneg _) hE) hΩ P.measurable_piece
      (P.segment_mem ht) (fun T _ hT => hmaster u v T hT)
  have hi : (∫ y in K, (m y - a y)^2) ≤ η^2 * E :=
    hinterior K hc hs η hη (fun w hw y hy s hys =>
      (closedBall_subset_closedBall hηb).trans (hclear _ (hw.trans hηb) _ hy _ hys))
      k hk hkc hkpos hkn (by rw [show tsupport k = closedBall 0 η from B.tsupport_normed_eq]) u
  have hmoll : (∫ y in P.piece, (m (e y) - a (e y))^2) ≤ η^2 * E := by
    rw [← he.setIntegral_image_emb hemb (fun z => (m z - a z)^2)]
    apply le_trans _ hi
    exact setIntegral_mono_set (hm.sub ha).integrable_sq.integrableOn
      (Eventually.of_forall fun _ => sq_nonneg _) (image_mono subset_closure).eventuallyLE
  have hfirst : IntegrableOn (fun y => (a (e y) - a y)^2) P.piece :=
    ((ha.comp_measurePreserving he).sub ha).integrable_sq.integrableOn
  have hsecond : IntegrableOn (fun y => (m (e y) - a (e y))^2) P.piece :=
    ((hm.comp_measurePreserving he).sub (ha.comp_measurePreserving he)).integrable_sq.integrableOn
  have hnorm : ‖v‖ ≤ t := by
    rw [show v = t • P.direction from rfl, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_right ht.1.le P.direction_le
  have hev : ‖v‖^2 * E ≤ t^2 := by
    apply (mul_le_of_le_one_right (sq_nonneg _) hu).trans
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hei : η^2 * E ≤ t^2 := by
    apply (mul_le_of_le_one_right (sq_nonneg _) hu).trans
    exact pow_le_pow_left₀ hη.le (min_le_right _ _) 2
  have hsqt : t ≤ Real.sqrt ε / 2 := min_le_right _ _
  calc
    _ ≤ ∫ y in P.piece, 2 * (a (e y) - a y)^2 + 2 * (m (e y) - a (e y))^2 := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        ((hfirst.const_mul _).add (hsecond.const_mul _))
      filter_upwards [ae_restrict_mem P.measurable_piece] with y hy
      change (u.value y - m (e y))^2 ≤ 2 * (a (e y) - a y)^2 + 2 * (m (e y) - a (e y))^2
      have hay : a y = u.value y := indicator_of_mem (P.piece_sub hy) _
      rw [← hay]
      nlinarith only [sq_nonneg ((m (e y) - a (e y)) - (a (e y) - a y))]
    _ ≤ ε := by
      rw [integral_add (hfirst.const_mul _) (hsecond.const_mul _), integral_const_mul, integral_const_mul]
      nlinarith [hshift.trans hev, hmoll.trans hei, Real.sq_sqrt hε.le,
        mul_nonneg (show 0 ≤ Real.sqrt ε - 2*t by linarith) (show 0 ≤ Real.sqrt ε + 2*t by linarith [ht.1])]

end Mo434986

namespace Mo434986

open MeasureTheory Set Metric
open scoped InnerProductSpace ENNReal NNReal

lemma finiteMetricCode {X I : Type*} [PseudoMetricSpace X] (g : I → X)
    {s : Set X} (hs : TotallyBounded s) (hg : ∀ i, g i ∈ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : I → Fin n), ∀ i j, c i = c j → dist (g i) (g j) < ε := by
  classical
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp hs (ε / 2) (half_pos hε)
  choose a ha using fun i => mem_iUnion₂.mp (hcov (hg i))
  let := ht.fintype
  let code (i : I) : t := ⟨a i, (ha i).1⟩
  refine ⟨_, fun i => Fintype.equivFin t (code i), ?_⟩
  intro i j hij
  have he : a i = a j := congrArg Subtype.val ((Fintype.equivFin t).injective hij)
  have hi := (ha i).2
  have hj := (ha j).2
  rw [Metric.mem_ball] at hi hj
  rw [← he] at hj
  exact (dist_triangle_right _ _ _).trans_lt (by linarith)

lemma finiteKernelCode {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : I → H) (hf : ∀ i, ‖f i‖ ≤ 1) {s : Set H} (hs : TotallyBounded s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (code : I → Fin n), ∀ i j, code i = code j →
      ∀ x ∈ s, |⟪f i, x⟫_ℝ - ⟪f j, x⟫_ℝ| ≤ ε := by
  classical
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp hs (ε / 4) (by linarith)
  let := ht.fintype
  let g (i : I) (y : t) := ⟪f i, (y : H)⟫_ℝ
  let box : Set (t → ℝ) := Set.univ.pi (fun y : t => Metric.closedBall 0 ‖(y : H)‖)
  have hc : IsCompact box := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  have hg (i : I) : g i ∈ box := by
    intro y _
    simp only [mem_closedBall, dist_zero_right, g]
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hf i))
  obtain ⟨n, c, hc⟩ := finiteMetricCode g hc.totallyBounded hg (ε := ε / 2) (by linarith)
  refine ⟨n, c, fun i j h x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover hx)
  have hd : dist x y < ε / 4 := hxy
  have hsamp : dist (g i ⟨y,hy⟩) (g j ⟨y,hy⟩) < ε / 2 :=
    (dist_le_pi_dist _ _ _).trans_lt (hc i j h)
  have H (k : I) : dist ⟪f k,x⟫_ℝ ⟪f k,y⟫_ℝ ≤ dist x y := by
    rw [dist_eq_norm, ← inner_sub_right, dist_eq_norm]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hf k))
  have hfour := dist_triangle4_right ⟪f i,x⟫_ℝ ⟪f j,x⟫_ℝ ⟪f i,y⟫_ℝ ⟪f j,y⟫_ℝ
  change dist ⟪f i,y⟫_ℝ ⟪f j,y⟫_ℝ < _ at hsamp
  change dist ⟪f i,x⟫_ℝ ⟪f j,x⟫_ℝ ≤ _
  linarith [H i, H j]

lemma integral_le_sum_cover {X J : Type*} [MeasurableSpace X] {μ : Measure X}
    [Fintype J] (P : J → Set X) (hm : ∀ j, MeasurableSet (P j))
    (hc : ∀ᵐ x ∂μ, ∃ j, x ∈ P j) {g : X → ℝ} (hg : Integrable g μ)
    (hpos : ∀ x, 0 ≤ g x) : (∫ x, g x ∂μ) ≤ ∑ j, ∫ x in P j, g x ∂μ := by
  classical
  calc
    _ ≤ ∫ x, ∑ j, (P j).indicator g x ∂μ := by
      refine integral_mono_ae hg (integrable_finsetSum _ fun j _ => hg.indicator (hm j)) ?_
      filter_upwards [hc] with x hx
      obtain ⟨j, hj⟩ := hx
      calc
        g x = (P j).indicator g x := (indicator_of_mem hj _).symm
        _ ≤ _ := Finset.single_le_sum (f := fun i => (P i).indicator g x)
          (fun i _ => indicator_nonneg (fun z _ => hpos z) _) (Finset.mem_univ j)
    _ = _ := by
      rw [integral_finsetSum _ fun j _ => hg.indicator (hm j)]
      exact Finset.sum_congr rfl fun j _ => integral_indicator (hm j)

lemma l2_dist_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} (f g : Lp ℝ 2 μ) :
    dist f g ^ 2 = ∫ x, (f x - g x)^2 ∂μ := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f g] with x hx
  change ((f - g) x) * ((f - g) x) = _
  simp only [hx, Pi.sub_apply, sq]

lemma l2_integrable_dist_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} (f g : Lp ℝ 2 μ) :
    Integrable (fun x => (f x - g x)^2) μ := by
  have h := (Lp.memLp f).sub (Lp.memLp g)
  exact h.integrable_sq

lemma l2_local_kernel_bound {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {P : Set X} (hm : MeasurableSet P) (hP : IsCompact (closure P))
    {δ : ℝ} (hδ : 0 ≤ δ) (k : X → Lp ℝ 2 μ) (hk : Continuous k) (f g : Lp ℝ 2 μ)
    (hf : (∫ x in P, (f x - ⟪f, k x⟫_ℝ)^2 ∂μ) ≤ δ)
    (hg : (∫ x in P, (g x - ⟪g, k x⟫_ℝ)^2 ∂μ) ≤ δ)
    (hfg : ∀ x ∈ P, |⟪f, k x⟫_ℝ - ⟪g, k x⟫_ℝ| ≤ Real.sqrt δ) :
    (∫ x in P, (f x - g x)^2 ∂μ) ≤ 3 * (2 + μ.real univ) * δ := by
  let E (w : Lp ℝ 2 μ) (x : X) := (w x - ⟪w,k x⟫_ℝ)^2
  have hE (w : Lp ℝ 2 μ) : IntegrableOn (E w) P μ := by
    have hcont : Continuous fun x => ⟪w,k x⟫_ℝ := continuous_const.inner hk
    have hmem : MemLp (fun x => ⟪w,k x⟫_ℝ) 2 (μ.restrict P) :=
      (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2
        (((hcont.pow 2).continuousOn.integrableOn_compact hP).mono_set subset_closure)
    exact (((Lp.memLp w).restrict P).sub hmem).integrable_sq
  have hpoint : ∀ᵐ x ∂μ.restrict P, (f x - g x)^2 ≤ 3 * (E f x + E g x + δ) := by
    filter_upwards [ae_restrict_mem hm] with x hx
    have hs := sq_le_sq' (neg_le_of_abs_le (hfg x hx)) (le_of_max_le_left (hfg x hx))
    rw [Real.sq_sqrt hδ] at hs
    dsimp [E]
    nlinarith only [hs, sq_nonneg ((f x - ⟪f,k x⟫_ℝ) + (g x - ⟪g,k x⟫_ℝ)),
      sq_nonneg ((f x - ⟪f,k x⟫_ℝ) - (⟪f,k x⟫_ℝ - ⟪g,k x⟫_ℝ)),
      sq_nonneg ((g x - ⟪g,k x⟫_ℝ) + (⟪f,k x⟫_ℝ - ⟪g,k x⟫_ℝ))]
  calc
    _ ≤ ∫ x in P, 3 * (E f x + E g x + δ) ∂μ :=
      integral_mono_ae (l2_integrable_dist_sq f g).integrableOn
        (((hE f).add (hE g)).add (integrable_const δ) |>.const_mul 3) hpoint
    _ = 3 * ((∫ x in P, E f x ∂μ) + (∫ x in P, E g x ∂μ) + μ.real P * δ) := by
      rw [integral_const_mul, integral_add (f := fun x => E f x + E g x) ((hE f).add (hE g)) (integrable_const δ),
        integral_add (hE f) (hE g), integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
    _ ≤ _ := by
      change (∫ x in P, E f x ∂μ) ≤ δ at hf
      change (∫ x in P, E g x ∂μ) ≤ δ at hg
      nlinarith [mul_le_mul_of_nonneg_right (measureReal_mono (μ := μ) (subset_univ P)) hδ]

lemma totallyBounded_of_local_kernels {X : Type} {I : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {n : ℕ} (P : Fin n → Set X) (hm : ∀ j, MeasurableSet (P j))
    (hP : ∀ j, IsCompact (closure (P j))) (hcov : ∀ᵐ x ∂μ, ∃ j, x ∈ P j)
    (f : I → Lp ℝ 2 μ) (hf : ∀ i, ‖f i‖ ≤ 1)
    (ha : ∀ δ > 0, ∀ j, ∃ k : X → Lp ℝ 2 μ, Continuous k ∧
      ∀ i, (∫ x in P j, (f i x - ⟪f i,k x⟫_ℝ)^2 ∂μ) ≤ δ) :
    TotallyBounded (range f) := by
  classical
  apply Metric.totallyBounded_of_finite_discretization
  intro ε hε
  let C := 3 * (2 + μ.real univ)
  have hC : 0 < C := by dsimp [C]; positivity
  let δ := ε^2 / ((n + 1 : ℝ) * C)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  choose k hk ha using ha δ hδ
  let S := ⋃ j, k j '' closure (P j)
  have hs : IsCompact S := isCompact_iUnion fun j => (hP j).image (hk j)
  obtain ⟨m, code, hcode⟩ := finiteKernelCode f hf hs.totallyBounded (Real.sqrt_pos.mpr hδ)
  let idx (u : range f) : I := u.2.choose
  have hidx (u : range f) : f (idx u) = u.1 := u.2.choose_spec
  refine ⟨Fin m, inferInstance, fun u => code (idx u), ?_⟩
  intro u v huv
  let i := idx u
  let l := idx v
  have hl (j : Fin n) : (∫ x in P j, (f i x - f l x)^2 ∂μ) ≤ C * δ := by
    apply l2_local_kernel_bound (hm j) (hP j) hδ.le (k j) (hk j) _ _ (ha j i) (ha j l)
    exact fun x hx => hcode _ _ huv _ (mem_iUnion_of_mem j (mem_image_of_mem _ (subset_closure hx)))
  have hsq : dist (f i) (f l) ^ 2 ≤ n * (C * δ) := by
    rw [l2_dist_sq]
    refine (integral_le_sum_cover P hm hcov (l2_integrable_dist_sq _ _) (fun _ => sq_nonneg _)).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hl j)
  have hmul : ((n : ℝ) + 1) * C * δ = ε ^ 2 := by
    dsimp [δ]
    field_simp
  have hac : n * (C * δ) < ε ^ 2 := by nlinarith [mul_pos hC hδ]
  change dist u.1 v.1 < ε
  rw [← hidx u, ← hidx v]
  change dist (f i) (f l) < ε
  nlinarith [dist_nonneg (x := f i) (y := f l)]

open OMA.S_mo_434986 BoundedContinuousFunction
open scoped ContDiff

lemma translated_kernel_field {d : ℕ} (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (k : Ambient d → ℝ) (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) :
    ∃ K : Ambient d → Lp ℝ 2 μ, Continuous K ∧ ∀ u x,
      ⟪u,K x⟫_ℝ = ∫ y, u y * k (x-y) ∂μ := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hk (by simp)
  let b := ofCompactSupport k hk.continuous hc
  let shift (x : Ambient d) : Ambient d →ᵇ ℝ := b.compContinuous ⟨fun y => x-y, continuous_const.sub continuous_id⟩
  have hs : LipschitzWith L shift := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    apply (BoundedContinuousFunction.dist_le (by positivity)).2
    intro y
    change dist (k (x-y)) (k (z-y)) ≤ _
    simpa only [dist_sub_right] using hL.dist_le_mul (x-y) (z-y)
  let T := BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ
  refine ⟨fun x => T (shift x), T.continuous.comp hs.continuous, ?_⟩
  intro u x
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 μ ℝ (shift x)] with y hy
  change (T (shift x)) y * u y = _
  change T (shift x) y = k (x-y) at hy
  rw [hy, mul_comm]

lemma totallyBounded_of_local_mollification {d n : ℕ} {Ω : Set (Ambient d)}
    (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) {I : Type*}
    (f : I → DomainL2 Ω) (hf : ∀ i, ‖f i‖ ≤ 1) (P : Fin n → Set (Ambient d))
    (hm : ∀ j, MeasurableSet (P j)) (hs : ∀ j, P j ⊆ Ω)
    (hP : ∀ j, IsCompact (closure (P j))) (hcov : Ω ⊆ ⋃ j, P j)
    (ha : ∀ δ > 0, ∀ j, ∃ (v : Ambient d) (k : Ambient d → ℝ),
      ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧ ∀ i,
      (∫ x in P j, (f i x - ∫ y, f i y * k (x+v-y) ∂domainMeasure Ω)^2) ≤ δ) :
    TotallyBounded (range f) := by
  let : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_restrict.mpr (hb.measure_lt_top).ne
  have hcov' : ∀ᵐ x ∂domainMeasure Ω, ∃ j, x ∈ P j :=
    (ae_restrict_mem hΩ).mono fun _ hx => mem_iUnion.mp (hcov hx)
  apply totallyBounded_of_local_kernels P hm hP hcov' f hf
  intro δ hδ j
  obtain ⟨v, k, hk, hc, he⟩ := ha δ hδ j
  obtain ⟨K, hK, hinner⟩ := translated_kernel_field (domainMeasure Ω) k hk hc
  refine ⟨fun x => K (x+v), hK.comp (continuous_id.add continuous_const), fun i => ?_⟩
  simp_rw [hinner (f i)]
  simpa only [domainMeasure, Measure.restrict_restrict_of_subset (hs j)] using he i

end Mo434986

namespace Mo434986

open Set Metric MeasureTheory OMA.S_mo_434986
open scoped InnerProductSpace ContDiff Convolution

lemma compact_graph_projection {d : ℕ} {Ω : Set (Ambient d)} (hΩ : IsBoundedLipschitzDomain Ω)
    (J : graph Ω →L[ℝ] DomainL2 Ω) (hJ : ∀ z, J z = z.1 0) : IsCompactOperator J := by
  obtain ⟨n, P, hcov⟩ := finite_inward_cover hΩ
  let B := closedBall (0 : graph Ω) 1
  let F (z : B) : DomainL2 Ω := (ofGraph z.1).value
  have hz (z : B) : ‖z.1‖ ≤ 1 := by
    have ht : dist z.1 0 ≤ 1 := z.2
    rwa [dist_zero_right] at ht
  have hF (z : B) : ‖F z‖ ≤ 1 := (PiLp.norm_apply_le z.1.1 0).trans (hz z)
  have he (z : B) : ∑ i, ‖(ofGraph z.1).grad i‖ ^ 2 ≤ 1 := by
    have H := graph_inner z.1 z.1
    simp only [real_inner_self_eq_norm_sq] at H
    change ∑ i : Fin (d+1), ‖z.1.1 i.succ‖ ^ 2 ≤ 1
    nlinarith [sq_nonneg ‖z.1.1 0‖, sq_le_sq' (by linarith [norm_nonneg z.1] : -(1:ℝ) ≤ ‖z.1‖) (hz z)]
  have htb : TotallyBounded (range F) := by
    apply totallyBounded_of_local_mollification hΩ.1.measurableSet hΩ.2.2.1 F hF
      (fun j => (P j).piece) (fun j => (P j).measurable_piece) (fun j => (P j).piece_sub)
      (fun j => (P j).compact_closure) hcov
    intro δ hδ j
    obtain ⟨t, k, hk, hc, hE⟩ := (P j).exists_mollifier_approx hΩ.1 (fun k w => Ω.indicator w ⋆ k)
      (memLp_mollify hΩ.1.measurableSet) (translate_bound hΩ.1.measurableSet)
      (interior_mollify_bound hΩ.1.measurableSet) hδ
    refine ⟨t • (P j).direction, k, hk, hc, fun z => ?_⟩
    simpa only [mollify_eq hΩ.1.measurableSet] using hE (ofGraph z.1) (he z)
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall J.toLinearMap zero_lt_one).mpr
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  apply htb.subset
  rintro _ ⟨z, hz', rfl⟩
  exact ⟨⟨z, hz'⟩, (hJ z).symm⟩

end Mo434986

theorem OMA.solution : type_of% @OMA.S_mo_434986.main := by
  intro d Ω hΩ f μ _
  let J : Mo434986.graph Ω →L[ℝ] OMA.S_mo_434986.DomainL2 Ω :=
    (PiLp.proj 2 (fun _ : Fin (d+2) => OMA.S_mo_434986.DomainL2 Ω) 0).comp (Mo434986.graph Ω).subtypeL
  exact Mo434986.alternative_of_compact J (fun _ => rfl)
    (Mo434986.compact_graph_projection hΩ J (fun _ => rfl)) μ f
