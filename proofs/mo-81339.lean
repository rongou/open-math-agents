import OMAStatements.S_mo_81339

/-
Crux. For every n k : ℕ and every smooth n-dimensional manifold M with
model Euclidean n, let e : M → Euclidean (k + 1) be a smooth embedding.
Let U ⊆ Euclidean (k + 1) be open, and let r be smooth on U with
r(U) ⊆ range e and r(e q) = e q whenever e q ∈ U.
For every p : M and a ∈ (extChartAt (euclideanModel n) p).target, put
c = extChartAt (euclideanModel n) p, f = e ∘ c.symm, and x = f a.
Suppose x ∈ U. Let s be any Euclidean coordinate lift of r near x,
meaning s x = a and f (s z) = r z near x. Suppose s is smooth near x
and s (f b) = b near a. For every w : Euclidean n → Euclidean n
smooth at a and every y : Euclidean n with w a = y, the map
  z ↦ fderiv ℝ f (s z) (w (s z) - y) + (z - r z)
has derivative determinant at x equal to the derivative determinant of w at a.
This applies to degenerate zeros by taking a small regular chart value y,
using cutoff perturbations and invariance of the regional degree.
-/

open Set MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace OMA.S_mo_81339

abbrev Coordinates (n : ℕ) := Fin n → ℝ

def axis {n : ℕ} (i : Fin n) : Coordinates n := Pi.single i 1

private theorem tooManyVectors {n : ℕ}
    (α : Coordinates n [⋀^Fin (n + 1)]→L[ℝ] ℝ) : α = 0 := by
  ext v
  apply α.toAlternatingMap.map_linearDependent
  intro h
  have hn := h.fintype_card_le_finrank
  simpa using hn

private theorem two_le_smooth : (2 : ℕ∞ω) ≤ ∞ := by
  change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
  exact WithTop.coe_le_coe.mpr le_top

private theorem pullbackClosed {n : ℕ}
    {H : Coordinates (n + 1) → Coordinates n}
    {α : Coordinates n → Coordinates n [⋀^Fin n]→L[ℝ] ℝ} {x : Coordinates (n + 1)}
    (hH : ContDiffAt ℝ ∞ H x) (hα : DifferentiableAt ℝ α (H x)) :
    extDeriv (fun y ↦ (α (H y)).compContinuousLinearMap (fderiv ℝ H y)) x = 0 := by
  rw [extDeriv_pullback hα (hH.of_le two_le_smooth) (by simp)]
  rw [tooManyVectors (extDeriv α (H x))]
  rfl

def faceComponent {n : ℕ}
    (β : Coordinates (n + 1) → Coordinates (n + 1) [⋀^Fin n]→L[ℝ] ℝ)
    (i : Fin (n + 1)) (x : Coordinates (n + 1)) : ℝ :=
  (-1 : ℝ) ^ i.val * β x (i.removeNth axis)

private theorem divergence_faceComponent {n : ℕ}
    {β : Coordinates (n + 1) → Coordinates (n + 1) [⋀^Fin n]→L[ℝ] ℝ}
    {x : Coordinates (n + 1)} (hβ : DifferentiableAt ℝ β x) :
    (∑ i, fderiv ℝ (faceComponent β i) x (axis i)) = extDeriv β x axis := by
  rw [extDeriv_apply hβ]
  apply Finset.sum_congr rfl
  intro i _
  have hd : DifferentiableAt ℝ (fun y ↦ β y (i.removeNth axis)) x :=
    hβ.continuousAlternatingMap_apply_const _
  change fderiv ℝ (fun y ↦ (-1 : ℝ) ^ i.val * β y (i.removeNth axis)) x (axis i) = _
  rw [fderiv_const_mul hd, ContinuousLinearMap.smul_apply]
  simp [zsmul_eq_mul]

private theorem integral_faceComponent_eq {n : ℕ}
    (β : Coordinates (n + 1) → Coordinates (n + 1) [⋀^Fin n]→L[ℝ] ℝ)
    (a b : Coordinates (n + 1)) (hab : a ≤ b)
    (hβ : ∀ x ∈ Icc a b, DifferentiableAt ℝ β x)
    (hclosed : ∀ x ∈ Icc a b, extDeriv β x = 0)
    (hside : ∀ i : Fin (n + 1), i ≠ 0 →
      ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        β (i.insertNth (a i) y) = 0 ∧ β (i.insertNth (b i) y) = 0) :
    (∫ y in Icc (a ∘ Fin.succAbove 0) (b ∘ Fin.succAbove 0),
      faceComponent β 0 (Fin.insertNth 0 (b 0) y)) =
    ∫ y in Icc (a ∘ Fin.succAbove 0) (b ∘ Fin.succAbove 0),
      faceComponent β 0 (Fin.insertNth 0 (a 0) y) := by
  let div : Coordinates (n + 1) → ℝ :=
    fun x ↦ ∑ i, fderiv ℝ (faceComponent β i) x (axis i)
  have hzero : EqOn div 0 (Icc a b) := by
    intro x hx
    change (∑ i, fderiv ℝ (faceComponent β i) x (axis i)) = 0
    rw [divergence_faceComponent (hβ x hx), hclosed x hx]
    rfl
  have hint : IntegrableOn div (Icc a b) :=
    (integrableOn_zero : IntegrableOn (0 : Coordinates (n + 1) → ℝ) (Icc a b)).congr_fun
      hzero.symm measurableSet_Icc
  have hcomp (x) (hx : x ∈ Icc a b) (i) :
      DifferentiableAt ℝ (faceComponent β i) x :=
    ((hβ x hx).continuousAlternatingMap_apply_const (i.removeNth axis)).const_mul _
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' a b hab (faceComponent β)
    (fun i x ↦ fderiv ℝ (faceComponent β i) x) ∅ countable_empty
    (fun i x hx ↦ (hcomp x hx i).continuousAt.continuousWithinAt)
    (fun x hx i ↦ (hcomp x
      (show x ∈ Icc a b from
        ⟨fun j ↦ (hx.1 j (mem_univ j)).1.le, fun j ↦ (hx.1 j (mem_univ j)).2.le⟩) i).hasFDerivAt)
    hint
  change (∫ x in Icc a b, div x) = _ at hdiv
  rw [setIntegral_congr_fun measurableSet_Icc hzero, Pi.zero_def, integral_zero] at hdiv
  rw [Finset.sum_eq_single 0] at hdiv
  · exact sub_eq_zero.mp hdiv.symm
  · intro i _ hi
    have hz (c : ℝ) (hc : ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
         β (i.insertNth c y) = 0) :
        (∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          faceComponent β i (i.insertNth c y)) = 0 := by
      rw [setIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Icc]
      · exact integral_zero _ _
      · intro y hy
        simp [faceComponent, hc y hy]
    rw [hz (b i) fun y hy ↦ (hside i hi y hy).2, hz (a i) fun y hy ↦ (hside i hi y hy).1, sub_zero]
  · simp


def coordinateVolume (n : ℕ) : Coordinates n [⋀^Fin n]→L[ℝ] ℝ where
  toAlternatingMap := Matrix.detRowAlternating
  cont := continuous_id.matrix_det

private theorem coordinateVolume_apply {n : ℕ} (A : Coordinates n →L[ℝ] Coordinates n) :
    coordinateVolume n (fun i ↦ A (axis i)) = A.det := by
  change Matrix.det (Matrix.of (fun i j ↦ A (axis i) j)) = LinearMap.det A.toLinearMap
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n)) A.toLinearMap, ← Matrix.det_transpose]
  congr 1

private theorem continuous_tail {n : ℕ} : Continuous (Fin.tail : Coordinates (n + 1) → Coordinates n) :=
  continuous_pi fun i ↦ continuous_apply i.succ

def insertTime {n : ℕ} (t : ℝ) : Coordinates n → Coordinates (n + 1) := fun x ↦ Fin.cons t x

def insertSpace (n : ℕ) : Coordinates n →L[ℝ] Coordinates (n + 1) where
  toFun x := Fin.cons 0 x
  map_add' x y := by ext i; cases i using Fin.cases <;> simp
  map_smul' r x := by ext i; cases i using Fin.cases <;> simp
  cont := continuous_pi fun i ↦ by
    cases i using Fin.cases
    · exact continuous_const
    · exact continuous_apply _

private theorem hasFDerivAt_insertTime {n : ℕ} (t : ℝ) (x : Coordinates n) :
    HasFDerivAt (insertTime t) (insertSpace n) x := by
  have heq : (fun z ↦ (Fin.cons t (0 : Coordinates n)) + insertSpace n z) = insertTime t := by
    funext y i
    cases i using Fin.cases <;> simp [insertTime, insertSpace]
  rw [← heq]
  exact (insertSpace n).hasFDerivAt.const_add (Fin.cons t 0)

def pullbackVolume {n : ℕ} (H : Coordinates (n + 1) → Coordinates n) (φ : Coordinates n → ℝ)
    (x : Coordinates (n + 1)) : Coordinates (n + 1) [⋀^Fin n]→L[ℝ] ℝ :=
  (φ (H x) • coordinateVolume n).compContinuousLinearMap (fderiv ℝ H x)

private theorem faceComponent_pullbackVolume {n : ℕ}
    {H : Coordinates (n + 1) → Coordinates n} {φ : Coordinates n → ℝ}
    {t : ℝ} {y : Coordinates n} (hH : DifferentiableAt ℝ H (Fin.cons t y)) :
    faceComponent (pullbackVolume H φ) 0 (Fin.cons t y) =
      φ (H (Fin.cons t y)) * (fderiv ℝ (H ∘ Fin.cons t) y).det := by
  have hf := (hH.hasFDerivAt.comp y (hasFDerivAt_insertTime t y)).fderiv
  change fderiv ℝ (H ∘ Fin.cons t) y = _ at hf
  rw [hf, ← coordinateVolume_apply]
  simp only [faceComponent, Fin.val_zero, pow_zero, one_mul, Fin.removeNth_zero,
    pullbackVolume, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
  congr 1
  apply congrArg (coordinateVolume n)
  funext i
  apply congrArg (fderiv ℝ H (Fin.cons t y))
  funext j
  cases j using Fin.cases <;> simp [axis, Fin.tail, insertSpace, Pi.single_apply]

private theorem pullbackVolume_zero {n : ℕ}
    {H : Coordinates (n + 1) → Coordinates n} {φ : Coordinates n → ℝ}
    {x : Coordinates (n + 1)} (hφ : φ (H x) = 0) : pullbackVolume H φ x = 0 := by
  ext v
  simp [pullbackVolume, hφ]


private theorem integral_pullbackVolume_eq {n : ℕ} {K : Set (Coordinates n)}
    {H : Coordinates (n + 1) → Coordinates n} {φ : Coordinates n → ℝ}
    (hK : IsCompact K) (hφ : Differentiable ℝ φ)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, ContDiffAt ℝ ∞ H (Fin.cons t y))
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ frontier K, H (Fin.cons t y) ∉ tsupport φ) :
    (∫ y in K, φ (H (Fin.cons 1 y)) * (fderiv ℝ (H ∘ Fin.cons 1) y).det) =
      ∫ y in K, φ (H (Fin.cons 0 y)) * (fderiv ℝ (H ∘ Fin.cons 0) y).det := by
  classical
  let β : Coordinates (n + 1) → Coordinates (n + 1) [⋀^Fin n]→L[ℝ] ℝ :=
    fun x ↦ if Fin.tail x ∈ K then pullbackVolume H φ x else 0
  have hform (x : Coordinates (n + 1)) (ht : x 0 ∈ Icc (0 : ℝ) 1) :
      DifferentiableAt ℝ β x ∧ extDeriv β x = 0 := by
    have heqZero (heq : β =ᶠ[𝓝 x] 0) :
        DifferentiableAt ℝ β x ∧ extDeriv β x = 0 :=
      by
        have hd : DifferentiableAt ℝ (0 : Coordinates (n + 1) →
            Coordinates (n + 1) [⋀^Fin n]→L[ℝ] ℝ) x := differentiableAt_const _
        refine ⟨hd.congr_of_eventuallyEq heq, heq.extDeriv_eq.trans ?_⟩
        ext v
        change ContinuousAlternatingMap.alternatizeUncurryFin
          (fderiv ℝ (fun _ : Coordinates (n + 1) ↦
            (0 : Coordinates (n + 1) [⋀^Fin n]→L[ℝ] ℝ)) x) v = 0
        rw [show (fun _ : Coordinates (n + 1) => (0 : Coordinates (n + 1) [⋀^Fin n]→L[ℝ] ℝ)) = Function.const _ 0 from rfl, fderiv_const]
        simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    by_cases hk : Fin.tail x ∈ K
    · have hHx : ContDiffAt ℝ ∞ H x := Fin.cons_self_tail x ▸ hH (x 0) ht (Fin.tail x) hk
      by_cases hi : Fin.tail x ∈ interior K
      · have heq : β =ᶠ[𝓝 x] pullbackVolume H φ := by
          filter_upwards [continuous_tail.continuousAt.preimage_mem_nhds
            (isOpen_interior.mem_nhds hi)] with x' hx'
          exact if_pos (interior_subset hx')
        have hα : ∀ z : Coordinates n, DifferentiableAt ℝ
            (fun z' ↦ φ z' • coordinateVolume n) z :=
          fun z ↦ (hφ z).smul (differentiableAt_const _)
        have hdf : DifferentiableAt ℝ (fderiv ℝ H) x :=
          (hHx.fderiv_right (m := 1) two_le_smooth).differentiableAt one_ne_zero
        have hpb : DifferentiableAt ℝ (pullbackVolume H φ) x :=
          ((hα (H x)).comp x (hHx.differentiableAt (by simp))).continuousAlternatingMapCompContinuousLinearMap hdf
        exact ⟨hpb.congr_of_eventuallyEq heq, heq.extDeriv_eq.trans (pullbackClosed hHx (hα _))⟩
      · have hfront : Fin.tail x ∈ frontier K := ⟨subset_closure hk, hi⟩
        have hout : H x ∉ tsupport φ := Fin.cons_self_tail x ▸ havoid (x 0) ht _ hfront
        apply heqZero
        filter_upwards [hHx.continuousAt.preimage_mem_nhds ((isClosed_tsupport φ).isOpen_compl.mem_nhds hout)]
          with x' hx'
        have hz : φ (H x') = 0 := by
          by_contra hn
          exact (show H x' ∉ tsupport φ from hx') (subset_closure hn)
        simp [β, pullbackVolume_zero hz]
    · apply heqZero
      filter_upwards [continuous_tail.continuousAt.preimage_mem_nhds
        (hK.isClosed.isOpen_compl.mem_nhds hk)] with x' hx'
      exact if_neg hx'
  obtain ⟨R, hR, hbox⟩ := hK.isBounded.subset_ball_lt 0 0
  have bound (x : Coordinates n) (hx : x ∈ K) (i : Fin n) : |x i| < R := by
    have hn : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hbox hx
    exact (norm_le_pi_norm x i).trans_lt hn
  let lower : Coordinates (n + 1) := Fin.cons 0 fun _ ↦ -R
  let upper : Coordinates (n + 1) := Fin.cons 1 fun _ ↦ R
  let box : Set (Coordinates n) := Icc (fun _ ↦ -R) (fun _ ↦ R)
  have hab : lower ≤ upper := by
    intro i
    cases i using Fin.cases
    · norm_num [lower, upper]
    · simpa [lower, upper] using (neg_le_self hR.le)
  have ht (x : Coordinates (n + 1)) (hx : x ∈ Icc lower upper) :
      x 0 ∈ Icc (0 : ℝ) 1 := ⟨hx.1 0, hx.2 0⟩
  have hside (i : Fin (n + 1)) (hi : i ≠ 0) (c : ℝ) (hc : |c| = R)
      (y : Coordinates n) : β (i.insertNth c y) = 0 := by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    apply if_neg
    intro hy
    have h := bound _ hy j
    change |(@Fin.insertNth n (fun _ ↦ ℝ) j.succ c y) j.succ| < R at h
    rw [Fin.insertNth_apply_same, hc] at h
    exact (lt_irrefl R h)
  have hflux := integral_faceComponent_eq β lower upper hab
    (fun x hx ↦ (hform x (ht x hx)).1) (fun x hx ↦ (hform x (ht x hx)).2)
    (fun i hi y _ ↦ ⟨hside i hi (lower i) (by
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
      simp [lower, abs_of_pos hR]) y,
      hside i hi (upper i) (by
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
        simp [upper, abs_of_pos hR]) y⟩)
  have hKbox : K ⊆ box := fun y hy ↦
    ⟨fun j ↦ (abs_lt.mp (bound y hy j)).1.le, fun j ↦ (abs_lt.mp (bound y hy j)).2.le⟩
  have hface (t : ℝ) (htt : t ∈ Icc (0 : ℝ) 1) :
      (∫ y in box, faceComponent β 0 (Fin.cons t y)) =
        ∫ y in K, φ (H (Fin.cons t y)) * (fderiv ℝ (H ∘ Fin.cons t) y).det := by
    have hz (y : Coordinates n) (hy : y ∉ K) :
        faceComponent β 0 (Fin.cons t y) = 0 := by
      simp [faceComponent, β, hy]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (show MeasurableSet box from measurableSet_Icc) hKbox (fun y hy ↦ hz y hy.2)]
    apply setIntegral_congr_fun hK.isClosed.measurableSet
    intro y hy
    have hb : β (Fin.cons t y) = pullbackVolume H φ (Fin.cons t y) := by simp [β, hy]
    simpa only [faceComponent, hb] using
      (faceComponent_pullbackVolume (φ := φ) ((hH t htt y hy).differentiableAt (by simp)))
  change (∫ y in box, faceComponent β 0 (@Fin.insertNth n (fun _ ↦ ℝ) 0 1 y)) =
    ∫ y in box, faceComponent β 0 (@Fin.insertNth n (fun _ ↦ ℝ) 0 0 y) at hflux
  simp only [Fin.insertNth_zero'] at hflux
  rw [hface 1 (by norm_num), hface 0 (by norm_num)] at hflux
  exact hflux


def zeroFiber {n : ℕ} (K : Set (Coordinates n)) (f : Coordinates n → Coordinates n) :
    Set (Coordinates n) := {x ∈ K | f x = 0}

def detSign (d : ℝ) : ℤ := if d < 0 then -1 else 1

private theorem inversePatch {n : ℕ} {f : Coordinates n → Coordinates n} {x : Coordinates n}
    (hf : ContDiffAt ℝ ∞ f x) (hd : (fderiv ℝ f x).det ≠ 0) :
    ∃ P : OpenPartialHomeomorph (Coordinates n) (Coordinates n), x ∈ P.source ∧ ⇑P = f := by
  let b := Pi.basisFun ℝ (Fin n)
  have hu : IsUnit (LinearMap.toMatrix b b (fderiv ℝ f x).toLinearMap).det :=
    isUnit_iff_ne_zero.mpr (by rwa [LinearMap.det_toMatrix])
  let A := (LinearEquiv.ofIsUnitDet hu).toContinuousLinearEquiv
  have hA : HasFDerivAt f (A : Coordinates n →L[ℝ] Coordinates n) x :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  exact ⟨hf.toOpenPartialHomeomorph f hA (by simp), hf.mem_toOpenPartialHomeomorph_source hA _,
    hf.toOpenPartialHomeomorph_coe hA _⟩

private theorem regularFiberIntegral {n : ℕ} {K : Set (Coordinates n)}
    {f : Coordinates n → Coordinates n}
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (hinter : zeroFiber K f ⊆ interior K)
    (hreg : ∀ x ∈ zeroFiber K f, (fderiv ℝ f x).det ≠ 0) :
    (zeroFiber K f).Finite ∧
    ∃ V : Set (Coordinates n), IsOpen V ∧ 0 ∈ V ∧
      ∀ φ : Coordinates n → ℝ, Continuous φ → Function.support φ ⊆ V →
        (∫ x in K, φ (f x) * (fderiv ℝ f x).det) =
          (∑ᶠ x : zeroFiber K f, detSign (fderiv ℝ f x.1).det : ℤ) * (∫ y, φ y) := by
  classical
  let F := zeroFiber K f
  have hcont : ContinuousOn f K := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hcompF : IsCompact F := by
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let fK : K → Coordinates n := fun x ↦ f x
    have hc : Continuous fK := continuousOn_iff_continuous_restrict.mp hcont
    have hcompact : IsCompact (fK ⁻¹' ({0} : Set (Coordinates n))) :=
      (isClosed_singleton.preimage hc).isCompact
    convert hcompact.image continuous_subtype_val using 1
    ext x
    constructor
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
    · rintro ⟨⟨x, hx⟩, heq, rfl⟩
      exact ⟨hx, heq⟩
  have hinv (x : F) : ∃ P : OpenPartialHomeomorph (Coordinates n) (Coordinates n),
      x.1 ∈ P.source ∧ ⇑P = f := inversePatch (hf x x.2.1) (hreg x x.2)
  have hdiscrete : IsDiscrete F :=
    IsDiscrete.of_openPartialHomeomorph f (fun _ hx ↦ hx.2) (fun x hx ↦ hinv ⟨x, hx⟩)
  have hfin := hcompF.finite hdiscrete
  refine ⟨hfin, ?_⟩
  letI : Fintype F := hfin.fintype
  choose P hP using hinv
  obtain ⟨W, hW, hdisj⟩ := hfin.t2_separation
  let D (x : Coordinates n) : ℝ := (fderiv ℝ f x).det
  have hD (x : Coordinates n) (hx : x ∈ K) : ContinuousAt D x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hf x hx).fderiv_right (m := 1) two_le_smooth).continuousAt
  have hsign (x : F) : ∀ᶠ y in 𝓝 x.1, detSign (D y) = detSign (D x) := by
    by_cases h : D x < 0
    · filter_upwards [(hD x x.2.1).preimage_mem_nhds (Iio_mem_nhds h)] with y hy
      exact if_pos hy |>.trans (if_pos h).symm
    · have hp : 0 < D x := lt_of_le_of_ne (le_of_not_gt h) (hreg x x.2).symm
      filter_upwards [(hD x x.2.1).preimage_mem_nhds (Ioi_mem_nhds hp)] with y hy
      exact if_neg (not_lt_of_gt hy) |>.trans (if_neg h).symm
  have hs (x : F) : ∃ U : Set (Coordinates n), x.1 ∈ U ∧ IsOpen U ∧
      U ⊆ W x ∩ (P x).source ∩ interior K ∧ ∀ y ∈ U, detSign (D y) = detSign (D x) := by
    have hm := Filter.inter_mem
      ((((hW x).2.inter (P x).open_source).inter isOpen_interior).mem_nhds
        ⟨⟨(hW x).1, (hP x).1⟩, hinter x.2⟩) (hsign x)
    obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp hm
    exact ⟨U, hx, ho, fun y hy ↦ (hU hy).1, fun y hy ↦ (hU hy).2⟩
  choose U hU using hs
  let union := ⋃ x : F, U x
  have hsub (x : F) : U x ⊆ K := (hU x).2.2.1.trans (inter_subset_right.trans interior_subset)
  have hUnion : union ⊆ K := iUnion_subset hsub
  have hcc : IsCompact (K \ union) :=
    hK.inter_right (isOpen_iUnion fun x ↦ (hU x).2.1).isClosed_compl
  let V := (f '' (K \ union))ᶜ ∩ ⋂ x : F, f '' U x
  refine ⟨V, ?_, ?_, ?_⟩
  · apply ((hcc.image_of_continuousOn (hcont.mono sdiff_subset)).isClosed.isOpen_compl).inter
    apply isOpen_iInter_of_finite
    intro x
    rw [← (hP x).2]
    exact (P x).isOpen_image_of_subset_source (hU x).2.1
      ((hU x).2.2.1.trans (inter_subset_left.trans inter_subset_right))
  · refine ⟨?_, mem_iInter.mpr fun x ↦ ⟨x, (hU x).1, x.2.2⟩⟩
    rintro ⟨x, hx, heq⟩
    exact hx.2 (mem_iUnion_of_mem (⟨x, hx.1, heq⟩ : F) (hU _).1)
  · intro φ hφ hφV
    let g (x : Coordinates n) := φ (f x) * D x
    have hg : ContinuousOn g K := (hφ.comp_continuousOn hcont).mul fun x hx ↦
      (hD x hx).continuousWithinAt
    change (∫ x in K, g x) = _
    have hzero : ∀ x ∈ K \ union, g x = 0 := by
      intro x hx
      have hz : φ (f x) = 0 := by
        by_contra hn
        exact (hφV hn).1 ⟨x, hx, rfl⟩
      simp [g, hz]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK.isClosed.measurableSet hUnion hzero]
    change (∫ x in ⋃ i : F, U i, g x) =
      (∑ᶠ x : F, detSign (D x) : ℤ) * (∫ y, φ y)
    rw [integral_iUnion_fintype (fun x ↦ (hU x).2.1.measurableSet)
        (pairwise_disjoint_mono hdisj.subtype fun x ↦
          (hU x).2.2.1.trans (inter_subset_left.trans inter_subset_left))
        (fun x ↦ (hg.integrableOn_compact hK).mono_set (hsub x)),
        finsum_eq_sum_of_fintype, Int.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    have hInj : InjOn f (U x) := by
      rw [← (hP x).2]
      exact (P x).injOn.mono ((hU x).2.2.1.trans (inter_subset_left.trans inter_subset_right))
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume
      (hU x).2.1.measurableSet
      (fun y hy ↦ ((hf y (hsub x hy)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) hInj φ
    have hsupp : Function.support φ ⊆ f '' U x :=
      hφV.trans (inter_subset_right.trans (iInter_subset _ x))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦
      show φ y = 0 by by_contra hm; exact hy (hsupp hm)), hcov, ← integral_const_mul]
    apply setIntegral_congr_fun (hU x).2.1.measurableSet
    intro y hy
    change φ (f y) * D y = (detSign (D x) : ℝ) * (|D y| • φ (f y))
    rw [← (hU x).2.2.2 y hy]
    by_cases h : D y < 0
    · simp [detSign, h, abs_of_neg h, mul_comm]
    · simp [detSign, h, abs_of_nonneg (le_of_not_gt h), mul_comm]


private theorem smooth_insertTime {n : ℕ} (t : ℝ) :
    ContDiff ℝ ∞ (fun y : Coordinates n ↦ insertTime t y) := by
  let e := Fin.consEquivL ℝ (fun _ : Fin (n + 1) ↦ ℝ)
  change ContDiff ℝ ∞ (fun y : Coordinates n ↦ e (t, y))
  exact e.contDiff.comp (contDiff_const.prodMk contDiff_id)

private theorem signedCount_homotopy {n : ℕ} {K : Set (Coordinates n)}
    {H : Coordinates (n + 1) → Coordinates n}
    (hK : IsCompact K)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, ContDiffAt ℝ ∞ H (insertTime t y))
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ frontier K, H (insertTime t y) ≠ 0)
    (hreg : ∀ t ∈ ({0, 1} : Set ℝ), ∀ y ∈ zeroFiber K (H ∘ insertTime t),
      (fderiv ℝ (H ∘ insertTime t) y).det ≠ 0) :
    (zeroFiber K (H ∘ insertTime 0)).Finite ∧
    (zeroFiber K (H ∘ insertTime 1)).Finite ∧
    (∑ᶠ y : zeroFiber K (H ∘ insertTime 0),
      detSign (fderiv ℝ (H ∘ insertTime 0) y.1).det) =
    (∑ᶠ y : zeroFiber K (H ∘ insertTime 1),
      detSign (fderiv ℝ (H ∘ insertTime 1) y.1).det) := by
  have hsmooth (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : Coordinates n) (hy : y ∈ K) :
      ContDiffAt ℝ ∞ (H ∘ insertTime t) y :=
    (hH t ht y hy).comp y (smooth_insertTime t).contDiffAt
  have hinter (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      zeroFiber K (H ∘ insertTime t) ⊆ interior K := by
    rw [← self_sdiff_frontier]
    intro y hy
    exact ⟨hy.1, fun hf ↦ havoid t ht y hf hy.2⟩
  obtain ⟨hfin0, V0, hV0, h0, hformula0⟩ :=
    regularFiberIntegral hK (hsmooth 0 (by norm_num)) (hinter 0 (by norm_num)) (hreg 0 (by simp))
  obtain ⟨hfin1, V1, hV1, h1, hformula1⟩ :=
    regularFiberIntegral hK (hsmooth 1 (by norm_num)) (hinter 1 (by norm_num)) (hreg 1 (by simp))
  refine ⟨hfin0, hfin1, ?_⟩
  let T := Icc (0 : ℝ) 1 ×ˢ frontier K
  let C := (fun ty : ℝ × Coordinates n ↦ H (insertTime ty.1 ty.2)) '' T
  have hfrontK : IsCompact (frontier K) :=
    hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset
  have hC : IsCompact C := by
    apply (isCompact_Icc.prod hfrontK).image_of_continuousOn
    intro ty hty
    have hcont := (hH ty.1 hty.1 ty.2 (hK.isClosed.frontier_subset hty.2)).continuousAt
    exact (hcont.comp (f := fun ty : ℝ × Coordinates n ↦ insertTime ty.1 ty.2)
      (Fin.consEquivL ℝ (fun _ : Fin (n + 1) ↦ ℝ)).continuous.continuousAt).continuousWithinAt
  have hzC : 0 ∉ C := by
    rintro ⟨⟨t, y⟩, hty, heq⟩
    exact havoid t hty.1 y hty.2 heq
  let V := V0 ∩ V1 ∩ Cᶜ
  have hV : IsOpen V := (hV0.inter hV1).inter hC.isClosed.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV (0 : Coordinates n) ⟨⟨h0, h1⟩, hzC⟩
  let φ : ContDiffBump (0 : Coordinates n) :=
    ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hs : tsupport (φ : Coordinates n → ℝ) ⊆ V := by
    rw [φ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show δ / 2 < δ by linarith)).trans hball
  have hsupport : Function.support (φ : Coordinates n → ℝ) ⊆ V := subset_closure.trans hs
  have hc := integral_pullbackVolume_eq hK
    (φ.contDiff.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)) hH
    (fun t ht y hy hm ↦ (hs hm).2 ⟨(t, y), ⟨ht, hy⟩, rfl⟩)
  change (∫ y in K, φ ((H ∘ insertTime 1) y) * (fderiv ℝ (H ∘ insertTime 1) y).det) =
    (∫ y in K, φ ((H ∘ insertTime 0) y) * (fderiv ℝ (H ∘ insertTime 0) y).det) at hc
  rw [hformula1 φ φ.continuous (hsupport.trans (inter_subset_left.trans inter_subset_right)),
      hformula0 φ φ.continuous (hsupport.trans (inter_subset_left.trans inter_subset_left))] at hc
  have hφpos := φ.integral_pos (μ := (volume : Measure (Coordinates n)))
  exact_mod_cast mul_right_cancel₀ hφpos.ne' hc.symm

section EuclideanDegree

private abbrev degreeFiber {E : Type*} (K : Set E) (f : E → E) (y : E) :=
  {x ∈ K | f x = y}

private def RegularOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Set E) (f : E → E) (y : E) : Prop :=
  ∀ x ∈ degreeFiber K f y, (fderiv ℝ f x).det ≠ 0

private def signedFiber {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Set E) (f : E → E) (y : E) : ℤ :=
  ∑ᶠ x : degreeFiber K f y, detSign (fderiv ℝ f x.1).det

private theorem exists_common_regular {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K O : Set E} {f g : E → E}
    (hf : ∀ x ∈ K, DifferentiableAt ℝ f x) (hg : ∀ x ∈ K, DifferentiableAt ℝ g x)
    (hO : IsOpen O) (hOn : O.Nonempty) :
    ∃ y ∈ O, RegularOn K f y ∧ RegularOn K g y := by
  borelize E
  let C (h : E → E) := {x ∈ K | (fderiv ℝ h x).det = 0}
  have hnull (h : E → E) (hh : ∀ x ∈ K, DifferentiableAt ℝ h x) :
      (volume : Measure E) (h '' C h) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _
      (fun x hx ↦ (hh x hx.1).hasFDerivAt.hasFDerivWithinAt) (fun _ hx ↦ hx.2)
  have hn : ((f '' C f) ∪ (g '' C g))ᶜ ∩ O |>.Nonempty := by
    by_contra hn
    have hsub : O ⊆ f '' C f ∪ g '' C g := fun y hy ↦ by
      by_contra hm
      exact hn ⟨y, hm, hy⟩
    exact (hO.measure_pos _ hOn).ne' (measure_mono_null hsub (measure_union_null (hnull f hf) (hnull g hg)))
  obtain ⟨y, hy, hyo⟩ := hn
  exact ⟨y, hyo, fun x hx hc ↦ hy (Or.inl ⟨x, ⟨hx.1, hc⟩, hx.2⟩),
    fun x hx hc ↦ hy (Or.inr ⟨x, ⟨hx.1, hc⟩, hx.2⟩)⟩

private theorem det_conj_fderiv {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (L : A ≃L[ℝ] B) {f : A → A} {x : A} (hf : DifferentiableAt ℝ f x) :
    (fderiv ℝ (L ∘ f ∘ L.symm) (L x)).det = (fderiv ℝ f x).det := by
  have h := L.toContinuousLinearMap.hasFDerivAt.comp (L x)
    ((L.symm_apply_apply x ▸ hf.hasFDerivAt).comp (L x) L.symm.toContinuousLinearMap.hasFDerivAt)
  have hh := h.fderiv
  simp only [L.symm_apply_apply] at hh
  change fderiv ℝ (L ∘ f ∘ L.symm) (L x) = _ at hh
  rw [hh]
  exact LinearMap.det_conj _ L.toLinearEquiv

private theorem homotopy_euclidean {n : ℕ} {K : Set (Euclidean n)}
    {H : ℝ × Euclidean n → Euclidean n}
    (hK : IsCompact K)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ContDiffAt ℝ ∞ H (t, x))
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier K, H (t, x) ≠ 0)
    (hreg : ∀ t ∈ ({0, 1} : Set ℝ), RegularOn K (fun x ↦ H (t, x)) 0) :
    (degreeFiber K (fun x ↦ H (0, x)) 0).Finite ∧
    (degreeFiber K (fun x ↦ H (1, x)) 0).Finite ∧
    signedFiber K (fun x ↦ H (0, x)) 0 = signedFiber K (fun x ↦ H (1, x)) 0 := by
  let L : Euclidean n ≃L[ℝ] Coordinates n := PiLp.continuousLinearEquiv 2 ℝ _
  let J : Coordinates (n + 1) ≃L[ℝ] ℝ × Euclidean n :=
    (Fin.consEquivL ℝ (fun _ : Fin (n + 1) ↦ ℝ)).symm.trans
      ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr L.symm)
  have hJ (t : ℝ) (x : Coordinates n) : J (insertTime t x) = (t, L.symm x) := rfl
  let T := L '' K
  let G := L ∘ H ∘ J
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Euclidean n) (hx : x ∈ K) :
      DifferentiableAt ℝ (fun x ↦ H (t, x)) x := by
    apply ((hH t ht x hx).comp x _).differentiableAt (by simp)
    exact (contDiff_const.prodMk contDiff_id).contDiffAt
  have hGs (t : ℝ) : (G ∘ insertTime t) = L ∘ (fun x ↦ H (t, x)) ∘ L.symm := by
    funext x
    rfl
  have hG t (ht : t ∈ Icc (0 : ℝ) 1) x (hx : x ∈ T) : ContDiffAt ℝ ∞ G (insertTime t x) := by
    obtain ⟨y, hy, rfl⟩ := hx
    have h := hH t ht y hy
    have hj : J (insertTime t (L y)) = (t, y) := by rw [hJ, L.symm_apply_apply]
    exact L.contDiff.contDiffAt.comp _ ((hj ▸ h).comp _ J.contDiff.contDiffAt)
  have hfront : frontier T = L '' frontier K := (L.toHomeomorph.image_frontier K).symm
  have hb t (ht : t ∈ Icc (0 : ℝ) 1) x (hx : x ∈ frontier T) : G (insertTime t x) ≠ 0 := by
    rw [hfront] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa [G, hJ] using havoid t ht y hy
  have hti t (ht : t ∈ ({0, 1} : Set ℝ)) : t ∈ Icc (0 : ℝ) 1 := by
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl <;> norm_num
  have hE t : zeroFiber T (G ∘ insertTime t) = L '' degreeFiber K (fun x ↦ H (t, x)) 0 := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hz⟩
      exact ⟨y, ⟨hy, by simpa [G, hJ] using hz⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hz⟩, rfl⟩
      exact ⟨mem_image_of_mem L hy, by simpa [G, hJ, hz]⟩
  have hdet t (ht : t ∈ Icc (0 : ℝ) 1) x (hx : x ∈ K) :
      (fderiv ℝ (G ∘ insertTime t) (L x)).det = (fderiv ℝ (fun x ↦ H (t, x)) x).det := by
    rw [hGs, det_conj_fderiv L (hs t ht x hx)]
  have hGr t (ht : t ∈ ({0, 1} : Set ℝ)) x (hx : x ∈ zeroFiber T (G ∘ insertTime t)) :
      (fderiv ℝ (G ∘ insertTime t) x).det ≠ 0 := by
    rw [hE] at hx
    obtain ⟨x, hx, rfl⟩ := hx
    rw [hdet t (hti t ht) x hx.1]
    exact hreg t ht x hx
  obtain ⟨h0, h1, hsum⟩ := signedCount_homotopy (hK.image L.continuous) hG hb hGr
  have hsum_t t (ht : t ∈ Icc (0 : ℝ) 1) :
      (∑ᶠ x : zeroFiber T (G ∘ insertTime t), detSign (fderiv ℝ (G ∘ insertTime t) x.1).det)
        = signedFiber K (fun x ↦ H (t, x)) 0 := by
    let equiv : degreeFiber K (fun x ↦ H (t, x)) 0 ≃ zeroFiber T (G ∘ insertTime t) :=
      (Equiv.Set.image L _ L.injective).trans (Equiv.setCongr (hE t).symm)
    symm
    exact finsum_eq_of_bijective equiv equiv.bijective (fun x ↦
      (congrArg detSign (hdet t ht x.1 x.2.1)).symm)
  rw [hE, finite_image_iff L.injective.injOn] at h0 h1
  exact ⟨h0, h1, (hsum_t 0 (by norm_num)).symm.trans (hsum.trans (hsum_t 1 (by norm_num)))⟩

end EuclideanDegree

section RegionDegree

private def HasRegionDegree {n : ℕ} (K : Set (Euclidean n)) (f : Euclidean n → Euclidean n)
    (d : ℤ) : Prop :=
  ∃ W, IsOpen W ∧ 0 ∈ W ∧ ∀ y ∈ W, RegularOn K f y →
    (degreeFiber K f y).Finite ∧ signedFiber K f y = d

private theorem regular_sub {n : ℕ} {K : Set (Euclidean n)} {f : Euclidean n → Euclidean n}
    (hf : ∀ x ∈ K, DifferentiableAt ℝ f x) {y : Euclidean n} (h : RegularOn K f y) :
    RegularOn K (fun x ↦ f x - y) 0 := by
  intro x hx
  have hxK : x ∈ K := hx.1
  have heq : f x = y := sub_eq_zero.mp hx.2
  have hd := ((hf x hxK).hasFDerivAt.sub_const y).fderiv
  simpa only [hd] using h x ⟨hxK, heq⟩

private theorem fiber_sub {n : ℕ} (K : Set (Euclidean n)) (f : Euclidean n → Euclidean n)
    (y : Euclidean n) : degreeFiber K (fun x ↦ f x - y) 0 = degreeFiber K f y := by
  ext x
  simp [sub_eq_zero]

private theorem signedFiber_sub {n : ℕ} {K : Set (Euclidean n)} {f : Euclidean n → Euclidean n}
    (hf : ∀ x ∈ K, DifferentiableAt ℝ f x) (y : Euclidean n) :
    signedFiber K (fun x ↦ f x - y) 0 = signedFiber K f y := by
  let S := degreeFiber K (fun x ↦ f x - y) 0
  let T := degreeFiber K f y
  let equiv : T ≃ S := Equiv.setCongr (fiber_sub K f y).symm
  unfold signedFiber
  rw [← finsum_comp_equiv equiv]
  exact finsum_congr fun x ↦
    congrArg (fun A : Euclidean n →L[ℝ] Euclidean n ↦ detSign A.det)
      ((hf x.1 x.2.1).hasFDerivAt.sub_const y).fderiv

private theorem regular_values_in_convex {n : ℕ} {K W : Set (Euclidean n)}
    {f : Euclidean n → Euclidean n} {a b : Euclidean n}
    (hK : IsCompact K) (hW : Convex ℝ W) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (havoid : Disjoint (f '' frontier K) W) (ha : a ∈ W) (hb : b ∈ W)
    (hra : RegularOn K f a) (hrb : RegularOn K f b) :
    (degreeFiber K f a).Finite ∧ (degreeFiber K f b).Finite ∧
    signedFiber K f a = signedFiber K f b := by
  let H : ℝ × Euclidean n → Euclidean n :=
    fun p ↦ f p.2 - ((1 - p.1) • a + p.1 • b)
  have hdiff x (hx : x ∈ K) := (hf x hx).differentiableAt (by simp)
  have hHa : (fun x ↦ H (0, x)) = fun x ↦ f x - a := by ext x; simp [H]
  have hHb : (fun x ↦ H (1, x)) = fun x ↦ f x - b := by ext x; simp [H]
  have hH t (_ : t ∈ Icc (0 : ℝ) 1) x (hx : x ∈ K) : ContDiffAt ℝ ∞ H (t, x) := by
    apply ((hf x hx).comp (t, x) contDiffAt_snd).sub
    fun_prop
  have hboundary t (ht : t ∈ Icc (0 : ℝ) 1) x (hx : x ∈ frontier K) : H (t, x) ≠ 0 := by
    intro he
    have heq : f x = (1 - t) • a + t • b := sub_eq_zero.mp he
    have hm := hW ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    exact Set.disjoint_left.mp havoid (mem_image_of_mem f hx) (heq ▸ hm)
  have hreg t (ht : t ∈ ({0, 1} : Set ℝ)) : RegularOn K (fun x ↦ H (t, x)) 0 := by
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · rw [hHa]; exact regular_sub hdiff hra
    · rw [hHb]; exact regular_sub hdiff hrb
  simpa only [hHa, hHb, fiber_sub, signedFiber_sub hdiff] using
    homotopy_euclidean hK hH hboundary hreg

private theorem exists_region_degree {n : ℕ} {K : Set (Euclidean n)}
    {f : Euclidean n → Euclidean n} (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (hboundary : ∀ x ∈ frontier K, f x ≠ 0) :
    ∃ d, HasRegionDegree K f d := by
  have hs : frontier K ⊆ K := hK.isClosed.frontier_subset
  have hc : IsCompact (f '' frontier K) := (hK.of_isClosed_subset isClosed_frontier hs).image_of_continuousOn
    (fun x hx ↦ (hf x (hs hx)).continuousAt.continuousWithinAt)
  have h0 : 0 ∈ (f '' frontier K)ᶜ := by rintro ⟨x, hx, heq⟩; exact hboundary x hx heq
  obtain ⟨δ, hd, hsub⟩ := Metric.isOpen_iff.mp hc.isClosed.isOpen_compl 0 h0
  have hdis : Disjoint (f '' frontier K) (Metric.ball 0 δ) :=
    disjoint_compl_right.mono_right hsub
  have hb : 0 ∈ Metric.ball (0 : Euclidean n) δ := Metric.mem_ball_self hd
  have hg x (hx : x ∈ K) := (hf x hx).differentiableAt (by simp)
  obtain ⟨y, hy, hreg, -⟩ := exists_common_regular hg hg Metric.isOpen_ball ⟨0, hb⟩
  refine ⟨signedFiber K f y, Metric.ball 0 δ, Metric.isOpen_ball, hb, ?_⟩
  intro z hz hr
  obtain ⟨hfz, -, hsum⟩ := regular_values_in_convex hK (convex_ball _ _) hf hdis hz hy hr hreg
  exact ⟨hfz, hsum⟩

private theorem region_degree_homotopy {n : ℕ} {K : Set (Euclidean n)}
    {H : ℝ × Euclidean n → Euclidean n} {d₀ d₁ : ℤ}
    (hK : IsCompact K) (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ContDiffAt ℝ ∞ H (t, x))
    (hboundary : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier K, H (t, x) ≠ 0)
    (hd₀ : HasRegionDegree K (fun x ↦ H (0, x)) d₀)
    (hd₁ : HasRegionDegree K (fun x ↦ H (1, x)) d₁) : d₀ = d₁ := by
  let C := H '' (Icc (0 : ℝ) 1 ×ˢ frontier K)
  have hsub : frontier K ⊆ K := hK.isClosed.frontier_subset
  have hc : IsCompact C :=
    (isCompact_Icc.prod (hK.of_isClosed_subset isClosed_frontier hsub)).image_of_continuousOn
      (fun p hp ↦ (hH p.1 hp.1 p.2 (hsub hp.2)).continuousAt.continuousWithinAt)
  have h0 : 0 ∈ Cᶜ := by rintro ⟨⟨t,x⟩, ⟨ht,hx⟩, heq⟩; exact hboundary t ht x hx heq
  obtain ⟨W₀, hw₀, h0₀, hcounts₀⟩ := hd₀
  obtain ⟨W₁, hw₁, h0₁, hcounts₁⟩ := hd₁
  have hdiff t (ht : t ∈ Icc (0 : ℝ) 1) x (hx : x ∈ K) :
      DifferentiableAt ℝ (fun x ↦ H (t, x)) x :=
    ((hH t ht x hx).comp x (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
  obtain ⟨y, hy, hy₀, hy₁⟩ :=
    exists_common_regular (hdiff 0 (by norm_num)) (hdiff 1 (by norm_num))
      ((hw₀.inter hw₁).inter hc.isClosed.isOpen_compl) ⟨0, ⟨h0₀, h0₁⟩, h0⟩
  have hreg t (ht : t ∈ ({0, 1} : Set ℝ)) : RegularOn K (fun x ↦ H (t, x) - y) 0 := by
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact regular_sub (hdiff 0 (by norm_num)) hy₀
    · exact regular_sub (hdiff 1 (by norm_num)) hy₁
  obtain ⟨-, -, heq⟩ := homotopy_euclidean hK
    (fun t ht x hx ↦ (hH t ht x hx).sub contDiffAt_const)
    (fun t ht x hx he ↦ hy.2 ⟨(t,x), ⟨ht,hx⟩, sub_eq_zero.mp he⟩) hreg
  rw [signedFiber_sub (hdiff 0 (by norm_num)), signedFiber_sub (hdiff 1 (by norm_num)),
    (hcounts₀ y hy.1.1 hy₀).2, (hcounts₁ y hy.1.2 hy₁).2] at heq
  exact heq

end RegionDegree

open Metric Filter
open scoped RealInnerProductSpace

section CompactFibers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem compact_degreeFiber {K : Set E} {f : E → E} {y : E}
    (hK : IsCompact K) (hf : ContinuousOn f K) : IsCompact (degreeFiber K f y) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let fK : K → E := fun x ↦ f x
  have hc : Continuous fK := continuousOn_iff_continuous_restrict.mp hf
  have hp : IsCompact (fK ⁻¹' ({y} : Set E)) := (isClosed_singleton.preimage hc).isCompact
  convert hp.image continuous_subtype_val using 1
  ext x
  exact ⟨fun hx ↦ ⟨⟨x, hx.1⟩, hx.2, rfl⟩, fun ⟨⟨_, hx⟩, heq, rfl⟩ ↦ ⟨hx, heq⟩⟩

private theorem euclidean_inverse_patch {f : E → E} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hd : (fderiv ℝ f x).det ≠ 0) :
    ∃ P : OpenPartialHomeomorph E E, x ∈ P.source ∧ ⇑P = f := by
  let b := Module.finBasis ℝ E
  have hu : IsUnit (LinearMap.toMatrix b b (fderiv ℝ f x).toLinearMap).det :=
    isUnit_iff_ne_zero.mpr (by rwa [LinearMap.det_toMatrix])
  let A := (LinearEquiv.ofIsUnitDet hu).toContinuousLinearEquiv
  have hA : HasFDerivAt f (A : E →L[ℝ] E) x := (hf.differentiableAt (by simp)).hasFDerivAt
  exact ⟨hf.toOpenPartialHomeomorph f hA (by simp), hf.mem_toOpenPartialHomeomorph_source hA _,
    hf.toOpenPartialHomeomorph_coe hA _⟩

private theorem regular_fiber_lift {K : Set E} {f : E → E} {y : E}
    {X : ℝ → E → E} {Y : ℝ → E} {l : Filter ℝ}
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (hreg : RegularOn K f y) (hYs : Tendsto Y l (𝓝 y))
    (hXs : ∀ x ∈ degreeFiber K f y, Tendsto (fun t ↦ X t x) l (𝓝 x))
    (hX : ∀ᶠ t in l, MapsTo (X t) (degreeFiber K f y) (degreeFiber K f (Y t))) :
    (degreeFiber K f y).Finite ∧
      ∀ᶠ t in l, RegularOn K f (Y t) ∧ (degreeFiber K f (Y t)).Finite ∧
        signedFiber K f (Y t) = signedFiber K f y := by
  classical
  let F := degreeFiber K f y
  have hcont : ContinuousOn f K := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hcomp := compact_degreeFiber hK hcont (y := y)
  have hi (x : F) := euclidean_inverse_patch (hf x x.2.1) (hreg x x.2)
  choose P hP using hi
  have hdiscrete : IsDiscrete F :=
    IsDiscrete.of_openPartialHomeomorph f (fun _ hx ↦ hx.2) (fun x hx ↦ ⟨P ⟨x, hx⟩, hP ⟨x, hx⟩⟩)
  have hfin := hcomp.finite hdiscrete
  refine ⟨hfin, ?_⟩
  obtain ⟨W, hW, hdisj⟩ := hfin.t2_separation
  let D (x : E) : ℝ := (fderiv ℝ f x).det
  have hD x (hx : x ∈ K) : ContinuousAt D x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hf x hx).fderiv_right (m := 1) two_le_smooth).continuousAt
  have hs (x : F) : ∃ U : Set E, x.1 ∈ U ∧ IsOpen U ∧
      U ⊆ W x ∩ (P x).source ∧ ∀ z ∈ U, D z ≠ 0 ∧ detSign (D z) = detSign (D x) := by
    have hsign : ∀ᶠ z in 𝓝 x.1, D z ≠ 0 ∧ detSign (D z) = detSign (D x) := by
      by_cases h : D x < 0
      · filter_upwards [(hD x x.2.1).preimage_mem_nhds (Iio_mem_nhds h)] with z hz
        change D z < 0 at hz
        exact ⟨hz.ne, by simp [detSign, hz, h]⟩
      · have hp : 0 < D x := lt_of_le_of_ne (le_of_not_gt h) (hreg x x.2).symm
        filter_upwards [(hD x x.2.1).preimage_mem_nhds (Ioi_mem_nhds hp)] with z hz
        change 0 < D z at hz
        exact ⟨hz.ne', by simp [detSign, not_lt_of_gt hz, h]⟩
    have hm := Filter.inter_mem (((hW x).2.inter (P x).open_source).mem_nhds
      ⟨(hW x).1, (hP x).1⟩) hsign
    obtain ⟨U, hu, ho, hx⟩ := _root_.mem_nhds_iff.mp hm
    exact ⟨U, hx, ho, fun z hz ↦ (hu hz).1, fun z hz ↦ (hu hz).2⟩
  choose U hU using hs
  let cover := ⋃ x : F, U x
  have hcc : IsCompact (K \ cover) := hK.inter_right (isOpen_iUnion fun x ↦ (hU x).2.1).isClosed_compl
  have hy : y ∈ (f '' (K \ cover))ᶜ := by
    rintro ⟨x, hx, heq⟩
    exact hx.2 (mem_iUnion_of_mem (⟨x, hx.1, heq⟩ : F) (hU _).1)
  have hnear := hYs (((hcc.image_of_continuousOn (hcont.mono sdiff_subset)).isClosed.isOpen_compl).mem_nhds hy)
  letI : Finite F := hfin.to_subtype
  have hnearX : ∀ᶠ t in l, ∀ x : F, X t x ∈ U x :=
    Filter.eventually_all.mpr fun x ↦ hXs x x.2 ((hU x).2.1.mem_nhds (hU x).1)
  filter_upwards [hX, hnear, hnearX] with t hXt ht hUt
  have hcover x (hx : x ∈ degreeFiber K f (Y t)) : x ∈ cover := by
    by_contra hn
    exact ht ⟨x, ⟨hx.1, hn⟩, hx.2⟩
  have hInj (x : F) : InjOn f (U x) := by
    rw [← (hP x).2]
    exact (P x).injOn.mono ((hU x).2.2.1.trans inter_subset_right)
  let X' (x : F) : degreeFiber K f (Y t) := ⟨X t x, hXt x.2⟩
  have hBij : Function.Bijective X' := by
    constructor
    · intro x x' heq
      by_contra hne
      have hd := hdisj x.2 x'.2 (fun hv ↦ hne (Subtype.ext hv))
      have he : X t x = X t x' := congrArg Subtype.val heq
      exact Set.disjoint_left.mp hd ((hU x).2.2.1 (hUt x)).1
        (he ▸ ((hU x').2.2.1 (hUt x')).1 : X t x ∈ W x')
    · intro z
      obtain ⟨x, hx⟩ := mem_iUnion.mp (hcover z z.2)
      exact ⟨x, Subtype.ext (hInj x (hUt x) hx ((hXt x.2).2.trans z.2.2.symm))⟩
  have heq : X t '' F = degreeFiber K f (Y t) := by
    ext x
    refine ⟨fun ⟨z, hz, hx⟩ ↦ hx ▸ hXt hz, fun hx ↦ ?_⟩
    obtain ⟨z, hz⟩ := hBij.surjective ⟨x, hx⟩
    exact ⟨z, z.2, congrArg Subtype.val hz⟩
  refine ⟨fun z hz ↦ ?_, heq ▸ hfin.image (X t), ?_⟩
  · obtain ⟨x, hx⟩ := mem_iUnion.mp (hcover z hz)
    exact ((hU x).2.2.2 z hx).1
  · symm
    exact finsum_eq_of_bijective X' hBij (fun x ↦ ((hU x).2.2.2 _ (hUt x)).2.symm)

end CompactFibers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem tube_eq_cthickening {S : Set E} (hS : IsCompact S) {ε : ℝ} (hε : 0 ≤ ε) :
    tube S ε = cthickening ε S := by
  rw [hS.cthickening_eq_biUnion_closedBall hε]
  ext x
  simp [tube]

private theorem projection_min {S : Set E} {r : E → E} {U : Set E}
    (h : ∀ x ∈ U, r x ∈ S ∧ ∀ p ∈ S, dist x p ≤ dist x (r x) → p = r x)
    {x p : E} (hx : x ∈ U) (hp : p ∈ S) : dist x (r x) ≤ dist x p := by
  by_contra! hlt
  exact hlt.ne ((h x hx).2 p hp hlt.le ▸ rfl)

private theorem tube_dist_on_open {S : Set E} {r : E → E} {U : Set E} {ε : ℝ}
    (h : ∀ x ∈ U, r x ∈ S ∧ ∀ p ∈ S, dist x p ≤ dist x (r x) → p = r x)
    {x : E} (hx : x ∈ U) :
    x ∈ tube S ε ↔ ‖x - r x‖ ≤ ε := by
  constructor
  · rintro ⟨p, hp, hxp⟩
    exact (dist_eq_norm x (r x)) ▸ (projection_min h hx hp).trans hxp
  · intro hle
    exact ⟨r x, (h x hx).1, (dist_eq_norm x (r x)).symm ▸ hle⟩

private theorem tube_squared_distance_deriv {S : Set E} {r : E → E} {U : Set E}
    (hU : IsOpen U) (hr : ContDiffOn ℝ ∞ r U)
    (h : ∀ x ∈ U, r x ∈ S ∧ ∀ p ∈ S, dist x p ≤ dist x (r x) → p = r x)
    {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y ↦ ‖y - r y‖ ^ 2) (2 • innerSL ℝ (x - r x)) x := by
  let f : E → ℝ := fun y ↦ ‖y - r y‖ ^ 2
  let g : E → ℝ := fun y ↦ ‖y - r x‖ ^ 2
  have hmin : IsLocalMin (g - f) x := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hle := projection_min h hy (h x hx).1
    have hf : ‖y - r y‖ ≤ ‖y - r x‖ := by simpa [dist_eq_norm] using hle
    change g x - f x ≤ g y - f y
    dsimp [f, g]
    have := pow_le_pow_left₀ (norm_nonneg _) hf 2
    linarith
  have hg : HasFDerivAt g (2 • innerSL ℝ (x - r x)) x := by
    simpa [g] using ((hasFDerivAt_id x).sub (hasFDerivAt_const (r x) x)).norm_sq
  have hf : DifferentiableAt ℝ f x :=
    (((differentiableAt_id.sub (((hr x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)))
      ).hasFDerivAt.norm_sq).differentiableAt
  have heq := (hg.sub hf.hasFDerivAt).fderiv.symm.trans hmin.fderiv_eq_zero
  rw [sub_eq_zero.mp heq]
  exact hf.hasFDerivAt

private theorem tube_frontier_iff {S : Set E} {r : E → E} {ε : ℝ} {U : Set E}
    (hS : IsCompact S) (hε : 0 < ε) (hU : IsOpen U) (hsub : tube S ε ⊆ U)
    (hr : ContDiffOn ℝ ∞ r U)
    (h : ∀ x ∈ U, r x ∈ S ∧ ∀ p ∈ S, dist x p ≤ dist x (r x) → p = r x)
    {x : E} :
    x ∈ frontier (tube S ε) ↔ x ∈ U ∧ ‖x - r x‖ = ε := by
  have hc : IsClosed (tube S ε) := by
    rw [tube_eq_cthickening hS hε.le]
    exact isClosed_cthickening
  have hd (hx : x ∈ U) := tube_squared_distance_deriv hU hr h hx
  have hloc (hx : x ∈ U) : ∀ᶠ y in 𝓝 x,
      y ∈ tube S ε ↔ ‖y - r y‖ ^ 2 ≤ ε ^ 2 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [tube_dist_on_open h hy]
    exact ⟨fun hh ↦ pow_le_pow_left₀ (norm_nonneg _) hh 2, fun hh ↦ by
      by_contra! hh'
      nlinarith [sq_nonneg (‖y - r y‖ - ε)]⟩
  rw [hc.frontier_eq]
  constructor
  · rintro ⟨hx, hn⟩
    have hxU := hsub hx
    refine ⟨hxU, le_antisymm ((tube_dist_on_open h hxU).mp hx) ?_⟩
    by_contra! hh
    have hlt : ‖x-r x‖ ^ 2 < ε ^ 2 := by
      nlinarith [norm_nonneg (x-r x), sq_nonneg (ε - ‖x-r x‖)]
    apply hn
    rw [mem_interior_iff_mem_nhds]
    have he := (hd hxU).continuousAt.eventually_lt (continuousAt_const : ContinuousAt (fun _ : E ↦ ε ^ 2) x) hlt
    filter_upwards [he, hloc hxU] with y hy ht
    exact ht.mpr hy.le
  · rintro ⟨hxU, hx⟩
    refine ⟨(tube_dist_on_open h hxU).mpr hx.le, ?_⟩
    intro hi
    have hmax : IsLocalMax (fun y ↦ ‖y - r y‖ ^ 2) x := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hi, hloc hxU] with y hy ht
      change ‖y - r y‖ ^ 2 ≤ ‖x - r x‖ ^ 2
      rw [hx]
      exact ht.mp hy
    have hz : 2 • innerSL ℝ (x - r x) = 0 := (hd hxU).fderiv.symm.trans hmax.fderiv_eq_zero
    have hev := congrArg (fun L : E →L[ℝ] ℝ ↦ L (x - r x)) hz
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, smul_eq_mul,
      innerSL_apply_apply, real_inner_self_eq_norm_sq, hx] at hev
    have he : (2 : ℝ) * ε ^ 2 = 0 := by convert hev using 1 <;> norm_num
    exact (show 0 < (2 : ℝ) * ε ^ 2 by positivity).ne' he

private theorem gaussMap_mapsTo {S : Set E} {r : E → E} {ε : ℝ}
    (hS : IsCompact S) (hr : IsTubularProjection S ε r) :
    MapsTo (gaussMap ε r) (frontier (tube S ε)) (sphere 0 1) := by
  obtain ⟨hε, U, hU, hsub, hsm, hmin⟩ := hr
  intro x hx
  have hd := (tube_frontier_iff hS hε hU hsub hsm hmin).mp hx
  simp [gaussMap, dist_zero_right, norm_smul, hd.2, abs_of_pos hε, hε.ne']

private def displacement (r : E → E) (x : E) : E := x - r x

private def contractNormal (r : E → E) (t : ℝ) (x : E) : E := r x + t • displacement r x

private theorem contractNormal_one (r : E → E) (x : E) : contractNormal r 1 x = x := by
  simp [contractNormal, displacement, add_sub_cancel]

private theorem contractNormal_dist {r : E → E} {x : E} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist x (contractNormal r t x) = (1-t) * dist x (r x) ∧
    dist (contractNormal r t x) (r x) = t * dist x (r x) := by
  have heq : x - contractNormal r t x = (1 - t) • (x - r x) := by
    rw [contractNormal, displacement, sub_smul, one_smul]
    abel
  rw [dist_eq_norm x (contractNormal r t x), heq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2)]
  refine ⟨by rw [dist_eq_norm], ?_⟩
  rw [dist_eq_norm, contractNormal, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ht.1, dist_eq_norm, displacement]

private theorem projection_contractNormal {S : Set E} {r : E → E} {U : Set E}
    (h : ∀ x ∈ U, r x ∈ S ∧ ∀ p ∈ S, dist x p ≤ dist x (r x) → p = r x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : E} (hx : x ∈ U)
    (hc : contractNormal r t x ∈ U) : r (contractNormal r t x) = r x := by
  obtain ⟨h₁, h₂⟩ := contractNormal_dist (r := r) (x := x) ht
  have hm := projection_min h hc (h x hx).1
  have htri := dist_triangle x (contractNormal r t x) (r (contractNormal r t x))
  apply (h x hx).2 _ (h _ hc).1
  rw [h₁] at htri
  rw [h₂] at hm
  linarith

private theorem contractNormal_mem_tube {S : Set E} {r : E → E} {U : Set E} {ε : ℝ}
    (h : ∀ x ∈ U, r x ∈ S ∧ ∀ p ∈ S, dist x p ≤ dist x (r x) → p = r x)
    (hsub : tube S ε ⊆ U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {x : E} (hx : x ∈ tube S ε) : contractNormal r t x ∈ tube S ε := by
  refine ⟨r x, (h x (hsub hx)).1, ?_⟩
  have hd := (contractNormal_dist (r := r) (x := x) ht).2
  rw [hd]
  have hxε : dist x (r x) ≤ ε := by
    rw [dist_eq_norm]
    exact (tube_dist_on_open h (hsub hx)).mp hx
  exact (mul_le_of_le_one_left dist_nonneg ht.2).trans hxε

private theorem displacement_contractNormal {S : Set E} {r : E → E} {U : Set E}
    (h : ∀ x ∈ U, r x ∈ S ∧ ∀ p ∈ S, dist x p ≤ dist x (r x) → p = r x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : E} (hx : x ∈ U)
    (hc : contractNormal r t x ∈ U) :
    displacement r (contractNormal r t x) = t • displacement r x := by
  rw [show displacement r (contractNormal r t x) =
      contractNormal r t x - r (contractNormal r t x) from rfl,
    projection_contractNormal h ht hx hc, contractNormal, add_sub_cancel_left]

private theorem displacement_deriv_radial {S : Set E} {r : E → E} {U : Set E} {ε : ℝ}
    (hU : IsOpen U) (hr : ContDiffOn ℝ ∞ r U)
    (h : ∀ x ∈ U, r x ∈ S ∧ ∀ p ∈ S, dist x p ≤ dist x (r x) → p = r x)
    (hsub : tube S ε ⊆ U) {x : E} (hx : x ∈ tube S ε) :
    fderiv ℝ (displacement r) x (displacement r x) = displacement r x := by
  have hsm := ((hr _ (hsub hx)).contDiffAt (hU.mem_nhds (hsub hx))).differentiableAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hd : DifferentiableAt ℝ (displacement r) x := differentiableAt_id.sub hsm
  have ht : HasDerivAt (fun t : ℝ ↦ contractNormal r t x) (displacement r x) 1 := by
    simpa [contractNormal] using ((hasDerivAt_id (1 : ℝ)).smul_const (displacement r x)).const_add (r x)
  have h₁ : HasDerivAt (fun t ↦ displacement r (contractNormal r t x))
      (fderiv ℝ (displacement r) x (displacement r x)) 1 := by
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 1 ht (contractNormal_one r x).symm
  have h₂ := ((hasDerivAt_id (1 : ℝ)).smul_const (displacement r x)).hasDerivWithinAt
    (s := Icc 0 1)
  have h₃ := h₂.congr_of_mem (fun t ht ↦
    displacement_contractNormal h ht (hsub hx) (hsub (contractNormal_mem_tube h hsub ht hx)))
    (by norm_num : (1 : ℝ) ∈ Icc 0 1)
  rw [← h₁.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one 1 (by norm_num)),
    h₃.derivWithin (uniqueDiffOn_Icc_zero_one 1 (by norm_num)), one_smul]


private theorem positive_radial_scale (n : E) (hn : ‖n‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    0 < (ContinuousLinearMap.id ℝ E +
      (ε - 1) • InnerProductSpace.rankOne ℝ n n).det := by
  let Q (t : ℝ) : E →L[ℝ] E :=
    ContinuousLinearMap.id ℝ E + (t - 1) • InnerProductSpace.rankOne ℝ n n
  have hnorm : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hnz t (ht : 0 < t) : (Q t).det ≠ 0 := by
    rw [ContinuousLinearMap.det, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not,
      LinearMap.ker_eq_bot']
    intro z hz
    have he : z + ((t - 1) * ⟪n, z⟫) • n = 0 := by
      simpa [Q, smul_smul] using hz
    have hei := congrArg (fun z : E ↦ ⟪n,z⟫) he
    simp only [inner_add_right, real_inner_smul_right, hnorm, mul_one, inner_zero_right] at hei
    have hmul : t * ⟪n,z⟫ = 0 := by linarith
    have hz0 := (mul_eq_zero.mp hmul).resolve_left ht.ne'
    simpa [hz0] using he
  have hQ1 : (Q 1).det = 1 := by simp [Q, ContinuousLinearMap.det]
  have hc : Continuous fun t ↦ (Q t).det := ContinuousLinearMap.continuous_det.comp (by fun_prop)
  by_contra! hnon
  change (Q ε).det ≤ 0 at hnon
  have hz : 0 ∈ Set.uIcc (Q 1).det (Q ε).det := by rw [hQ1, Set.uIcc_comm, Set.uIcc_of_le (hnon.trans zero_le_one)]; exact ⟨hnon, zero_le_one⟩
  obtain ⟨t, ht, hzero⟩ := intermediate_value_uIcc hc.continuousOn hz
  exact hnz t ((lt_min zero_lt_one hε).trans_le ht.1) hzero

private theorem sphereDet_displacement {r : E → E} {ε : ℝ} {x : E}
    (hε : 0 < ε) (hn : ‖gaussMap ε r x‖ = 1) (hd : DifferentiableAt ℝ (displacement r) x)
    (hrad : fderiv ℝ (displacement r) x (displacement r x) = displacement r x) :
    ∃ c > 0, sphereDerivativeDet (gaussMap ε r) (gaussMap ε r) x =
      c * (fderiv ℝ (displacement r) x).det := by
  let n := gaussMap ε r x
  let D := fderiv ℝ (gaussMap ε r) x
  let P := InnerProductSpace.rankOne ℝ n n
  let Q := ContinuousLinearMap.id ℝ E + (ε - 1) • P
  have hderiv : D = ε⁻¹ • fderiv ℝ (displacement r) x :=
    (hd.hasFDerivAt.const_smul ε⁻¹).fderiv
  have hf : D n = ε⁻¹ • n := by
    rw [hderiv]
    change ε⁻¹ • (fderiv ℝ (displacement r) x (ε⁻¹ • displacement r x)) =
      ε⁻¹ • (ε⁻¹ • displacement r x)
    rw [map_smul, hrad]
  have hL : D.comp (ContinuousLinearMap.id ℝ E - P) + P = D.comp Q := by
    ext y
    simp [Q, P, map_smul, hf, sub_smul, smul_smul, hε.ne', sub_mul, add_smul,
      add_comm, add_left_comm]
    rw [show ε * (⟪n, y⟫ * ε⁻¹) = ⟪n, y⟫ by field_simp]
    abel
  refine ⟨(ε⁻¹) ^ Module.finrank ℝ E * Q.det,
    mul_pos (by positivity) (positive_radial_scale n hn hε), ?_⟩
  change (D.comp (ContinuousLinearMap.id ℝ E - P) + P).det = _
  rw [hL, hderiv]
  change LinearMap.det ((ε⁻¹ • fderiv ℝ (displacement r) x).toLinearMap.comp Q.toLinearMap) = _
  rw [LinearMap.det_comp, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
  change _ = _ * LinearMap.det Q.toLinearMap * LinearMap.det (fderiv ℝ (displacement r) x).toLinearMap
  ring

private theorem det_contractNormal {S : Set E} {r : E → E} {U : Set E}
    (hU : IsOpen U) (hr : ContDiffOn ℝ ∞ r U)
    (h : ∀ x ∈ U, r x ∈ S ∧ ∀ p ∈ S, dist x p ≤ dist x (r x) → p = r x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : E} (hx : x ∈ U)
    (hc : contractNormal r t x ∈ U) :
    (fderiv ℝ (displacement r) (contractNormal r t x)).det *
      (fderiv ℝ (contractNormal r t) x).det =
        t ^ Module.finrank ℝ E * (fderiv ℝ (displacement r) x).det := by
  have hrAt y (hy : y ∈ U) := ((hr y hy).contDiffAt (hU.mem_nhds hy)).differentiableAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hd y (hy : y ∈ U) : DifferentiableAt ℝ (displacement r) y :=
    differentiableAt_id.sub (hrAt y hy)
  have hcont : ContinuousAt (contractNormal r t) x :=
    ((hrAt x hx).add ((hd x hx).const_smul t)).continuousAt
  have heq : displacement r ∘ contractNormal r t =ᶠ[𝓝 x] t • displacement r := by
    filter_upwards [hU.mem_nhds hx, hcont.preimage_mem_nhds (hU.mem_nhds hc)] with y hy hcy
    exact displacement_contractNormal h ht hy hcy
  have he := ((hd _ hc).hasFDerivAt.comp x
    ((hrAt x hx).add ((hd x hx).const_smul t)).hasFDerivAt).fderiv.symm.trans
    (heq.fderiv_eq.trans ((hd x hx).hasFDerivAt.const_smul t).fderiv)
  have hdet := congrArg ContinuousLinearMap.det he
  change LinearMap.det ((fderiv ℝ (displacement r) (contractNormal r t x)).toLinearMap.comp
    ((fderiv ℝ (fun y ↦ r y + t • displacement r y) x).toLinearMap)) =
    LinearMap.det (t • fderiv ℝ (displacement r) x).toLinearMap at hdet
  rw [LinearMap.det_comp, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul] at hdet
  exact hdet

private theorem uniform_contractNormal_regular {K U : Set E} {r : E → E}
    (hK : IsCompact K) (hU : IsOpen U) (hsub : K ⊆ U) (hr : ContDiffOn ℝ ∞ r U) :
    ∃ a ∈ Icc (0 : ℝ) 1, a < 1 ∧ ∀ t ∈ Ioo a 1, ∀ x ∈ K,
      (fderiv ℝ (contractNormal r t) x).det ≠ 0 := by
  let D (p : ℝ × E) := (fderiv ℝ r p.2 + p.1 •
    (ContinuousLinearMap.id ℝ E - fderiv ℝ r p.2)).det
  have hd : ContinuousOn (fderiv ℝ r) U := fun y hy ↦
    ((((hr y hy).contDiffAt (hU.mem_nhds hy)).fderiv_right
      (m := 1) two_le_smooth).continuousAt).continuousWithinAt
  have hD : ContinuousOn D (univ ×ˢ U) := by
    apply ContinuousLinearMap.continuous_det.comp_continuousOn
    have hh : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ r p.2) (univ ×ˢ U) :=
      hd.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
    exact hh.add (continuous_fst.continuousOn.smul (continuousOn_const.sub hh))
  let O := (univ ×ˢ U) ∩ D ⁻¹' ({0} : Set ℝ)ᶜ
  have hO : IsOpen O := hD.isOpen_inter_preimage (isOpen_univ.prod hU) isClosed_singleton.isOpen_compl
  have hh : ({1} : Set ℝ) ×ˢ K ⊆ O := by
    rintro ⟨t,x⟩ ⟨rfl,hx⟩
    exact ⟨⟨trivial, hsub hx⟩, by simp [D, ContinuousLinearMap.det]⟩
  obtain ⟨V,W,hV,-,h1,hKW,hVW⟩ := generalized_tube_lemma isCompact_singleton hK hO hh
  obtain ⟨δ,hδ,hδV⟩ := Metric.isOpen_iff.mp hV 1 (h1 (mem_singleton 1))
  refine ⟨max 0 (1 - δ), ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩,
    max_lt zero_lt_one (by linarith), ?_⟩
  intro t ht x hx
  have htV : t ∈ V := hδV (by
    change dist t 1 < δ
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
    linarith [(le_max_right 0 (1 - δ)).trans_lt ht.1])
  have hxU := hsub hx
  have hd := ((hr x hxU).contDiffAt (hU.mem_nhds hxU)).differentiableAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hderiv : HasFDerivAt (contractNormal r t)
      (fderiv ℝ r x + t • (ContinuousLinearMap.id ℝ E - fderiv ℝ r x)) x :=
    hd.hasFDerivAt.add (((hasFDerivAt_id x).sub hd.hasFDerivAt).const_smul t)
  rw [hderiv.fderiv]
  exact (hVW (show (t,x) ∈ V ×ˢ W from ⟨htV, hKW hx⟩)).2

private theorem tube_degree_gauss {n : ℕ} [Nontrivial (Euclidean n)]
    {S : Set (Euclidean n)} {r : Euclidean n → Euclidean n} {ε : ℝ} {d : ℤ}
    (hS : IsCompact S) (hr : IsTubularProjection S ε r)
    (hd : HasRegionDegree (tube S ε) (displacement r) d) :
    HasSphereDegree (frontier (tube S ε)) (gaussMap ε r) (gaussMap ε r) d := by
  have hmap := gaussMap_mapsTo hS hr
  obtain ⟨hε, U, hU, hsub, hsm, hmin⟩ := hr
  let K := tube S ε
  let f := displacement r
  let g := gaussMap ε r
  have hK : IsCompact K := by dsimp [K]; rw [tube_eq_cthickening hS hε.le]; exact hS.cthickening
  have hfront : frontier K ⊆ K := hK.isClosed.frontier_subset
  have hs x (hx : x ∈ K) : ContDiffAt ℝ ∞ f x :=
    contDiffAt_id.sub ((hsm x (hsub hx)).contDiffAt (hU.mem_nhds (hsub hx)))
  have hfx x (hx : x ∈ frontier K) : ‖f x‖ = ε :=
    ((tube_frontier_iff hS hε hU hsub hsm hmin).mp hx).2
  have hdet x (hx : x ∈ frontier K) : ∃ c > 0, sphereDerivativeDet g g x =
      c * (fderiv ℝ f x).det :=
    sphereDet_displacement hε (by simpa using hmap hx)
      ((hs x (hfront hx)).differentiableAt (by simp))
      (displacement_deriv_radial hU hsm hmin hsub (hfront hx))
  have hy_eq (x y : Euclidean n) : g x = y ↔ f x = ε • y := by
    change ε⁻¹ • f x = y ↔ _
    constructor
    · intro hy
      have hh := congrArg (fun v : Euclidean n ↦ ε • v) hy
      simpa [smul_smul, hε.ne'] using hh
    · intro hy
      rw [hy, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  have hfiber y (hy : y ∈ sphere 0 1) :
      degreeFiber (frontier K) g y = degreeFiber K f (ε • y) := by
    have hyn : ‖y‖ = 1 := by simpa using hy
    ext x
    refine ⟨fun hx ↦ ⟨hfront hx.1, (hy_eq x y).mp hx.2⟩, fun hx ↦ ⟨?_, (hy_eq x y).mpr hx.2⟩⟩
    apply (tube_frontier_iff hS hε hU hsub hsm hmin).mpr
    refine ⟨hsub hx.1, ?_⟩
    change ‖f x‖ = ε
    rw [hx.2, norm_smul, Real.norm_eq_abs, abs_of_pos hε, hyn, mul_one]
  have hregular y (hy : y ∈ sphere 0 1) :
      RegularSphereValue (frontier K) g g y ↔ RegularOn K f (ε • y) := by
    constructor
    · intro hh x hx
      have hx' := (hfiber y hy).symm ▸ hx
      obtain ⟨c, hc, he⟩ := hdet x hx'.1
      simpa [he, hc.ne'] using hh x hx'.1 hx'.2
    · intro hh x hx hxy
      obtain ⟨c, hc, he⟩ := hdet x hx
      simpa [he, hc.ne'] using hh x (hfiber y hy ▸ (show x ∈ degreeFiber (frontier K) g y from ⟨hx, hxy⟩))
  refine ⟨hmap, ?_, ?_⟩
  · obtain ⟨a, ha, ha1, hcontract⟩ := uniform_contractNormal_regular hK hU hsub hsm
    let O := {z : Euclidean n | a * ε < ‖z‖ ∧ ‖z‖ < ε}
    have hO : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
    obtain ⟨w, hw⟩ := exists_norm_eq (Euclidean n) (show 0 ≤ (a * ε + ε) / 2 by have := ha.1; positivity)
    have hmid := mul_lt_mul_of_pos_right ha1 hε
    have hwO : w ∈ O := ⟨by linarith, by linarith⟩
    have hsm' x (hx : x ∈ K) := (hs x hx).differentiableAt (by simp)
    obtain ⟨z, hz, hreg, -⟩ := exists_common_regular hsm' hsm' hO ⟨w, hwO⟩
    have hzn : 0 < ‖z‖ := (mul_nonneg ha.1 hε.le).trans_lt hz.1
    let y := ‖z‖⁻¹ • z
    have hy : y ∈ sphere 0 1 := by
      simp [y, norm_smul, abs_of_pos hzn, hzn.ne']
    refine ⟨y, hy, (hregular y hy).mpr ?_⟩
    let t := ‖z‖ / ε
    have ht : t ∈ Ioo a 1 :=
      ⟨(lt_div_iff₀ hε).mpr hz.1, (div_lt_one hε).mpr hz.2⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans ht.1.le, ht.2.le⟩
    intro x hx
    have hc := contractNormal_mem_tube hmin hsub ht' hx.1
    have he := displacement_contractNormal hmin ht' (hsub hx.1) (hsub hc)
    have hz' : f (contractNormal r t x) = z := by
      change displacement r (contractNormal r t x) = z
      rw [he, show displacement r x = ε • y from hx.2]
      simp only [t, y, smul_smul]
      rw [show ‖z‖ / ε * (ε * ‖z‖⁻¹) = 1 by field_simp, one_smul]
    have ha' := hreg _ ⟨hc, hz'⟩
    have hdet' := det_contractNormal hU hsm hmin ht' (hsub hx.1) (hsub hc)
    intro hb
    rw [hb, mul_zero] at hdet'
    exact mul_ne_zero ha' (hcontract t ht x hx.1) hdet'
  · intro y hy hreg
    let b := ε • y
    let l := 𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)
    let X := contractNormal r
    let Y (t : ℝ) := t • b
    have hl : l ≤ 𝓝 1 := nhdsWithin_le_nhds
    letI : NeBot l := right_nhdsWithin_Ioo_neBot zero_lt_one
    have hYs : Tendsto Y l (𝓝 b) := by
      have hh : Continuous Y := by fun_prop
      simpa [Y] using hh.continuousAt.tendsto.mono_left hl
    have hXs x (hx : x ∈ degreeFiber K f b) : Tendsto (fun t ↦ X t x) l (𝓝 x) := by
      have hh : Continuous fun t ↦ X t x := by dsimp [X, contractNormal]; fun_prop
      simpa [X, contractNormal_one] using hh.continuousAt.tendsto.mono_left hl
    have htset : ∀ᶠ t in l, t ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
    have htmap : ∀ᶠ t in l, MapsTo (X t) (degreeFiber K f b) (degreeFiber K f (Y t)) := by
      filter_upwards [htset] with t ht x hx
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      have hh := contractNormal_mem_tube hmin hsub ht' hx.1
      exact ⟨hh, (displacement_contractNormal hmin ht' (hsub hx.1) (hsub hh)).trans
        (congrArg (t • ·) hx.2)⟩
    obtain ⟨hfin, hev⟩ := regular_fiber_lift hK hs ((hregular y hy).mp hreg) hYs hXs htmap
    obtain ⟨t, ⟨ht, htr, htfin, hcount⟩⟩ := (htset.and hev).exists
    have hY : Y t ∈ ball (0 : Euclidean n) ε := by
      have hyn : ‖y‖ = 1 := by simpa using hy
      change dist (t • (ε • y)) 0 < ε
      simpa [norm_smul, dist_zero_right, abs_of_pos hε, abs_of_pos ht.1, hyn] using
        mul_lt_mul_of_pos_right ht.2 hε
    have hdis : Disjoint (f '' frontier K) (ball (0 : Euclidean n) ε) := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨x, hx, rfl⟩ hb
      simpa [dist_zero_right, hfx x hx] using hb
    obtain ⟨V, hV, h0, hdegree⟩ := hd
    obtain ⟨z, hz, hzr, -⟩ := exists_common_regular
      (fun x hx ↦ (hs x hx).differentiableAt (by simp))
      (fun x hx ↦ (hs x hx).differentiableAt (by simp))
      (hV.inter isOpen_ball) ⟨0, h0, mem_ball_self hε⟩
    obtain ⟨-, -, htz⟩ := regular_values_in_convex hK (convex_ball _ _) hs hdis hY hz.2 htr hzr
    change (degreeFiber (frontier K) g y).Finite ∧
      (∑ᶠ x : degreeFiber (frontier K) g y, detSign (sphereDerivativeDet g g x.1)) = d
    refine ⟨hfiber y hy ▸ hfin, ?_⟩
    let eqv : degreeFiber (frontier K) g y ≃ degreeFiber K f b := Equiv.setCongr (hfiber y hy)
    calc
      _ = signedFiber K f b := by
        apply finsum_eq_of_bijective eqv eqv.bijective
        intro x
        obtain ⟨c, hc, he⟩ := hdet x x.2.1
        simp [eqv, detSign, he, mul_neg_iff, hc, not_lt_of_gt hc]
      _ = signedFiber K f (Y t) := hcount.symm
      _ = signedFiber K f z := htz
      _ = d := (hdegree z hz.1 hzr).2

open Set Metric Filter
open scoped Manifold RealInnerProductSpace


private theorem det_split {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    (A : V →ₗ[ℝ] E) (S : E →ₗ[ℝ] V) (B : V →ₗ[ℝ] V)
    (hSA : S.comp A = LinearMap.id) :
    (A.comp (B.comp S) + (LinearMap.id - A.comp S)).det = B.det := by
  let K := LinearMap.ker S
  have hsa (v : V) : S (A v) = v := LinearMap.congr_fun hSA v
  let P : E →ₗ[ℝ] K :=
    (LinearMap.id - A.comp S).codRestrict K (fun x ↦ by
      change S (x - A (S x)) = 0
      rw [map_sub, hsa, sub_self])
  let J : E ≃ₗ[ℝ] V × K :=
    { S.prod P with
      invFun := fun z ↦ A z.1 + z.2
      left_inv := fun x ↦ by
        change A (S x) + (x - A (S x)) = x
        abel
      right_inv := fun z ↦ by
        have hz : S z.2 = 0 := z.2.2
        apply Prod.ext
        · change S (A z.1 + z.2) = z.1
          rw [map_add, hsa, hz, add_zero]
        · apply Subtype.ext
          change A z.1 + z.2 - A (S (A z.1 + z.2)) = (z.2 : E)
          rw [map_add, hsa, hz, add_zero]
          abel }
  let D := A.comp (B.comp S) + (LinearMap.id - A.comp S)
  have hD (x : E) : D x = A (B (S x)) + (x - A (S x)) := rfl
  have hSD (x : E) : S (D x) = B (S x) := by rw [hD, map_add, map_sub, hsa, hsa, sub_self, add_zero]
  have hJ : (J : E →ₗ[ℝ] V × K) ∘ₗ D ∘ₗ (J.symm : V × K →ₗ[ℝ] E) =
      LinearMap.prodMap B (LinearMap.id : K →ₗ[ℝ] K) := by
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := J.surjective z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, J.symm_apply_apply]
    apply Prod.ext
    · exact hSD x
    · apply Subtype.ext
      change D x - A (S (D x)) = x - A (S x)
      rw [hSD, hD]
      abel
  change D.det = _
  rw [← LinearMap.det_conj D J, hJ, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

private theorem det_chart_perturbation {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    {f : V → E} {s : E → V} {r : E → E} {w : V → V} {a y : V}
    (hf : ContDiffAt ℝ ∞ f a) (hs : DifferentiableAt ℝ s (f a)) (hw : DifferentiableAt ℝ w a)
    (hsa : s (f a) = a) (hsf : s ∘ f =ᶠ[𝓝 a] id) (hfs : f ∘ s =ᶠ[𝓝 (f a)] r)
    (hy : w a = y) :
    (fderiv ℝ (fun z ↦ fderiv ℝ f (s z) (w (s z) - y) + (z - r z)) (f a)).det =
      (fderiv ℝ w a).det := by
  let A := fderiv ℝ f a
  let S := fderiv ℝ s (f a)
  let B := fderiv ℝ w a
  have hfd : HasFDerivAt f A a := (hf.differentiableAt (by simp)).hasFDerivAt
  have hsd : HasFDerivAt s S (f a) := hs.hasFDerivAt
  have hsplit : S.comp A = ContinuousLinearMap.id ℝ V := by
    have h := ((hsd.comp a hfd).congr_of_eventuallyEq hsf.symm).fderiv
    simpa only [fderiv_id] using h.symm
  have hrd : HasFDerivAt r (A.comp S) (f a) :=
    ((hsa.symm ▸ hfd : HasFDerivAt f A (s (f a))).comp (f a) hsd).congr_of_eventuallyEq hfs.symm
  have hwd : HasFDerivAt (fun z ↦ w (s z) - y) (B.comp S) (f a) :=
    (((hsa.symm ▸ hw.hasFDerivAt : HasFDerivAt w B (s (f a))).comp (f a) hsd).sub_const y)
  have hF := (((hf.fderiv_right (m := 1) two_le_smooth).differentiableAt (by norm_num)).hasFDerivAt)
  have hFd := ((hsa.symm ▸ hF : HasFDerivAt (fderiv ℝ f) _ (s (f a))).comp (f a) hsd)
  have hprod := (hFd.clm_apply hwd)
  have hprod' : HasFDerivAt (fun z ↦ fderiv ℝ f (s z) (w (s z) - y)) (A.comp (B.comp S)) (f a) := by
    simpa [hsa, hy, A] using hprod
  have hall := (hprod'.add ((hasFDerivAt_id (f a)).sub hrd)).fderiv
  change fderiv ℝ (fun z ↦ fderiv ℝ f (s z) (w (s z) - y) + (z - r z)) (f a) = _ at hall
  rw [hall]
  exact det_split A.toLinearMap S.toLinearMap B.toLinearMap
    (congrArg ContinuousLinearMap.toLinearMap hsplit)

section ChartField

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euclidean n) M]
  [IsManifold (euclideanModel n) ∞ M]

private theorem chart_inverse_derivative {p : M} {x : Euclidean n}
    (hx : x ∈ (extChartAt (euclideanModel n) p).target) :
    (mfderiv (euclideanModel n) (euclideanModel n)
      (extChartAt (euclideanModel n) p).symm x).IsInvertible := by
  simpa only [euclideanModel, modelWithCornersSelf_coe, range_id, mfderivWithin_univ] using
    (isInvertible_mfderivWithin_extChartAt_symm (I := euclideanModel n) hx)

private theorem chartField_eq_zero {v : ∀ p : M, TangentSpace (euclideanModel n) p}
    {p : M} {x : Euclidean n} (hx : x ∈ (extChartAt (euclideanModel n) p).target) :
    coordinateField v p x = 0 ↔ v ((extChartAt (euclideanModel n) p).symm x) = 0 := by
  let D := mfderiv (euclideanModel n) (euclideanModel n) (extChartAt (euclideanModel n) p).symm x
  have hD : D.IsInvertible := chart_inverse_derivative hx
  change D.inverse (v ((extChartAt (euclideanModel n) p).symm x)) = 0 ↔ _
  constructor
  · intro h
    have hh := congrArg D h
    simpa only [hD.self_apply_inverse, map_zero] using hh
  · intro h
    rw [h, map_zero]

private theorem chartField_smooth {v : ∀ p : M, TangentSpace (euclideanModel n) p}
    (hv : ContMDiff (euclideanModel n) (euclideanModel n).tangent ∞
      (fun p => (⟨p, v p⟩ : TangentBundle (euclideanModel n) M)))
    {p : M} {x : Euclidean n} (hx : x ∈ (extChartAt (euclideanModel n) p).target) :
    ContDiffAt ℝ ∞ (coordinateField v p) x := by
  have hsm := (contMDiffOn_extChartAt_symm (I := euclideanModel n) (n := ∞) p x hx)
    |>.contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hx)
  exact contMDiffAt_vectorSpace_iff_contDiffAt.mp
    ((hv _).mpullback_vectorField_preimage hsm (chart_inverse_derivative hx) (by simp))

private theorem chart_ball_isolated {v : ∀ p : M, TangentSpace (euclideanModel n) p}
    (hzeros : IsDiscrete {p | v p = 0}) {p : M} (hp : v p = 0) :
    ∃ ρ > 0, closedBall ((extChartAt (euclideanModel n) p) p) ρ ⊆
      (extChartAt (euclideanModel n) p).target ∧
      ∀ x ∈ closedBall ((extChartAt (euclideanModel n) p) p) ρ,
        coordinateField v p x = 0 ↔ x = (extChartAt (euclideanModel n) p) p := by
  let c := extChartAt (euclideanModel n) p
  obtain ⟨W, hW, hpW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (singleton_mem_nhdsWithin_of_mem_discrete hzeros (show p ∈ {p | v p = 0} from hp))
  have hpt : c p ∈ c.target := mem_extChartAt_target p
  have hinv : c.symm (c p) = p := c.left_inv (mem_extChartAt_source p)
  have hsm : ContinuousAt c.symm (c p) :=
    ((continuousOn_extChartAt_symm p) (c p) hpt).continuousAt ((isOpen_extChartAt_target p).mem_nhds hpt)
  have hT : c.target ∩ c.symm ⁻¹' W ∈ 𝓝 (c p) := inter_mem
    ((isOpen_extChartAt_target p).mem_nhds hpt)
    (hsm.preimage_mem_nhds (hinv.symm ▸ hW))
  obtain ⟨δ, hd, hδ⟩ := Metric.mem_nhds_iff.mp hT
  have hball := (closedBall_subset_ball (show δ / 2 < δ by linarith)).trans hδ
  refine ⟨δ / 2, by positivity, hball.trans inter_subset_left, ?_⟩
  intro x hx
  have hx' := hball hx
  rw [chartField_eq_zero hx'.1]
  constructor
  · intro hz
    have he : c.symm x = p := hpW ⟨hx'.2, hz⟩
    exact (c.right_inv hx'.1).symm.trans (congrArg c he)
  · rintro rfl
    change v (c.symm (c p)) = 0
    rw [hinv]
    exact hp

private theorem parameterization_smooth {k : ℕ} {e : M → Euclidean k}
    (he : ContMDiff (euclideanModel n) (euclideanModel k) ∞ e)
    {p : M} {a : Euclidean n} (ha : a ∈ (extChartAt (euclideanModel n) p).target) :
    ContDiffAt ℝ ∞ (e ∘ (extChartAt (euclideanModel n) p).symm) a := by
  exact (he.contMDiffAt.comp a
    ((contMDiffOn_extChartAt_symm (I := euclideanModel n) p a ha).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds ha))).contDiffAt

private theorem chartField_push {k : ℕ} {e : M → Euclidean k}
    (he : ContMDiff (euclideanModel n) (euclideanModel k) ∞ e)
    (v : ∀ p : M, TangentSpace (euclideanModel n) p)
    {p : M} {a : Euclidean n} (ha : a ∈ (extChartAt (euclideanModel n) p).target) :
    let c := extChartAt (euclideanModel n) p
    fderiv ℝ (e ∘ c.symm) a (coordinateField v p a) =
      mfderiv (euclideanModel n) (euclideanModel k) e (c.symm a) (v (c.symm a)) := by
  dsimp only
  let c := extChartAt (euclideanModel n) p
  let D := mfderiv (euclideanModel n) (euclideanModel n) c.symm a
  have hD : D.IsInvertible := chart_inverse_derivative ha
  have hc : ContMDiffAt (euclideanModel n) (euclideanModel n) ∞ c.symm a :=
    (contMDiffOn_extChartAt_symm (I := euclideanModel n) p a ha).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds ha)
  have hchain : fderiv ℝ (e ∘ c.symm) a =
      (mfderiv (euclideanModel n) (euclideanModel k) e (c.symm a)).comp D := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp a (he.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
      (hc.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
  change fderiv ℝ (e ∘ c.symm) a (D.inverse (v (c.symm a))) = _
  rw [hchain]
  change (mfderiv (euclideanModel n) (euclideanModel k) e (c.symm a))
    (D (D.inverse (v (c.symm a)))) = _
  rw [hD.self_apply_inverse]

private theorem nearest_orthogonal_chart {k : ℕ} {f : Euclidean n → Euclidean k}
    {x : Euclidean k} {a : Euclidean n} (hf : DifferentiableAt ℝ f a)
    (hmin : ∀ b, dist x (f a) ≤ dist x (f b)) (w : Euclidean n) :
    ⟪x - f a, fderiv ℝ f a w⟫ = 0 := by
  let F : Euclidean n → ℝ := fun z ↦ ‖x - f z‖ ^ 2
  have hF : IsLocalMin F a := by
    filter_upwards with z
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using hmin z) 2
  have hd := ((hasFDerivAt_const x a).sub hf.hasFDerivAt).norm_sq
  have hz : (2 • (innerSL ℝ (x - f a)).comp (-fderiv ℝ f a)) = 0 := by
    simpa [F] using hd.fderiv.symm.trans hF.fderiv_eq_zero
  have hh := congrArg (fun L : Euclidean n →L[ℝ] ℝ ↦ L w) hz
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.neg_apply, innerSL_apply_apply, inner_neg_right,
    ContinuousLinearMap.zero_apply] at hh
  simp only [two_nsmul] at hh
  linarith

end ChartField

section EmbeddedField

open scoped Manifold RealInnerProductSpace

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euclidean n) M]
    [IsManifold (euclideanModel n) ∞ M] [Nonempty M]

private def manifoldProjection (e : M → Euclidean k) (r : Euclidean k → Euclidean k) :
    Euclidean k → M := Function.invFun e ∘ r

private theorem manifoldProjection_right {e : M → Euclidean k} {r : Euclidean k → Euclidean k}
    {x : Euclidean k} (hx : r x ∈ range e) :
    e (manifoldProjection e r x) = r x := Function.invFun_eq hx

private theorem manifoldProjection_left {e : M → Euclidean k} {r : Euclidean k → Euclidean k}
    (he : Function.Injective e) {q : M} (hq : r (e q) = e q) :
    manifoldProjection e r (e q) = q := by
  change Function.invFun e (r (e q)) = q
  rw [hq]
  exact Function.leftInverse_invFun he q

private theorem manifoldProjection_smooth {e : M → Euclidean k}
    (he : Manifold.IsSmoothEmbedding (euclideanModel n) (euclideanModel k) ∞ e)
    {r : Euclidean k → Euclidean k} {x : Euclidean k} (hs : ContDiffAt ℝ ∞ r x)
    (h : ∀ᶠ z in 𝓝 x, r z ∈ range e) :
    ContMDiffAt (euclideanModel k) (euclideanModel n) ∞ (manifoldProjection e r) x := by
  have hh : e ∘ manifoldProjection e r =ᶠ[𝓝 x] r :=
    h.mono fun _ hz ↦ manifoldProjection_right hz
  have hsm : ContMDiffAt (euclideanModel k) (euclideanModel k) ∞
      (e ∘ manifoldProjection e r) x := hs.contMDiffAt.congr_of_eventuallyEq hh
  apply (ContMDiffAt.iff_comp_isImmersionAt
    (he.isImmersion.isImmersionAt (manifoldProjection e r x))).mpr
  exact ⟨he.isEmbedding.isInducing.continuousAt_iff.mpr hsm.continuousAt, hsm⟩

private theorem chartLift_smooth {e : M → Euclidean k} {r : Euclidean k → Euclidean k}
    (he : Manifold.IsSmoothEmbedding (euclideanModel n) (euclideanModel k) ∞ e)
    {x : Euclidean k} (hs : ContDiffAt ℝ ∞ r x) (h : ∀ᶠ z in 𝓝 x, r z ∈ range e)
    {p : M} (hp : manifoldProjection e r x ∈ (extChartAt (euclideanModel n) p).source) :
    ContDiffAt ℝ ∞ (extChartAt (euclideanModel n) p ∘ manifoldProjection e r) x := by
  exact ((contMDiffAt_extChartAt' (I := euclideanModel n) (x := p) (by rwa [← extChartAt_source (I := euclideanModel n)])).comp x
    (manifoldProjection_smooth he hs h)).contDiffAt

private def embeddedField (e : M → Euclidean k) (v : ∀ p : M, TangentSpace (euclideanModel n) p)
    (q : M) : Euclidean k :=
  mfderiv (euclideanModel n) (euclideanModel k) e q (v q)

private theorem embeddedField_in_chart {e : M → Euclidean k}
    (he : ContMDiff (euclideanModel n) (euclideanModel k) ∞ e)
    {v : ∀ p : M, TangentSpace (euclideanModel n) p} {p q : M}
    (hq : q ∈ (extChartAt (euclideanModel n) p).source) :
    let c := extChartAt (euclideanModel n) p
    embeddedField e v q = fderiv ℝ (e ∘ c.symm) (c q) (coordinateField v p (c q)) := by
  let c := extChartAt (euclideanModel n) p
  have h := chartField_push he v (c.map_source hq)
  change _ = embeddedField e v (c.symm (c q)) at h
  rw [c.left_inv hq] at h
  exact h.symm

private theorem embeddedField_smooth {e : M → Euclidean k} {r : Euclidean k → Euclidean k}
    (he : Manifold.IsSmoothEmbedding (euclideanModel n) (euclideanModel k) ∞ e)
    {v : ∀ p : M, TangentSpace (euclideanModel n) p}
    (hv : ContMDiff (euclideanModel n) (euclideanModel n).tangent ∞
      (fun p => (⟨p, v p⟩ : TangentBundle (euclideanModel n) M)))
    {x : Euclidean k} (hs : ContDiffAt ℝ ∞ r x) (h : ∀ᶠ z in 𝓝 x, r z ∈ range e) :
    ContDiffAt ℝ ∞ (embeddedField e v ∘ manifoldProjection e r) x := by
  let q := manifoldProjection e r
  let p := q x
  let c := extChartAt (euclideanModel n) p
  let s := c ∘ q
  let f := e ∘ c.symm
  have hp : q x ∈ c.source := mem_extChartAt_source p
  have ha : s x ∈ c.target := c.map_source hp
  have hq := manifoldProjection_smooth he hs h
  have hl := chartLift_smooth he hs h hp
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) (s x) :=
    (parameterization_smooth he.contMDiff ha).fderiv_right (by simp)
  have hwd := chartField_smooth hv ha
  have hprod := (hfd.comp x hl).clm_apply (hwd.comp x hl)
  apply hprod.congr_of_eventuallyEq
  filter_upwards [hq.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hp)]
    with z hz
  exact embeddedField_in_chart he.contMDiff hz

private theorem embeddedField_orthogonal {e : M → Euclidean k}
    (he : ContMDiff (euclideanModel n) (euclideanModel k) ∞ e)
    (v : ∀ p : M, TangentSpace (euclideanModel n) p) {x : Euclidean k} {q : M}
    (hmin : ∀ b : M, dist x (e q) ≤ dist x (e b)) :
    ⟪x - e q, embeddedField e v q⟫ = 0 := by
  let c := extChartAt (euclideanModel n) q
  have hq : q ∈ c.source := mem_extChartAt_source q
  let f := e ∘ c.symm
  have ha : c q ∈ c.target := c.map_source hq
  have hfa : f (c q) = e q := congrArg e (c.left_inv hq)
  have h := nearest_orthogonal_chart (f := f)
    ((parameterization_smooth he ha).differentiableAt (by simp))
    (x := x) (fun b ↦ by rw [hfa]; exact hmin (c.symm b)) (coordinateField v q (c q))
  rw [hfa] at h
  rw [embeddedField_in_chart he hq]
  exact h

end EmbeddedField


section SphereCollar

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def ballScale (a : E) (ρ : ℝ) (x : E) := ‖x - a‖ / ρ

private def ballStretch (a : E) (t : ℝ) (x : E) := a + t • (x - a)

private def sphereProject (a : E) (ρ : ℝ) (x : E) := ballStretch a (ballScale a ρ x)⁻¹ x

private def coneMap (a : E) (ρ : ℝ) (g : E → E) (x : E) :=
  ballScale a ρ x • g (sphereProject a ρ x)

private theorem scale_stretch (a : E) (ρ : ℝ) {t : ℝ} (ht : 0 < t) (x : E) :
    ballScale a ρ (ballStretch a t x) = t * ballScale a ρ x := by
  simp [ballScale, ballStretch, norm_smul, abs_of_pos ht, mul_div_assoc]

private theorem stretch_stretch (a : E) (t s : ℝ) (x : E) :
    ballStretch a t (ballStretch a s x) = ballStretch a (t * s) x := by
  simp [ballStretch, smul_smul]

private theorem stretch_one (a x : E) : ballStretch a 1 x = x := by
  simp [ballStretch]

private theorem cone_stretch (a : E) (ρ : ℝ) (g : E → E) {t : ℝ} (ht : 0 < t) (x : E) :
    coneMap a ρ g (ballStretch a t x) = t • coneMap a ρ g x := by
  simp only [coneMap, scale_stretch a ρ ht, sphereProject, stretch_stretch, smul_smul]
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

private theorem scale_sphere {a x : E} {ρ : ℝ} (hρ : 0 < ρ) :
    ballScale a ρ x = 1 ↔ x ∈ sphere a ρ := by
  simp [ballScale, div_eq_iff hρ.ne', mem_sphere, dist_eq_norm]

private theorem project_sphere {a x : E} {ρ : ℝ} (hρ : 0 < ρ) (hx : x ≠ a) :
    sphereProject a ρ x ∈ sphere a ρ := by
  have hs : 0 < ballScale a ρ x := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) hρ
  exact (scale_sphere hρ).mp (by rw [sphereProject, scale_stretch a ρ (inv_pos.mpr hs),
    inv_mul_cancel₀ hs.ne'])

private theorem cone_on_sphere {a x : E} {ρ : ℝ} {g : E → E}
    (hρ : 0 < ρ) (hx : x ∈ sphere a ρ) : coneMap a ρ g x = g x := by
  simp [coneMap, sphereProject, (scale_sphere hρ).mpr hx, stretch_one]

private theorem cone_norm {a x : E} {ρ : ℝ} {g : E → E} (hρ : 0 < ρ)
    (hg : MapsTo g (sphere a ρ) (sphere 0 1)) : ‖coneMap a ρ g x‖ = ballScale a ρ x := by
  by_cases hx : x = a
  · simp [hx, coneMap, ballScale]
  · have hnorm : ‖g (sphereProject a ρ x)‖ = 1 := by
      simpa using hg (project_sphere hρ hx)
    rw [coneMap, norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ballScale a ρ x from div_nonneg (norm_nonneg _) hρ.le),
      hnorm, mul_one]

private theorem cone_smooth {a x : E} {ρ : ℝ} {g : E → E} (hρ : 0 < ρ) (hx : x ≠ a)
    (hg : ∀ z ∈ sphere a ρ, ContDiffAt ℝ ∞ g z) : ContDiffAt ℝ ∞ (coneMap a ρ g) x := by
  have hd : ContDiffAt ℝ ∞ (fun z : E ↦ z - a) x := contDiffAt_id.sub contDiffAt_const
  have hs : ContDiffAt ℝ ∞ (ballScale a ρ) x := (hd.norm ℝ (sub_ne_zero.mpr hx)).div_const ρ
  have hsi : ContDiffAt ℝ ∞ (fun z ↦ (ballScale a ρ z)⁻¹) x :=
    hs.inv (div_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)) hρ.ne')
  have hp : ContDiffAt ℝ ∞ (sphereProject a ρ) x := contDiffAt_const.add (hsi.smul hd)
  exact hs.smul ((hg _ (project_sphere hρ hx)).comp x hp)

private theorem cone_derivative_det {a x : E} {ρ : ℝ} {g : E → E}
    (hρ : 0 < ρ) (hx : x ∈ sphere a ρ) (hg : DifferentiableAt ℝ g x) :
    ∃ c > 0, sphereDerivativeDet g (fun z ↦ ρ⁻¹ • (z - a)) x =
      c * (fderiv ℝ (coneMap a ρ g) x).det := by
  let n := ρ⁻¹ • (x - a)
  let P := InnerProductSpace.rankOne ℝ n n
  let T := ballScale a ρ
  let J := sphereProject a ρ
  have hxρ : ‖x - a‖ = ρ := by simpa [dist_eq_norm] using hx
  have hxn : x - a ≠ 0 := by intro h; rw [h, norm_zero] at hxρ; exact hρ.ne' hxρ.symm
  have hn : ‖n‖ = 1 := by simp [n, norm_smul, hxρ, abs_of_pos hρ, hρ.ne']
  have hT : T x = 1 := (scale_sphere hρ).mpr hx
  have hJ : J x = x := by
    change ballStretch a (T x)⁻¹ x = x
    rw [hT, inv_one, stretch_one]
  have hd : HasFDerivAt (fun z : E ↦ z - a) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const a
  have hdd : ContDiffAt ℝ 1 (fun z : E ↦ z - a) x := contDiffAt_id.sub contDiffAt_const
  have hTd : DifferentiableAt ℝ T x :=
    ((hdd.norm ℝ hxn).div_const ρ).differentiableAt one_ne_zero
  have hJd : DifferentiableAt ℝ J x := by
    exact (differentiableAt_const a).add ((hTd.inv (by simp [hT])).smul hd.differentiableAt)
  have hTlin : fderiv ℝ T x = ρ⁻¹ • innerSL ℝ n := by
    have hh := ((hTd.hasFDerivAt.mul hTd.hasFDerivAt).const_mul (ρ ^ 2)).fderiv
    have he : (fun z ↦ ρ ^ 2 * (T z * T z)) = fun z ↦ ‖z - a‖ ^ 2 := by
      ext z
      dsimp [T, ballScale]
      field_simp
    change fderiv ℝ (fun z ↦ ρ ^ 2 * (T z * T z)) x = _ at hh
    rw [he, hd.norm_sq.fderiv] at hh
    ext v
    have hv := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hh
    simp [hT, n, innerSL_apply_apply, inner_smul_left, two_nsmul] at hv ⊢
    field_simp
    linarith
  have hmul : (fun z ↦ T z • (J z - a)) = fun z ↦ z - a := by
    funext z
    by_cases hza : z = a
    · simp [hza, T, J, sphereProject, ballStretch]
    · have ht : T z ≠ 0 := div_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hza)) hρ.ne'
      simp [T, J, sphereProject, ballStretch, smul_smul, show ballScale a ρ z ≠ 0 from ht]
  have hJlin : fderiv ℝ J x = ContinuousLinearMap.id ℝ E - P := by
    have hh := (hTd.hasFDerivAt.smul (hJd.hasFDerivAt.sub_const a)).fderiv
    change fderiv ℝ (fun z ↦ T z • (J z - a)) x = _ at hh
    rw [hmul, hd.fderiv, hT, hJ, hTlin] at hh
    ext v
    have hv := congrArg (fun L : E →L[ℝ] E ↦ L v) hh
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, smul_eq_mul] at hv
    rw [one_smul, mul_comm ρ⁻¹, mul_smul] at hv
    change fderiv ℝ J x v = v - ⟪n, v⟫ • n
    exact eq_sub_of_add_eq hv.symm
  let D := fderiv ℝ (coneMap a ρ g) x
  let R := InnerProductSpace.rankOne ℝ (g x) n
  have hD : D = (fderiv ℝ g x).comp (ContinuousLinearMap.id ℝ E - P) + ρ⁻¹ • R := by
    have h := (hTd.hasFDerivAt.smul ((hJ.symm ▸ hg.hasFDerivAt : HasFDerivAt g _ (J x)).comp x
      hJd.hasFDerivAt)).fderiv
    change D = _ at h
    rw [h, hTlin, hJlin, hT, hJ, one_smul]
    ext v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, Function.comp_apply, hJ]
    change _ + (ρ⁻¹ * ⟪n,v⟫) • g x = _ + ρ⁻¹ • (⟪n,v⟫ • g x)
    rw [mul_smul]
  let Q := ContinuousLinearMap.id ℝ E + (ρ - 1) • P
  have hnn : ⟪n,n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hL : (fderiv ℝ g x).comp (ContinuousLinearMap.id ℝ E - P) + R = D.comp Q := by
    ext v
    have hQ : Q v = v + ((ρ - 1) * ⟪n, v⟫) • n := by simp [Q, P, smul_smul]
    have hI : ⟪n, Q v⟫ = ρ * ⟪n,v⟫ := by
      rw [hQ, inner_add_right, real_inner_smul_right, hnn]
      ring
    have hP : (ContinuousLinearMap.id ℝ E - P) (Q v) =
        (ContinuousLinearMap.id ℝ E - P) v := by
      change Q v - ⟪n, Q v⟫ • n = v - ⟪n,v⟫ • n
      rw [hI, hQ, sub_mul, one_mul, sub_smul, mul_smul]
      abel
    change _ = D (Q v)
    rw [hD]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, hP]
    have hR : R (Q v) = ρ • R v := by
      change ⟪n,Q v⟫ • g x = ρ • (⟪n,v⟫ • g x)
      rw [hI, mul_smul]
    rw [hR, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  refine ⟨Q.det, positive_radial_scale n hn hρ, ?_⟩
  change ((fderiv ℝ g x).comp (ContinuousLinearMap.id ℝ E - P) + R).det = _
  rw [hL]
  change LinearMap.det (D.toLinearMap.comp Q.toLinearMap) = _
  rw [LinearMap.det_comp, mul_comm]

private theorem cone_fderiv_stretch {a x : E} {ρ t : ℝ} {g : E → E}
    (hρ : 0 < ρ) (ht : 0 < t) (hx : x ≠ a)
    (hg : ∀ z ∈ sphere a ρ, ContDiffAt ℝ ∞ g z) :
    fderiv ℝ (coneMap a ρ g) (ballStretch a t x) = fderiv ℝ (coneMap a ρ g) x := by
  let G := coneMap a ρ g
  have htx : ballStretch a t x ≠ a := by
    intro hh
    have hz : t • (x - a) = 0 := by simpa [ballStretch] using hh
    exact hx (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left ht.ne'))
  have h1 := (cone_smooth hρ hx hg).differentiableAt (by simp)
  have h2 := (cone_smooth hρ htx hg).differentiableAt (by simp)
  have hX : HasFDerivAt (ballStretch a t) (t • ContinuousLinearMap.id ℝ E) x :=
    (((hasFDerivAt_id x).sub_const a).const_smul t).const_add a
  have he : G ∘ ballStretch a t = fun z ↦ t • G z := funext (cone_stretch a ρ g ht)
  have hh₁ := (h2.hasFDerivAt.comp x hX).fderiv
  change fderiv ℝ (G ∘ ballStretch a t) x = _ at hh₁
  rw [he] at hh₁
  have hh := hh₁.symm.trans (h1.hasFDerivAt.const_smul t).fderiv
  ext v
  have hv := congrArg (fun L : E →L[ℝ] E ↦ L v) hh
  change (fderiv ℝ G (ballStretch a t x)) (t • v) = t • (fderiv ℝ G x v) at hv
  rw [map_smul] at hv
  exact (smul_right_injective E ht.ne') hv

private theorem collar_degree {n : ℕ} [Nontrivial (Euclidean n)]
    {a : Euclidean n} {ρ τ : ℝ} {g F : Euclidean n → Euclidean n} {d : ℤ}
    (hρ : 0 < ρ) (hτ : 0 ≤ τ) (hτ1 : τ < 1)
    (hmap : MapsTo g (sphere a ρ) (sphere 0 1))
    (hg : ∀ x ∈ sphere a ρ, ContDiffAt ℝ ∞ g x)
    (hF : ∀ x ∈ closedBall a ρ, ContDiffAt ℝ ∞ F x)
    (hcone : ∀ x, τ < ballScale a ρ x → F x = coneMap a ρ g x)
    (hsmall : ∀ x ∈ closedBall a ρ, ballScale a ρ x ≤ τ → ‖F x‖ ≤ τ)
    (hd : HasRegionDegree (closedBall a ρ) F d) :
    HasSphereDegree (sphere a ρ) (fun z ↦ ρ⁻¹ • (z - a)) g d := by
  let K := closedBall a ρ
  let N (z : Euclidean n) := ρ⁻¹ • (z - a)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hsK (x : Euclidean n) : x ∈ K ↔ ballScale a ρ x ≤ 1 := by
    simp [K, ballScale, div_le_one hρ, dist_eq_norm]
  have hdet x (hx : x ∈ sphere a ρ) {t : ℝ} (ht : t ∈ Ioc τ 1) :
      ∃ c > 0, sphereDerivativeDet g N x = c * (fderiv ℝ F (ballStretch a t x)).det := by
    have ht0 := hτ.trans_lt ht.1
    have hx' : x ≠ a := by rintro rfl; exact hρ.ne' (by simpa using hx : 0 = ρ).symm
    have hsc : ballScale a ρ (ballStretch a t x) = t := by
      rw [scale_stretch _ _ ht0, (scale_sphere hρ).mpr hx, mul_one]
    have hc : Continuous (ballScale a ρ : Euclidean n → ℝ) := by unfold ballScale; fun_prop
    have hnear : ∀ᶠ z in 𝓝 (ballStretch a t x), τ < ballScale a ρ z :=
      hc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (hsc.symm ▸ ht.1))
    have he : F =ᶠ[𝓝 (ballStretch a t x)] coneMap a ρ g := hnear.mono hcone
    rw [he.fderiv_eq, cone_fderiv_stretch hρ ht0 hx' hg]
    exact cone_derivative_det hρ hx ((hg x hx).differentiableAt (by simp))
  have hfiber (y : Euclidean n) (hy : y ∈ sphere 0 1) (t : ℝ) (ht : t ∈ Ioc τ 1) :
      degreeFiber K F (t • y) = ballStretch a t '' degreeFiber (sphere a ρ) g y := by
    have ht0 := hτ.trans_lt ht.1
    have hny : ‖y‖ = 1 := by simpa using hy
    have hnty : ‖t • y‖ = t := by simp [norm_smul, abs_of_pos ht0, hny]
    ext z
    constructor
    · intro hz
      have hbig : τ < ballScale a ρ z := by
        by_contra! hn
        have hb := hsmall z hz.1 hn
        rw [hz.2, hnty] at hb
        exact ht.1.not_ge hb
      have hs : ballScale a ρ z = t := by
        rw [← cone_norm hρ hmap, ← hcone z hbig, hz.2, hnty]
      have hz' : z ≠ a := by
        rintro rfl
        simp [ballScale] at hs
        exact ht0.ne' hs.symm
      have hp := project_sphere hρ hz'
      have hzy : t • g (sphereProject a ρ z) = t • y := by
        simpa [hcone z hbig, coneMap, hs] using hz.2
      refine ⟨sphereProject a ρ z, ⟨hp, (smul_right_injective _ ht0.ne') hzy⟩, ?_⟩
      simp [sphereProject, hs, stretch_stretch, ht0.ne', stretch_one]
    · rintro ⟨x, hx, rfl⟩
      have hsc : ballScale a ρ (ballStretch a t x) = t := by
        rw [scale_stretch _ _ ht0, (scale_sphere hρ).mpr hx.1, mul_one]
      refine ⟨(hsK _).mpr (hsc.symm ▸ ht.2), ?_⟩
      rw [hcone _ (hsc.symm ▸ ht.1), cone_stretch _ _ _ ht0,
        cone_on_sphere hρ hx.1, hx.2]
  have hr y (hy : y ∈ sphere 0 1) t (ht : t ∈ Ioc τ 1) :
      RegularSphereValue (sphere a ρ) N g y ↔ RegularOn K F (t • y) := by
    constructor
    · intro hr z hz
      rw [hfiber y hy t ht] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      obtain ⟨c, hc, he⟩ := hdet x hx.1 ht
      simpa [he, hc.ne'] using hr x hx.1 hx.2
    · intro hr x hx hxy
      have hh := hr _ ((hfiber y hy t ht).symm ▸ mem_image_of_mem (ballStretch a t)
        (show x ∈ degreeFiber (sphere a ρ) g y from ⟨hx, hxy⟩))
      obtain ⟨c, hc, he⟩ := hdet x hx ht
      exact he.symm ▸ mul_ne_zero hc.ne' hh
  have hdiff x (hx : x ∈ K) := (hF x hx).differentiableAt (by simp)
  refine ⟨hmap, ?_, ?_⟩
  · let O := {z : Euclidean n | τ < ‖z‖ ∧ ‖z‖ < 1}
    have hO : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
    obtain ⟨w, hw⟩ := exists_norm_eq (Euclidean n) (show 0 ≤ (τ + 1) / 2 by linarith)
    have hwO : w ∈ O := ⟨by linarith, by linarith⟩
    obtain ⟨z, hz, hreg, -⟩ := exists_common_regular hdiff hdiff hO ⟨w, hwO⟩
    have hzn : 0 < ‖z‖ := hτ.trans_lt hz.1
    let y := ‖z‖⁻¹ • z
    have hy : y ∈ sphere 0 1 := by simp [y, norm_smul, abs_of_pos hzn, hzn.ne']
    have hzy : ‖z‖ • y = z := by simp [y, smul_smul, hzn.ne']
    exact ⟨y, hy, (hr y hy ‖z‖ ⟨hz.1, hz.2.le⟩).mpr (hzy.symm ▸ hreg)⟩
  · intro y hy hry
    let t := (τ + 1) / 2
    have ht : t ∈ Ioc τ 1 := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    have ht0 := hτ.trans_lt ht.1
    have ht1 : t < 1 := by dsimp [t]; linarith
    have hty : t • y ∈ ball (0 : Euclidean n) 1 := by
      have hy' : ‖y‖ = 1 := by simpa using hy
      simpa [mem_ball, dist_zero_right, norm_smul, abs_of_pos ht0, hy'] using ht1
    have hdis : Disjoint (F '' frontier K) (ball (0 : Euclidean n) 1) := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨x, hx, rfl⟩ hxF
      have hx' : x ∈ sphere a ρ := frontier_closedBall_subset_sphere hx
      rw [hcone _ ((scale_sphere hρ).mpr hx' ▸ hτ1), cone_on_sphere hρ hx'] at hxF
      exact (sphere_disjoint_ball (x := (0 : Euclidean n)) (ε := 1)).le_bot ⟨hmap hx', hxF⟩
    obtain ⟨W, hW, h0, hWdeg⟩ := hd
    obtain ⟨z, hz, hzr, -⟩ := exists_common_regular hdiff hdiff
      (hW.inter isOpen_ball) ⟨0, h0, mem_ball_self zero_lt_one⟩
    obtain ⟨htfin, -, hsum⟩ := regular_values_in_convex hK (convex_ball _ _) hF hdis
      hty hz.2 ((hr y hy t ht).mp hry) hzr
    let X := ballStretch a t
    have hX : Function.Injective X := by
      intro x x' he
      have he' : t • (x - a) = t • (x' - a) := add_left_cancel he
      exact sub_left_injective ((smul_right_injective _ ht0.ne') he')
    let e : degreeFiber (sphere a ρ) g y ≃ degreeFiber K F (t • y) :=
      (Equiv.Set.image X _ hX).trans (Equiv.setCongr (hfiber y hy t ht).symm)
    refine ⟨(finite_image_iff hX.injOn).mp (hfiber y hy t ht ▸ htfin), ?_⟩
    change (∑ᶠ x : degreeFiber (sphere a ρ) g y, detSign (sphereDerivativeDet g N x.1)) = d
    calc
      _ = signedFiber K F (t • y) := by
        apply finsum_eq_of_bijective e e.bijective
        intro x
        obtain ⟨c, hc, he⟩ := hdet x x.2.1 ht
        simp [e, X, detSign, he, mul_neg_iff, hc, not_lt_of_gt hc]
      _ = signedFiber K F z := hsum
      _ = d := (hWdeg z hz.1 hzr).2

private theorem ball_degree_normalized {n : ℕ} [Nontrivial (Euclidean n)]
    {a : Euclidean n} {ρ : ℝ} {w : Euclidean n → Euclidean n} {d : ℤ}
    (hρ : 0 < ρ) (hw : ∀ x ∈ closedBall a ρ, ContDiffAt ℝ ∞ w x)
    (hne : ∀ x ∈ sphere a ρ, w x ≠ 0)
    (hd : HasRegionDegree (closedBall a ρ) w d) :
    HasSphereDegree (sphere a ρ) (fun x ↦ ρ⁻¹ • (x - a)) (fun x ↦ ‖w x‖⁻¹ • w x) d := by
  let g (x : Euclidean n) := ‖w x‖⁻¹ • w x
  let K := closedBall a ρ
  have hK : IsCompact K := isCompact_closedBall _ _
  have hg x (hx : x ∈ sphere a ρ) : ContDiffAt ℝ ∞ g x := by
    have hh := hw x (sphere_subset_closedBall hx)
    exact ((hh.norm ℝ (hne x hx)).inv (norm_ne_zero_iff.mpr (hne x hx))).smul hh
  have hmap : MapsTo g (sphere a ρ) (sphere 0 1) := by
    intro x hx
    have hpos : 0 < ‖w x‖ := norm_pos_iff.mpr (hne x hx)
    simp [g, norm_smul, abs_of_pos hpos, hpos.ne']
  obtain ⟨B, hB⟩ := (hK.bddAbove_image (f := fun x ↦ ‖w x‖)
    (fun x hx ↦ (continuous_norm.continuousAt.comp (hw x hx).continuousAt).continuousWithinAt))
  let c := (2 * (max B 0 + 1))⁻¹
  have hc : 0 < c := by dsimp [c]; have := le_max_right B 0; positivity
  have hcw x (hx : x ∈ K) : ‖c • w x‖ ≤ 1 / 2 := by
    have hb := hB (mem_image_of_mem (fun x ↦ ‖w x‖) hx)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have hq : 0 < 2 * (max B 0 + 1) := inv_pos.mp hc
    change (2 * (max B 0 + 1))⁻¹ * ‖w x‖ ≤ 1 / 2
    rw [← div_eq_inv_mul, div_le_iff₀ hq]
    linarith [le_max_left B 0]
  let β : ContDiffBump a := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  let F (x : Euclidean n) := β x • (c • w x) + (1 - β x) • coneMap a ρ g x
  have hFc x (hx : x ∈ K) : ContDiffAt ℝ ∞ F x := by
    by_cases hxa : x = a
    · subst x
      apply ((hw a hx).const_smul c).congr_of_eventuallyEq
      filter_upwards [β.eventuallyEq_one] with z hz
      simp [F, hz]
    · exact (β.contDiffAt.smul ((hw x hx).const_smul c)).add
        ((contDiffAt_const.sub β.contDiffAt).smul (cone_smooth hρ hxa hg))
  have hcone x (hx : 1 / 2 < ballScale a ρ x) : F x = coneMap a ρ g x := by
    have hb : β x = 0 := by
      apply β.zero_of_le_dist
      change ρ / 2 ≤ dist x a
      rw [dist_eq_norm]
      have h := (lt_div_iff₀ hρ).mp hx
      linarith
    simp [F, hb]
  have hsmall x (hx : x ∈ K) (hs : ballScale a ρ x ≤ 1 / 2) : ‖F x‖ ≤ 1 / 2 := by
    calc
      ‖F x‖ ≤ β x * ‖c • w x‖ + (1 - β x) * ‖coneMap a ρ g x‖ := by
        simpa [F, norm_smul, abs_of_nonneg (β.nonneg (x := x)),
          abs_of_nonneg (sub_nonneg.mpr (β.le_one (x := x)))] using
          norm_add_le (β x • (c • w x)) ((1 - β x) • coneMap a ρ g x)
      _ ≤ β x * (1 / 2) + (1 - β x) * (1 / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (hcw x hx) β.nonneg)
          (mul_le_mul_of_nonneg_left ((cone_norm hρ hmap).symm ▸ hs) (sub_nonneg.mpr β.le_one))
      _ = 1 / 2 := by ring
  have hb x (hx : x ∈ frontier K) : x ∈ sphere a ρ := frontier_closedBall_subset_sphere hx
  have hF_boundary x (hx : x ∈ frontier K) : F x = g x := by
    rw [hcone _ ((scale_sphere hρ).mpr (hb x hx) ▸ (by norm_num : (1 / 2 : ℝ) < 1)),
      cone_on_sphere hρ (hb x hx)]
  have hH t (ht : t ∈ Icc (0 : ℝ) 1) x (hx : x ∈ frontier K) :
      (1 - t) • w x + t • F x ≠ 0 := by
    rw [hF_boundary x hx]
    change (1 - t) • w x + t • (‖w x‖⁻¹ • w x) ≠ 0
    rw [smul_smul, ← add_smul]
    apply smul_ne_zero _ (hne x (hb x hx))
    have hnorm : 0 < ‖w x‖ := norm_pos_iff.mpr (hne x (hb x hx))
    by_cases h : t = 0
    · simp [h]
    · exact (add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2)
        (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm h)) (inv_pos.mpr hnorm))).ne'
  obtain ⟨d', hd'⟩ := exists_region_degree hK hFc (by simpa using hH 1 (by norm_num))
  have hhom (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) x (hx : x ∈ K) :
      ContDiffAt ℝ ∞ (fun z : ℝ × Euclidean n ↦ (1 - z.1) • w z.2 + z.1 • F z.2) (t, x) := by
    have hwc : ContDiffAt ℝ ∞ (w ∘ (Prod.snd : ℝ × Euclidean n → Euclidean n)) (t,x) :=
      (hw x hx).comp (t,x) contDiffAt_snd
    have hfc : ContDiffAt ℝ ∞ (F ∘ (Prod.snd : ℝ × Euclidean n → Euclidean n)) (t,x) :=
      (hFc x hx).comp (t,x) contDiffAt_snd
    exact ((contDiffAt_const.sub contDiffAt_fst).smul hwc).add (contDiffAt_fst.smul hfc)
  have hdeq := region_degree_homotopy hK hhom hH
    (by simpa using hd) (by simpa using hd')
  exact collar_degree hρ (by norm_num) (by norm_num) hmap hg hFc hcone hsmall (hdeq.symm ▸ hd')

private theorem chart_choose_regular_value {n : ℕ} {a : Euclidean n} {ρ σ : ℝ}
    {w : Euclidean n → Euclidean n} {d : ℤ}
    (hσ : 0 < σ) (hw : ∀ x ∈ closedBall a ρ, ContDiffAt ℝ ∞ w x)
    (hwz : ∀ x ∈ closedBall a ρ, w x = 0 → x = a)
    (hd : HasRegionDegree (closedBall a ρ) w d) :
    ∃ y : Euclidean n, RegularOn (closedBall a ρ) w y ∧
      (degreeFiber (closedBall a ρ) w y).Finite ∧ signedFiber (closedBall a ρ) w y = d ∧
      ∀ x ∈ closedBall a ρ, ‖w x‖ ≤ ‖y‖ → x ∈ ball a σ := by
  let K := closedBall a ρ
  let S := K \ ball a σ
  have hK : IsCompact K := isCompact_closedBall _ _
  have hS : IsCompact S := hK.inter_right isOpen_ball.isClosed_compl
  let A := w '' S
  have hA : IsCompact A := hS.image_of_continuousOn
    (fun x hx ↦ (hw x hx.1).continuousAt.continuousWithinAt)
  have h0 : 0 ∈ Aᶜ := by
    rintro ⟨x, hx, hz⟩
    have hh := hwz x hx.1 hz
    exact hx.2 (hh.symm ▸ mem_ball_self hσ)
  obtain ⟨W, hW, h0W, hD⟩ := hd
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hA.isClosed.isOpen_compl.mem_nhds h0)
  have hdif x (hx : x ∈ K) := (hw x hx).differentiableAt (by simp)
  obtain ⟨y, hy, hyr, -⟩ := exists_common_regular hdif hdif (hW.inter isOpen_ball)
    ⟨0, h0W, mem_ball_self hδ⟩
  refine ⟨y, hyr, (hD y hy.1 hyr).1, (hD y hy.1 hyr).2, ?_⟩
  intro x hx hxy
  by_contra hxb
  have hn : ‖y‖ < δ := by simpa using hy.2
  exact hball (show w x ∈ ball 0 δ from by simpa using hxy.trans_lt hn) ⟨x, ⟨hx,hxb⟩, rfl⟩

end SphereCollar


section TubularField

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euclidean n) M]
    [IsManifold (euclideanModel n) ∞ M] [Nonempty M]
    {e : M → Euclidean k} {r : Euclidean k → Euclidean k} {U : Set (Euclidean k)}

private theorem chartLift_germs
    (he : Manifold.IsSmoothEmbedding (euclideanModel n) (euclideanModel k) ∞ e)
    (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ r U)
    (hr : MapsTo r U (range e)) (hfix : EqOn r id (U ∩ range e))
    {p : M} {a : Euclidean n} (ha : a ∈ (extChartAt (euclideanModel n) p).target)
    (hx : (e ∘ (extChartAt (euclideanModel n) p).symm) a ∈ U) :
    let c := extChartAt (euclideanModel n) p
    let f := e ∘ c.symm
    let s := c ∘ manifoldProjection e r
    ContDiffAt ℝ ∞ s (f a) ∧ s (f a) = a ∧ s ∘ f =ᶠ[𝓝 a] id ∧ f ∘ s =ᶠ[𝓝 (f a)] r := by
  let c := extChartAt (euclideanModel n) p
  let f := e ∘ c.symm
  let q := manifoldProjection e r
  let s := c ∘ q
  let x := f a
  have hhn : ∀ᶠ z in 𝓝 x, z ∈ U := hU.mem_nhds hx
  have hrn : ∀ᶠ z in 𝓝 x, r z ∈ range e := hhn.mono hr
  have hqin : q x = c.symm a := manifoldProjection_left he.isEmbedding.injective
    (hfix ⟨hx, mem_range_self _⟩)
  have hxs : q x ∈ c.source := hqin.symm ▸ c.map_target ha
  have hqd := manifoldProjection_smooth he ((hs x hx).contDiffAt hhn) hrn
  have hsd := chartLift_smooth he ((hs x hx).contDiffAt hhn) hrn hxs
  have hsa : s x = a := by change c (q x) = a; rw [hqin, c.right_inv ha]
  have hf := parameterization_smooth he.contMDiff ha
  refine ⟨hsd, hsa, ?_, ?_⟩
  · filter_upwards [(isOpen_extChartAt_target p).mem_nhds ha,
      hf.continuousAt.preimage_mem_nhds hhn] with b hb hfb
    have hqb : q (f b) = c.symm b := manifoldProjection_left he.isEmbedding.injective
      (hfix ⟨hfb, mem_range_self _⟩)
    change c (q (f b)) = b
    rw [hqb, c.right_inv hb]
  · filter_upwards [hhn, hqd.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hxs)]
      with z hz hqz
    change e (c.symm (c (q z))) = _
    rw [c.left_inv hqz]
    exact manifoldProjection_right (hr hz)

private theorem embeddedField_eq_zero
    (he : Manifold.IsSmoothEmbedding (euclideanModel n) (euclideanModel k) ∞ e)
    (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ r U)
    (hr : MapsTo r U (range e)) (hfix : EqOn r id (U ∩ range e))
    {v : ∀ p : M, TangentSpace (euclideanModel n) p} {q : M} (hq : e q ∈ U) :
    embeddedField e v q = 0 ↔ v q = 0 := by
  let c := extChartAt (euclideanModel n) q
  let a := c q
  let f := e ∘ c.symm
  let s := c ∘ manifoldProjection e r
  have hqc : q ∈ c.source := mem_extChartAt_source q
  have ha : a ∈ c.target := c.map_source hqc
  have hfa : f a = e q := congrArg e (c.left_inv hqc)
  have hfax : f a ∈ U := hfa.symm ▸ hq
  obtain ⟨hsd, -, hsf, -⟩ := chartLift_germs he hU hs hr hfix ha hfax
  have hfd := (parameterization_smooth he.contMDiff ha).differentiableAt (by simp)
  have hsplit : (fderiv ℝ s (f a)).comp (fderiv ℝ f a) = ContinuousLinearMap.id ℝ _ := by
    have hh := (hsd.differentiableAt (by simp)).hasFDerivAt.comp a hfd.hasFDerivAt
    simpa only [fderiv_id] using ((hh.congr_of_eventuallyEq hsf.symm).fderiv).symm
  have hinj : Function.Injective (fderiv ℝ f a) := by
    intro z z' hz
    have h := congrArg (fun A : Euclidean n →L[ℝ] Euclidean n ↦ A z) hsplit
    have h' := congrArg (fun A : Euclidean n →L[ℝ] Euclidean n ↦ A z') hsplit
    change (fderiv ℝ s (f a)) (fderiv ℝ f a z) = z at h
    change (fderiv ℝ s (f a)) (fderiv ℝ f a z') = z' at h'
    rw [hz, h'] at h
    exact h.symm
  rw [embeddedField_in_chart he.contMDiff hqc]
  constructor
  · intro hh
    have hzero : coordinateField v q a = 0 := hinj (hh.trans (map_zero _).symm)
    have hv := (chartField_eq_zero ha).mp hzero
    rwa [c.left_inv hqc] at hv
  · intro hh
    have hzero : coordinateField v q a = 0 := (chartField_eq_zero ha).mpr
      (by change v (c.symm (c q)) = _; rwa [c.left_inv hqc])
    rw [show coordinateField v q (c q) = 0 from hzero, map_zero]

private def tubularField (e : M → Euclidean k) (r : Euclidean k → Euclidean k)
    (v : ∀ p : M, TangentSpace (euclideanModel n) p) (x : Euclidean k) : Euclidean k :=
  embeddedField e v (manifoldProjection e r x) + displacement r x

private theorem tubularField_eq_zero
    (he : Manifold.IsSmoothEmbedding (euclideanModel n) (euclideanModel k) ∞ e)
    (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ r U) (hsub : range e ⊆ U)
    (hmin : ∀ x ∈ U, r x ∈ range e ∧ ∀ p ∈ range e, dist x p ≤ dist x (r x) → p = r x)
    {v : ∀ p : M, TangentSpace (euclideanModel n) p} {x : Euclidean k} (hx : x ∈ U) :
    tubularField e r v x = 0 ↔ ∃ p : M, v p = 0 ∧ e p = x := by
  have hr : MapsTo r U (range e) := fun z hz ↦ (hmin z hz).1
  have hfix : EqOn r id (U ∩ range e) := by
    intro z hz
    exact ((hmin z hz.1).2 z hz.2 (by simp)).symm
  let q := manifoldProjection e r x
  have heq : e q = r x := manifoldProjection_right (hr hx)
  have ho := embeddedField_orthogonal he.contMDiff v (q := q) (x := x)
    (fun b ↦ by rw [heq]; exact projection_min hmin hx (mem_range_self b))
  rw [heq] at ho
  change embeddedField e v q + (x - r x) = 0 ↔ _
  constructor
  · intro hh
    have hh' := congrArg (fun z : Euclidean k ↦ ⟪x - r x, z⟫) hh
    rw [inner_add_right, inner_zero_right, ho, zero_add, real_inner_self_eq_norm_sq] at hh'
    have hz : x - r x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hh')
    rw [hz, add_zero] at hh
    exact ⟨q, (embeddedField_eq_zero he hU hs hr hfix (hsub (mem_range_self q))).mp hh,
      heq.trans (sub_eq_zero.mp hz).symm⟩
  · rintro ⟨p, hp, rfl⟩
    have hrp : r (e p) = e p := hfix ⟨hx, mem_range_self p⟩
    have hq : q = p := manifoldProjection_left he.isEmbedding.injective hrp
    rw [hq, hrp, sub_self, add_zero]
    exact (embeddedField_eq_zero he hU hs hr hfix hx).mpr hp

private theorem tubularField_det
    (he : Manifold.IsSmoothEmbedding (euclideanModel n) (euclideanModel k) ∞ e)
    (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ r U)
    (hr : MapsTo r U (range e)) (hfix : EqOn r id (U ∩ range e))
    {v : ∀ p : M, TangentSpace (euclideanModel n) p} {p : M} {a y : Euclidean n}
    {w : Euclidean n → Euclidean n} (ha : a ∈ (extChartAt (euclideanModel n) p).target)
    (hx : (e ∘ (extChartAt (euclideanModel n) p).symm) a ∈ U)
    (hw : DifferentiableAt ℝ w a) (hy : w a = y)
    (hv : coordinateField v p =ᶠ[𝓝 a] fun z ↦ w z - y) :
    (fderiv ℝ (tubularField e r v) ((e ∘ (extChartAt (euclideanModel n) p).symm) a)).det =
      (fderiv ℝ w a).det := by
  let c := extChartAt (euclideanModel n) p
  let f := e ∘ c.symm
  let q := manifoldProjection e r
  let x := f a
  let s := c ∘ q
  obtain ⟨hsd, hsa, hsf, hfs⟩ := chartLift_germs he hU hs hr hfix ha hx
  have hf := parameterization_smooth he.contMDiff ha
  have hxn : ∀ᶠ z in 𝓝 x, z ∈ U := hU.mem_nhds hx
  have hqd := manifoldProjection_smooth he ((hs x hx).contDiffAt hxn) (hxn.mono hr)
  have hqx : q x = c.symm a :=
    manifoldProjection_left he.isEmbedding.injective (hfix ⟨hx, mem_range_self _⟩)
  have hqxc : q x ∈ c.source := hqx.symm ▸ c.map_target ha
  have hh : tubularField e r v =ᶠ[𝓝 x] fun z ↦ fderiv ℝ f (s z) (w (s z) - y) + (z - r z) := by
    have hpre := hsd.continuousAt.preimage_mem_nhds (hsa.symm ▸ hv)
    filter_upwards [hpre, hqd.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source p).mem_nhds hqxc)] with z hz hqz
    change embeddedField e v (q z) + _ = _
    rw [embeddedField_in_chart he.contMDiff hqz, show coordinateField v p (c (q z)) = _ from hz]
    rfl
  rw [hh.fderiv_eq]
  exact det_chart_perturbation hf (hsd.differentiableAt (by simp)) hw hsa hsf hfs hy

end TubularField

section ChartPerturbation

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euclidean n) M]
    [IsManifold (euclideanModel n) ∞ M] [Nonempty M]
    {e : M → Euclidean k} {r : Euclidean k → Euclidean k}

private abbrev chartCenter (p : M) : Euclidean n := extChartAt (euclideanModel n) p p

private def chartPatch (p : M) (ρ : ℝ) : Set M :=
  (extChartAt (euclideanModel n) p).symm '' closedBall (chartCenter (n := n) p) ρ

private theorem chartPatch_compact {p : M} {ρ : ℝ}
    (hρ : closedBall (chartCenter (n := n) p) ρ ⊆ (extChartAt (euclideanModel n) p).target) :
    IsCompact (chartPatch (n := n) p ρ) :=
  (isCompact_closedBall _ _).image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hρ)

private theorem chartPatch_source {p : M} {ρ : ℝ}
    (hρ : closedBall (chartCenter (n := n) p) ρ ⊆ (extChartAt (euclideanModel n) p).target) :
    chartPatch (n := n) p ρ ⊆ (extChartAt (euclideanModel n) p).source := by
  rintro q ⟨a, ha, rfl⟩
  exact (extChartAt (euclideanModel n) p).map_target (hρ ha)

private theorem chart_ball_in_open {v : ∀ p : M, TangentSpace (euclideanModel n) p}
    (hzeros : IsDiscrete {p | v p = 0}) {p : M} (hp : v p = 0)
    {W : Set M} (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ ρ > 0, closedBall (chartCenter (n := n) p) ρ ⊆ (extChartAt (euclideanModel n) p).target ∧
      chartPatch (n := n) p ρ ⊆ W ∧
      ∀ x ∈ closedBall (chartCenter (n := n) p) ρ, coordinateField v p x = 0 ↔ x = chartCenter (n := n) p := by
  obtain ⟨ρ, hρ, ht, hzero⟩ := chart_ball_isolated hzeros hp
  let c := extChartAt (euclideanModel n) p
  have hpt : c p ∈ c.target := mem_extChartAt_target p
  have hcs := ((continuousOn_extChartAt_symm p) (c p) hpt).continuousAt
    ((isOpen_extChartAt_target p).mem_nhds hpt)
  have hn : c.symm ⁻¹' W ∈ 𝓝 (c p) :=
    hcs.preimage_mem_nhds (hW.mem_nhds ((c.left_inv (mem_extChartAt_source p)).symm ▸ hpW))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
  let s := min ρ (δ / 2)
  have hss : 0 < s := lt_min hρ (by positivity)
  have hsub := closedBall_subset_closedBall (min_le_left ρ (δ / 2))
    (x := c p)
  refine ⟨s, hss, hsub.trans ht, ?_, fun x hx ↦ hzero x (hsub hx)⟩
  exact image_subset_iff.mpr ((closedBall_subset_ball (show s < δ by
    exact (min_le_right _ _).trans_lt (by linarith))).trans hball)

private def chartCorrection (p : M) (β : ContDiffBump (chartCenter (n := n) p)) (y : Euclidean n)
    (q : M) : TangentSpace (euclideanModel n) q := by
  classical
  let c := extChartAt (euclideanModel n) p
  exact if q ∈ c.source then
    mfderiv (euclideanModel n) (euclideanModel n) c.symm (c q) (β (c q) • y) else 0

private theorem chartCorrection_outside {p q : M} {β : ContDiffBump (chartCenter (n := n) p)}
    (y : Euclidean n) (hq : q ∉ chartPatch (n := n) p β.rOut) : chartCorrection p β y q = 0 := by
  classical
  let c := extChartAt (euclideanModel n) p
  change (if q ∈ c.source then
    mfderiv (euclideanModel n) (euclideanModel n) c.symm (c q) (β (c q) • y) else 0) = _
  split_ifs with h
  · have hnc : c q ∉ closedBall (chartCenter (n := n) p) β.rOut :=
      fun hq' ↦ hq ⟨c q, hq', c.left_inv h⟩
    rw [β.zero_of_le_dist (le_of_not_ge hnc), zero_smul]
    exact (mfderiv (euclideanModel n) (euclideanModel n) c.symm (c q)).map_zero
  · rfl

private theorem chartCorrection_coordinate {p : M} {a : Euclidean n}
    (ha : a ∈ (extChartAt (euclideanModel n) p).target)
    (β : ContDiffBump (chartCenter (n := n) p)) (y : Euclidean n) :
    coordinateField (chartCorrection p β y) p a = β a • y := by
  classical
  let c := extChartAt (euclideanModel n) p
  let D := mfderiv (euclideanModel n) (euclideanModel n) c.symm a
  have hD : D.IsInvertible := chart_inverse_derivative ha
  change D.inverse (chartCorrection p β y (c.symm a)) = _
  have h : chartCorrection p β y (c.symm a) = D (β a • y) := by
    change (if c.symm a ∈ c.source then
      mfderiv (euclideanModel n) (euclideanModel n) c.symm (c (c.symm a)) (β (c (c.symm a)) • y)
        else 0) = _
    rw [if_pos (c.map_target ha), c.right_inv ha]
  rw [h]
  exact hD.inverse_apply_self (β a • y)

private theorem chartCorrection_embedded_smooth [T2Space M]
    (he : Manifold.IsSmoothEmbedding (euclideanModel n) (euclideanModel k) ∞ e)
    {p : M} (β : ContDiffBump (chartCenter (n := n) p)) (y : Euclidean n)
    (hβ : closedBall (chartCenter (n := n) p) β.rOut ⊆ (extChartAt (euclideanModel n) p).target)
    {x : Euclidean k} (hs : ContDiffAt ℝ ∞ r x) (hr : ∀ᶠ z in 𝓝 x, r z ∈ range e) :
    ContDiffAt ℝ ∞ (embeddedField e (chartCorrection p β y) ∘ manifoldProjection e r) x := by
  let c := extChartAt (euclideanModel n) p
  let q := manifoldProjection e r
  let s := c ∘ q
  let f := e ∘ c.symm
  have hq := manifoldProjection_smooth he hs hr
  by_cases h : q x ∈ c.source
  · have hl := chartLift_smooth he hs hr h
    have ha : s x ∈ c.target := c.map_source h
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) (s x) :=
      (parameterization_smooth he.contMDiff ha).fderiv_right (by simp)
    have hh := (hfd.comp x hl).clm_apply ((β.contDiffAt.comp x hl).smul (contDiffAt_const (c := y)))
    apply hh.congr_of_eventuallyEq
    filter_upwards [hq.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds h)]
      with z hz
    change embeddedField e (chartCorrection p β y) (q z) =
      fderiv ℝ f (s z) (β (s z) • y)
    rw [embeddedField_in_chart he.contMDiff hz, chartCorrection_coordinate (c.map_source hz)]
    rfl
  · have hno : q x ∈ (chartPatch (n := n) p β.rOut)ᶜ := fun hz ↦ h (chartPatch_source hβ hz)
    apply (contDiffAt_const (c := (0 : Euclidean k))).congr_of_eventuallyEq
    filter_upwards [hq.continuousAt.preimage_mem_nhds
      ((chartPatch_compact hβ).isClosed.isOpen_compl.mem_nhds hno)] with z hz
    change (mfderiv (euclideanModel n) (euclideanModel k) e (q z)) (chartCorrection p β y (q z)) = 0
    rw [show chartCorrection p β y (q z) = 0 from chartCorrection_outside y hz]
    exact (mfderiv (euclideanModel n) (euclideanModel k) e (q z)).map_zero

private def perturbField {ι : Type*} [Fintype ι]
    (p : ι → M) (β : ∀ i, ContDiffBump (chartCenter (n := n) (p i))) (y : ι → Euclidean n)
    (v : ∀ q : M, TangentSpace (euclideanModel n) q)
    (t : ℝ) (q : M) : TangentSpace (euclideanModel n) q :=
  v q - t • ∑ i, chartCorrection (p i) (β i) (y i) q

private theorem perturbField_outside {ι : Type*} [Fintype ι]
    {p : ι → M} {β : ∀ i, ContDiffBump (chartCenter (n := n) (p i))} {y : ι → Euclidean n}
    {v : ∀ q : M, TangentSpace (euclideanModel n) q} {t : ℝ} {q : M}
    (hq : ∀ i, q ∉ chartPatch (n := n) (p i) (β i).rOut) :
    perturbField p β y v t q = v q := by
  simp [perturbField, chartCorrection_outside _ (hq _)]

private theorem perturbField_coordinate {ι : Type*} [Fintype ι]
    {p : ι → M} {β : ∀ i, ContDiffBump (chartCenter (n := n) (p i))} {y : ι → Euclidean n}
    {v : ∀ q : M, TangentSpace (euclideanModel n) q} {t : ℝ} {i : ι}
    {a : Euclidean n} (ha : a ∈ (extChartAt (euclideanModel n) (p i)).target)
    (hd : ∀ j, j ≠ i → (extChartAt (euclideanModel n) (p i)).symm a ∉ chartPatch (n := n) (p j) (β j).rOut) :
    coordinateField (perturbField p β y v t) (p i) a =
      coordinateField v (p i) a - t • (β i a • y i) := by
  classical
  let c := extChartAt (euclideanModel n) (p i)
  let D := mfderiv (euclideanModel n) (euclideanModel n) c.symm a
  have hsum : (∑ j, chartCorrection (p j) (β j) (y j) (c.symm a)) =
      chartCorrection (p i) (β i) (y i) (c.symm a) :=
    Finset.sum_eq_single i (fun j _ hj ↦ chartCorrection_outside _ (hd j hj)) (by simp)
  change D.inverse (v (c.symm a) - t • ∑ j, chartCorrection (p j) (β j) (y j) (c.symm a)) =
    D.inverse (v (c.symm a)) - t • (show TangentSpace (euclideanModel n) a from β i a • y i)
  rw [hsum, map_sub, map_smul]
  exact congrArg (fun z : TangentSpace (euclideanModel n) a ↦ D.inverse (v (c.symm a)) - t • z) (chartCorrection_coordinate ha (β i) (y i))

private theorem tubularPerturbation_smooth [T2Space M] {ι : Type*} [Fintype ι]
    (he : Manifold.IsSmoothEmbedding (euclideanModel n) (euclideanModel k) ∞ e)
    {p : ι → M} {β : ∀ i, ContDiffBump (chartCenter (n := n) (p i))} {y : ι → Euclidean n}
    (hβ : ∀ i, closedBall (chartCenter (n := n) (p i)) (β i).rOut ⊆ (extChartAt (euclideanModel n) (p i)).target)
    {v : ∀ q : M, TangentSpace (euclideanModel n) q}
    (hv : ContMDiff (euclideanModel n) (euclideanModel n).tangent ∞
      (fun q => (⟨q, v q⟩ : TangentBundle (euclideanModel n) M)))
    {x : Euclidean k} (hs : ContDiffAt ℝ ∞ r x) (hr : ∀ᶠ z in 𝓝 x, r z ∈ range e) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Euclidean k ↦ tubularField e r (fun b ↦ z.1 • perturbField p β y v z.1 b) z.2)
      (t, x) := by
  let q := manifoldProjection e r
  have hc : ∀ i, ContDiffAt ℝ ∞ (embeddedField e (chartCorrection (p i) (β i) (y i)) ∘ q) x :=
    fun i ↦ chartCorrection_embedded_smooth he (β i) (y i) (hβ i) hs hr
  have hv' := (embeddedField_smooth he hv hs hr).comp (t, x) contDiffAt_snd
  have hd : ContDiffAt ℝ ∞ (displacement r) x := contDiffAt_id.sub hs
  have hsum : ContDiffAt ℝ ∞
      (fun z : ℝ × Euclidean k ↦ ∑ i, embeddedField e (chartCorrection (p i) (β i) (y i)) (q z.2))
      (t, x) := ContDiffAt.sum (fun i _ ↦ (hc i).comp (t, x) contDiffAt_snd)
  have h := (contDiffAt_fst.smul (hv'.sub (contDiffAt_fst.smul hsum))).add (hd.comp (t, x) contDiffAt_snd)
  convert h using 1
  funext z
  simp [tubularField, perturbField, embeddedField, map_sub, map_smul, map_sum, q] <;> rfl

end ChartPerturbation

private theorem local_region_index {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euclidean n) M] {p : M} {v : ∀ q : M, TangentSpace (euclideanModel n) q}
    {ρ : ℝ} (hρ : 0 < ρ)
    (ht : closedBall (chartCenter (n := n) p) ρ ⊆ (extChartAt (euclideanModel n) p).target)
    (hw : ∀ x ∈ closedBall (chartCenter (n := n) p) ρ, ContDiffAt ℝ ∞ (coordinateField v p) x)
    (hz : ∀ x ∈ closedBall (chartCenter (n := n) p) ρ, coordinateField v p x = 0 ↔ x = chartCenter (n := n) p) :
    ∃ d, HasRegionDegree (closedBall (chartCenter (n := n) p) ρ) (coordinateField v p) d ∧
      HasLocalIndex v p d := by
  let a := chartCenter (n := n) p
  let w := coordinateField v p
  let K := closedBall a ρ
  have hne x (hx : x ∈ sphere a ρ) : w x ≠ 0 := by
    intro hh
    have he := (hz x (sphere_subset_closedBall hx)).mp hh
    change x = a at he
    subst x
    exact hρ.ne' (by simpa using hx.symm : ρ = 0)
  obtain ⟨d, hd⟩ := exists_region_degree (isCompact_closedBall a ρ) hw
    (fun x hx ↦ hne x (frontier_closedBall_subset_sphere hx))
  refine ⟨d, hd, ?_⟩
  by_cases hn : n = 0
  · simp only [HasLocalIndex, if_pos hn]
    obtain ⟨W, hW, h0W, hD⟩ := hd
    have hdet (x : Euclidean n) : (fderiv ℝ w x).det = 1 :=
      LinearMap.det_eq_one_of_finrank_eq_zero (by simpa using hn) _
    have hr : RegularOn K w 0 := fun x _ ↦ by rw [hdet]; norm_num
    have hsum := (hD 0 h0W hr).2
    let z : degreeFiber K w 0 :=
      ⟨a, mem_closedBall_self hρ.le, (hz a (mem_closedBall_self hρ.le)).mpr rfl⟩
    have hs : signedFiber K w 0 = 1 := by
      unfold signedFiber
      rw [finsum_eq_single _ z]
      · simp [hdet, detSign]
      · intro x hx
        exact (hx (Subtype.ext ((hz x x.2.1).mp x.2.2))).elim
    exact hsum.symm.trans hs
  · letI : Nontrivial (Euclidean n) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using Nat.pos_of_ne_zero hn)
    simp only [HasLocalIndex, if_neg hn]
    exact ⟨ρ, hρ, ht, hz, ball_degree_normalized hρ hw hne hd⟩

end OMA.S_mo_81339

open OMA.S_mo_81339 Set Metric Filter
open scoped Manifold RealInnerProductSpace

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_81339.main := by
  classical
  intro n k M _ _ _ _ e he v hv hzeros ε r htube
  let S := range e
  let K := tube S ε
  have hS : IsCompact S := isCompact_range he.contMDiff.continuous
  have htube' := htube
  obtain ⟨hε, U, hU, hKU, hsm, hmin⟩ := htube
  have hK : IsCompact K := by
    change IsCompact (tube S ε)
    rw [tube_eq_cthickening hS hε.le]
    exact hS.cthickening
  have hSK : S ⊆ K := fun x hx ↦ ⟨x, hx, by simpa using hε.le⟩
  have hSU := hSK.trans hKU
  have hnf : ∀ q : M, e q ∉ frontier K := by
    intro q hq
    have hb : ball (e q) ε ⊆ K := fun x hx ↦ ⟨e q, mem_range_self q, hx.le⟩
    have hi : e q ∈ interior K := mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (ball_mem_nhds _ hε) hb)
    exact hq.2 hi
  have hr : MapsTo r U S := fun x hx ↦ (hmin x hx).1
  have hfix : EqOn r id (U ∩ S) := fun x hx ↦ ((hmin x hx.1).2 x hx.2 (by simp)).symm
  have hdiffR x (hx : x ∈ U) : ContDiffAt ℝ ∞ r x := (hsm x hx).contDiffAt (hU.mem_nhds hx)
  have hnear x (hx : x ∈ U) : ∀ᶠ z in 𝓝 x, r z ∈ S := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact hr hz
  rcases isEmpty_or_nonempty M with hM | hM
  · letI : IsEmpty M := hM
    refine ⟨fun _ ↦ 0, fun p ↦ isEmptyElim p.1, ?_⟩
    have hKe : K = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨a, ⟨p, _⟩, _⟩
      exact isEmptyElim p
    have hd : HasRegionDegree K (displacement r) 0 := by
      refine ⟨univ, isOpen_univ, mem_univ _, fun y _ _ ↦ ?_⟩
      have hF : degreeFiber K (displacement r) y = ∅ := by ext x; simp [hKe]
      refine ⟨hF.symm ▸ finite_empty, ?_⟩
      have hempty (x : Euclidean (k + 1)) (hx : x ∈ K) : False := by
        rw [hKe] at hx
        exact hx
      letI : IsEmpty (degreeFiber K (displacement r) y) := ⟨fun x ↦ hempty x.1 x.2.1⟩
      exact finsum_of_isEmpty _
    simpa using tube_degree_gauss hS htube' hd
  letI : Nonempty M := hM
  letI : T2Space M := he.isEmbedding.t2Space
  let Z := {q : M | v q = 0}
  have hz0 x (hx : x ∈ K) : tubularField e r v x = 0 ↔ x ∈ e '' Z := by
    simpa [Z] using tubularField_eq_zero he hU hsm hSU hmin (v := v) (hKU hx)
  have hzeroEq : degreeFiber K (tubularField e r v) 0 = e '' Z := by
    ext x
    exact ⟨fun hx ↦ (hz0 x hx.1).mp hx.2, fun hx ↦
      let h : x ∈ K := hSK (image_subset_range _ _ hx)
      ⟨h, (hz0 x h).mpr hx⟩⟩
  have hF0 x (hx : x ∈ K) : ContDiffAt ℝ ∞ (tubularField e r v) x :=
    (embeddedField_smooth he hv (hdiffR x (hKU hx)) (hnear x (hKU hx))).add
      (contDiffAt_id.sub (hdiffR x (hKU hx)))
  have hZf : Z.Finite := by
    have hcmp := compact_degreeFiber hK
      (fun x hx ↦ (hF0 x hx).continuousAt.continuousWithinAt) (y := 0)
    rw [hzeroEq] at hcmp
    exact (finite_image_iff he.isEmbedding.injective.injOn).mp
      (hcmp.finite (hzeros.image he.isEmbedding.isInducing))
  obtain ⟨W, hW, hWdis⟩ := hZf.t2_separation
  letI : Fintype Z := hZf.fintype
  let p : Z → M := Subtype.val
  let c (i : Z) := extChartAt (euclideanModel n) (p i)
  let a (i : Z) := chartCenter (n := n) (p i)
  let w (i : Z) := coordinateField v (p i)
  have hball (i : Z) := chart_ball_in_open hzeros i.2 (hW (p i)).2 (hW (p i)).1
  choose ρ hρ hρc hρW hρz using hball
  let B (i : Z) := closedBall (a i) (ρ i)
  let β (i : Z) : ContDiffBump (a i) := ⟨ρ i / 2, ρ i, by have := hρ i; positivity,
    by have := hρ i; linarith⟩
  let P (i : Z) := chartPatch (n := n) (p i) (ρ i)
  have hPdis {i j : Z} (hij : i ≠ j) : Disjoint (P i) (P j) :=
    (hWdis i.2 j.2 (fun hh ↦ hij (Subtype.ext hh))).mono (hρW i) (hρW j)
  have hw i x (hx : x ∈ B i) : ContDiffAt ℝ ∞ (w i) x := chartField_smooth hv (hρc i hx)
  choose d hd hlocal using fun i ↦ local_region_index (hρ i) (hρc i) (hw i) (hρz i)
  have hvals (i : Z) := chart_choose_regular_value
    (show 0 < ρ i / 2 by have := hρ i; positivity)
    (hw i) (fun x hx hz ↦ (hρz i x hx).mp hz) (hd i)
  choose y hyr hyfin hysum hynear using hvals
  let v' := perturbField p β y v 1
  let F := tubularField e r v'
  have hcoord (i : Z) (b : Euclidean n) (hb : b ∈ B i) :
      coordinateField v' (p i) b = w i b - β i b • y i := by
    have hother j (hj : j ≠ i) : (c i).symm b ∉ P j :=
      fun hz ↦ (Set.disjoint_left.mp (hPdis hj.symm)) ⟨b, hb, rfl⟩ hz
    simpa only [one_smul] using
      (perturbField_coordinate (β := β) (y := y) (v := v) (t := 1) (hρc i hb) hother)
  have hroot (i : Z) (b : Euclidean n) (hb : b ∈ B i) :
      v' ((c i).symm b) = 0 ↔ w i b = y i := by
    rw [← chartField_eq_zero (hρc i hb), hcoord i b hb, sub_eq_zero]
    constructor
    · intro hh
      have hnorm : ‖w i b‖ ≤ ‖y i‖ := by
        rw [hh, norm_smul, Real.norm_eq_abs, abs_of_nonneg (β i).nonneg]
        simpa using mul_le_mul_of_nonneg_right (β i).le_one (norm_nonneg (y i))
      have hβ1 := (β i).one_of_mem_closedBall (ball_subset_closedBall (hynear i b hb hnorm))
      simpa [hβ1] using hh
    · intro hh
      have hβ1 := (β i).one_of_mem_closedBall
        (ball_subset_closedBall (hynear i b hb (by rw [hh])))
      simp [hβ1, hh]
  have hgerm (i : Z) (b : Euclidean n) (hb : b ∈ B i) (hy : w i b = y i) :
      coordinateField v' (p i) =ᶠ[𝓝 b] fun z ↦ w i z - y i := by
    have hnear' := hynear i b hb (by rw [hy])
    filter_upwards [isOpen_ball.mem_nhds hnear'] with z hz
    have hz' : z ∈ B i := closedBall_subset_closedBall (show ρ i / 2 ≤ ρ i by
      have := hρ i
      linarith) (ball_subset_closedBall hz)
    rw [hcoord i z hz', (β i).one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]
  let C (i : Z) := degreeFiber (B i) (w i) (y i)
  letI (i : Z) : Fintype (C i) := (hyfin i).fintype
  let X (z : Σ i : Z, C i) : degreeFiber K F 0 := by
    let x := e ((c z.1).symm z.2)
    have hx : x ∈ K := hSK (mem_range_self _)
    exact ⟨x, hx, (tubularField_eq_zero he hU hsm hSU hmin (hKU hx)).mpr
      ⟨_, (hroot z.1 z.2 z.2.2.1).mpr z.2.2.2, rfl⟩⟩
  have hX : Function.Bijective X := by
    constructor
    · rintro ⟨i, b⟩ ⟨j, b'⟩ hh
      have heq : (c i).symm b = (c j).symm b' := he.isEmbedding.injective (congrArg Subtype.val hh)
      have hij : i = j := by
        by_contra hn
        exact (Set.disjoint_left.mp (hPdis hn)) ⟨b, b.2.1, rfl⟩
          (heq.symm ▸ (show (c j).symm b' ∈ P j from ⟨b', b'.2.1, rfl⟩))
      subst j
      have hb : b = b' := Subtype.ext ((c i).symm.injOn (hρc i b.2.1) (hρc i b'.2.1) heq)
      subst b'
      rfl
    · intro x
      obtain ⟨q, hq, hqeq⟩ :=
        (tubularField_eq_zero he hU hsm hSU hmin (hKU x.2.1)).mp x.2.2
      have hQ : ∃ i : Z, q ∈ P i := by
        by_contra! hn
        have hqv : v q = 0 := (perturbField_outside hn).symm.trans hq
        let i : Z := ⟨q, hqv⟩
        exact hn i ⟨a i, mem_closedBall_self (hρ i).le, (c i).left_inv (mem_extChartAt_source q)⟩
      obtain ⟨i, b, hb, hbq⟩ := hQ
      have hby : w i b = y i := (hroot i b hb).mp (hbq.symm ▸ hq)
      exact ⟨⟨i, b, hb, hby⟩, Subtype.ext ((congrArg e hbq).trans hqeq)⟩
  have hdet (z : Σ i : Z, C i) :
      (fderiv ℝ F (X z)).det = (fderiv ℝ (w z.1) z.2).det :=
    tubularField_det he hU hsm hr hfix (hρc z.1 z.2.2.1) (hKU (X z).2.1)
      ((hw z.1 z.2 z.2.2.1).differentiableAt (by simp)) z.2.2.2
      (hgerm z.1 z.2 z.2.2.1 z.2.2.2)
  have hreg : RegularOn K F 0 := by
    intro x hx
    obtain ⟨z, hz⟩ := hX.surjective ⟨x, hx⟩
    rw [← show (X z).1 = x from congrArg Subtype.val hz, hdet]
    exact hyr z.1 z.2 z.2.2
  have hsum : signedFiber K F 0 = ∑ᶠ i : Z, d i := by
    calc
      _ = ∑ᶠ z : Σ i : Z, C i, detSign (fderiv ℝ (w z.1) z.2).det := by
        symm
        exact finsum_eq_of_bijective X hX (fun z ↦ congrArg detSign (hdet z).symm)
      _ = ∑ᶠ i : Z, signedFiber (B i) (w i) (y i) := by
        simp only [signedFiber, finsum_eq_sum_of_fintype]
        exact Fintype.sum_sigma' (fun (i : Z) (b : C i) ↦ detSign (fderiv ℝ (w i) b).det)
      _ = _ := finsum_congr hysum
  let H (z : ℝ × Euclidean (k + 1)) :=
    tubularField e r (fun q ↦ z.1 • perturbField p β y v z.1 q) z.2
  have hH t (_ : t ∈ Icc (0 : ℝ) 1) x (hx : x ∈ K) :
      ContDiffAt ℝ ∞ H (t, x) :=
    tubularPerturbation_smooth he (β := β) (y := y) hρc hv
      (hdiffR x (hKU hx)) (hnear x (hKU hx)) t
  have havoid t (_ : t ∈ Icc (0 : ℝ) 1) x (hx : x ∈ frontier K) : H (t, x) ≠ 0 := by
    intro h
    obtain ⟨q, -, hq⟩ := (tubularField_eq_zero he hU hsm hSU hmin
      (hKU (hK.isClosed.frontier_subset hx))).mp h
    exact hnf q (hq.symm ▸ hx)
  have hH0 : (fun x ↦ H (0, x)) = displacement r := by
    funext x
    simp [H, tubularField, embeddedField]
    exact zero_add _
  have hH1 : (fun x ↦ H (1, x)) = F := by
    funext x
    simp [H, F, v', one_smul]
  have hreg1 : RegularOn K (fun x ↦ H (1, x)) 0 := hH1.symm ▸ hreg
  have hslice t (ht : t ∈ Icc (0 : ℝ) 1) x (hx : x ∈ K) :
      ContDiffAt ℝ ∞ (fun z ↦ H (t, z)) x :=
    (hH t ht x hx).comp x (contDiff_const.prodMk contDiff_id).contDiffAt
  obtain ⟨d0, hd0⟩ := exists_region_degree hK (hslice 0 (by norm_num)) (havoid 0 (by norm_num))
  obtain ⟨d1, hd1⟩ := exists_region_degree hK (hslice 1 (by norm_num)) (havoid 1 (by norm_num))
  have heq := region_degree_homotopy hK hH havoid hd0 hd1
  have hdd : d1 = ∑ᶠ i : Z, d i := by
    obtain ⟨V, hV, h0, hD⟩ := hd1
    have h := (hD 0 h0 hreg1).2
    rw [hH1] at h
    exact h.symm.trans hsum
  have hdisp : HasRegionDegree K (displacement r) (∑ᶠ i : Z, d i) := by
    rw [← hH0, ← hdd, ← heq]
    exact hd0
  exact ⟨d, hlocal, tube_degree_gauss hS htube' hdisp⟩
