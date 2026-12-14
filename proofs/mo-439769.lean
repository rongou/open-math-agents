import OMAStatements.S_mo_439769

/-
Crux (smooth Euclidean Morse lemma).
∀ {d : ℕ} {V : Set (Coordinates d)} {p : Coordinates d} {τ : Coordinates d → ℝ},
  IsOpen V → p ∈ V → ContDiffOn ℝ ∞ τ V → fderiv ℝ τ p = 0 →
  Function.Injective (fderiv ℝ (fun (x : Coordinates d) (i : Fin d) =>
    fderiv ℝ τ x (Pi.single i 1)) p) →
  ∃ (m : OpenPartialHomeomorph (Coordinates d) (Coordinates d)) (s : Fin d → ℝ),
    p ∈ m.source ∧ m.source ⊆ V ∧ m p = 0 ∧
    ContDiffOn ℝ ∞ m m.source ∧ ContDiffOn ℝ ∞ m.symm m.target ∧
    (∀ i : Fin d, s i = -1 ∨ s i = 1) ∧ ∀ x ∈ m.source,
      τ p - τ x = ∑ i, s i * (m x i) ^ 2.
-/

open Set MeasureTheory Filter Manifold Topology
open scoped ContDiff BigOperators Pointwise NNReal
open OMA.S_mo_439769

namespace OMA

private theorem regularValueAvoidingTimes {d : ℕ}
    {J : AmbientCoordinates d → AmbientCoordinates d} {U V : Set (AmbientCoordinates d)}
    (hJ : DifferentiableOn ℝ J U) (forbidden : Finset ℝ) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ a ∈ V, ∀ z ∈ U, J z = a →
      (fderivWithin ℝ J U z).det ≠ 0 ∧ z.2 ∉ forbidden := by
  let C : Set (AmbientCoordinates d) := {z ∈ U | (fderivWithin ℝ J U z).det = 0}
  let B (t : ℝ) : Set (AmbientCoordinates d) := {z ∈ U | z.2 = t}
  let μ : Measure (AmbientCoordinates d) := Measure.addHaar
  have hC : μ (J '' C) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
        (f' := fderivWithin ℝ J U) μ
    · intro z hz
      exact (hJ z hz.1).hasFDerivWithinAt.mono (fun _ hw => hw.1)
    · exact fun z hz => hz.2
  have hB (t : ℝ) : μ (J '' B t) = 0 := by
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      (hJ.mono (show B t ⊆ U from fun z hz => hz.1))
    let P : AmbientCoordinates d →L[ℝ] AmbientCoordinates d :=
      (ContinuousLinearMap.fst ℝ (Coordinates d) ℝ).prod 0
    let R : AmbientCoordinates d → AmbientCoordinates d := fun z => P z + (0, t)
    have hP : P.det = 0 := by
      change P.toLinearMap.det = 0
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
      intro he
      have hv : ((0, 1) : AmbientCoordinates d) ∈ P.toLinearMap.ker := by
        simp [P]
      rw [he] at hv
      simpa using hv
    have hR : μ (R '' B t) = 0 :=
      addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
        (fun z _ => (P.hasFDerivAt.add_const (0, t)).hasFDerivWithinAt)
        (fun _ _ => hP)
    refine measure_mono_null (t := R '' B t) ?_ hR
    intro z hz
    have hzt : z.2 = t := hz.2
    exact ⟨z, hz, by simp [R, P, ← hzt]⟩
  let bad := J '' C ∪ ⋃ t : forbidden, J '' B (t : ℝ)
  have hbad : μ bad = 0 := measure_union_null hC (measure_iUnion_null (fun t => hB t))
  have hnsub : ¬ V ⊆ bad := fun h => hV.measure_ne_zero μ hne (measure_mono_null h hbad)
  obtain ⟨a, ha, hab⟩ := not_subset.mp hnsub
  refine ⟨a, ha, ?_⟩
  intro z hz hj
  exact ⟨fun hc => hab (.inl ⟨z, ⟨hz, hc⟩, hj⟩), fun ht =>
    hab (.inr (mem_iUnion.mpr ⟨⟨z.2, ht⟩, z, ⟨hz, rfl⟩, hj⟩))⟩

private theorem regularValueAwayFromEnds {d : ℕ}
    {J : AmbientCoordinates d → AmbientCoordinates d} {U V : Set (AmbientCoordinates d)}
    (hJ : DifferentiableOn ℝ J U) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ a ∈ V, ∀ z ∈ U, J z = a →
      (fderivWithin ℝ J U z).det ≠ 0 ∧ z.2 ≠ 0 ∧ z.2 ≠ 1 := by
  obtain ⟨a, ha, h⟩ := regularValueAvoidingTimes hJ {0, 1} hV hne
  exact ⟨a, ha, fun z hz hj => ⟨(h z hz hj).1, by simpa using (h z hz hj).2⟩⟩

private theorem regularVaryingAffinePerturbation {d : ℕ}
    {J : AmbientCoordinates d → AmbientCoordinates d}
    {L : AmbientCoordinates d → AmbientCoordinates d →L[ℝ] AmbientCoordinates d}
    {U V : Set (AmbientCoordinates d)} (hU : UniqueDiffOn ℝ U)
    (hJ : DifferentiableOn ℝ J U) (hL : DifferentiableOn ℝ L U)
    (hi : ∀ z ∈ U, (L z).IsInvertible)
    (forbidden : Finset ℝ) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ a ∈ V, ∀ z ∈ U, J z - L z a = 0 →
      (fderivWithin ℝ (fun w => J w - L w a) U z).det ≠ 0 ∧ z.2 ∉ forbidden := by
  let P := fun z => (L z).inverse (J z)
  have hP : DifferentiableOn ℝ P U := by
    intro z hz
    have hInv : ContDiffAt ℝ 1 ContinuousLinearMap.inverse (L z) :=
      (hi z hz).contDiffAt_map_inverse
    have hLin := (hInv.differentiableAt (by simp)).comp_differentiableWithinAt z (hL z hz)
    exact hLin.clm_apply (hJ z hz)
  obtain ⟨a, ha, hreg⟩ := regularValueAvoidingTimes hP forbidden hV hne
  refine ⟨a, ha, ?_⟩
  intro z hz hza
  have hzP : P z = a := (hi z hz).inverse_apply_eq.mpr (sub_eq_zero.mp hza)
  have hLdet : (L z).det ≠ 0 := by
    rcases hi z hz with ⟨e, he⟩
    rw [← he]
    change e.toLinearEquiv.toLinearMap.det ≠ 0
    exact fun hd => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hd)
      (LinearMap.ker_eq_bot.mpr e.injective)
  have hval : EqOn (fun w => J w - L w a) (fun w => L w (P w - a)) U := by
    intro w hw
    have h := (hi w hw).inverse_apply_eq.mp (show (L w).inverse (J w) = P w from rfl)
    simp only [map_sub, ← h]
  have hDeriv := (hL z hz).hasFDerivWithinAt.clm_apply
    ((hP z hz).hasFDerivWithinAt.sub_const a)
  have hDeriv' : HasFDerivWithinAt (fun w => L w (P w - a))
      ((L z).comp (fderivWithin ℝ P U z)) U z := by
    simpa [hzP] using hDeriv
  have hDet := (hreg z hz hzP).1
  refine ⟨?_, (hreg z hz hzP).2⟩
  rw [(hDeriv'.congr hval (hval hz)).fderivWithin (hU z hz)]
  change ((L z).toLinearMap.comp (fderivWithin ℝ P U z).toLinearMap).det ≠ 0
  rw [LinearMap.det_comp]
  exact mul_ne_zero hLdet hDet

private noncomputable def spatialGradient {d : ℕ} (f : AmbientCoordinates d → ℝ)
    (U : Set (AmbientCoordinates d))
    (z : AmbientCoordinates d) : Coordinates d :=
  fun i => fderivWithin ℝ f U z (Pi.single i 1, 0)

private def spatialPairing {d : ℕ} (v w : Coordinates d) : ℝ :=
  ∑ i, v i * w i

private noncomputable def affineJet {d : ℕ} (f : AmbientCoordinates d → ℝ)
    (U : Set (AmbientCoordinates d))
    (z : AmbientCoordinates d) : AmbientCoordinates d :=
  let v := spatialGradient f U z
  (v, f z - spatialPairing v z.1)

private def spatialCovector {d : ℕ} (a : Coordinates d) : AmbientCoordinates d →L[ℝ] ℝ :=
  ∑ i : Fin d, a i •
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Coordinates d) ℝ)

private theorem spatialCovector_apply {d : ℕ} (a : Coordinates d) (z : AmbientCoordinates d) :
    spatialCovector a z = spatialPairing a z.1 := by
  simp [spatialCovector, spatialPairing, smul_eq_mul]

private theorem spatialGradient_sub_affine {d : ℕ} {f : AmbientCoordinates d → ℝ}
    {U : Set (AmbientCoordinates d)} {z : AmbientCoordinates d}
    (hf : DifferentiableWithinAt ℝ f U z) (hU : UniqueDiffWithinAt ℝ U z)
    (a : AmbientCoordinates d) :
    spatialGradient (fun x => f x - spatialCovector a.1 x - a.2) U z =
    spatialGradient f U z - a.1 := by
  have h := ((hf.hasFDerivWithinAt.sub
    (spatialCovector a.1).hasFDerivAt.hasFDerivWithinAt).sub_const a.2).fderivWithin hU
  change fderivWithin ℝ (fun x => f x - spatialCovector a.1 x - a.2) U z = _ at h
  funext i
  unfold spatialGradient
  rw [h]
  simp only [ContinuousLinearMap.sub_apply, Pi.sub_apply,
    spatialCovector_apply, spatialPairing]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private theorem affineJet_sub_affine {d : ℕ} {f : AmbientCoordinates d → ℝ}
    {U : Set (AmbientCoordinates d)} {z : AmbientCoordinates d}
    (hf : DifferentiableWithinAt ℝ f U z) (hU : UniqueDiffWithinAt ℝ U z)
    (a : AmbientCoordinates d) :
    affineJet (fun x => f x - spatialCovector a.1 x - a.2) U z = affineJet f U z - a := by
  rw [affineJet, affineJet, spatialGradient_sub_affine hf hU]
  apply Prod.ext
  · rfl
  change f z - spatialCovector a.1 z - a.2 -
    spatialPairing (spatialGradient f U z - a.1) z.1 =
    f z - spatialPairing (spatialGradient f U z) z.1 - a.2
  rw [spatialCovector_apply]
  have h (v w x : Coordinates d) : spatialPairing (v - w) x =
      spatialPairing v x - spatialPairing w x := by
    simp [spatialPairing, sub_mul, Finset.sum_sub_distrib]
  rw [h]
  ring

private theorem spatialGradient_contDiffOn {d : ℕ} {f : AmbientCoordinates d → ℝ}
    {U : Set (AmbientCoordinates d)} (hU : UniqueDiffOn ℝ U) (hf : ContDiffOn ℝ 2 f U) :
    ContDiffOn ℝ 1 (spatialGradient f U) U := by
  have hd := hf.fderivWithin (m := 1) hU (by norm_num)
  exact contDiffOn_pi.mpr fun i => hd.clm_apply contDiffOn_const

private theorem affineJet_contDiffOn {d : ℕ} {f : AmbientCoordinates d → ℝ}
    {U : Set (AmbientCoordinates d)} (hU : UniqueDiffOn ℝ U) (hf : ContDiffOn ℝ 2 f U) :
    ContDiffOn ℝ 1 (affineJet f U) U := by
  have hg := spatialGradient_contDiffOn hU hf
  have hp : ContDiffOn ℝ 1 (fun z : AmbientCoordinates d =>
      spatialPairing (spatialGradient f U z) z.1) U := by
    unfold spatialPairing
    apply ContDiffOn.sum
    intro i _
    exact ((contDiffOn_pi.mp hg) i).mul (by fun_prop)
  exact hg.prodMk ((hf.of_le (by norm_num)).sub hp)

private theorem affinePerturbation {d : ℕ} {f : AmbientCoordinates d → ℝ}
    {U V : Set (AmbientCoordinates d)} (hU : UniqueDiffOn ℝ U) (hf : ContDiffOn ℝ 2 f U)
    (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ a ∈ V, let g := fun z => f z - spatialCovector a.1 z - a.2
      ∀ z ∈ U, g z = 0 → spatialGradient g U z = 0 →
        (fderivWithin ℝ (affineJet g U) U z).det ≠ 0 ∧ z.2 ≠ 0 ∧ z.2 ≠ 1 := by
  have hJ := affineJet_contDiffOn hU hf
  obtain ⟨a, ha, hreg⟩ := regularValueAwayFromEnds
    (hJ.differentiableOn (by norm_num)) hV hne
  let g := fun z => f z - spatialCovector a.1 z - a.2
  have heq : EqOn (affineJet g U) (fun z => affineJet f U z - a) U := by
    intro z hz
    exact affineJet_sub_affine ((hf z hz).differentiableWithinAt (by norm_num)) (hU z hz) a
  refine ⟨a, ha, ?_⟩
  change ∀ z ∈ U, g z = 0 → spatialGradient g U z = 0 → _
  intro z hz hgz hgrad
  have hzero : affineJet g U z = 0 := by
    simp [affineJet, hgz, hgrad, spatialPairing]
  have hval : affineJet f U z = a := sub_eq_zero.mp ((heq hz).symm.trans hzero)
  obtain ⟨hdet, h0, h1⟩ := hreg z hz hval
  refine ⟨?_, h0, h1⟩
  have hderiv := (hJ.differentiableOn (by norm_num) z hz).hasFDerivWithinAt
  rw [((hderiv.sub_const a).congr heq (heq hz)).fderivWithin (hU z hz)]
  exact hdet

private theorem fderivWithin_affineJet_apply {d : ℕ} {f : AmbientCoordinates d → ℝ}
    {U : Set (AmbientCoordinates d)} {z : AmbientCoordinates d}
    (hf : DifferentiableWithinAt ℝ f U z)
    (hg : DifferentiableWithinAt ℝ (spatialGradient f U) U z)
    (hU : UniqueDiffWithinAt ℝ U z) (hzero : spatialGradient f U z = 0)
    (w : AmbientCoordinates d) :
    fderivWithin ℝ (affineJet f U) U z w =
      let D := fderivWithin ℝ (spatialGradient f U) U z w
      (D, fderivWithin ℝ f U z w - spatialPairing D z.1) := by
  let L := fderivWithin ℝ (spatialGradient f U) U z
  let P (i : Fin d) : Coordinates d →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let X := ContinuousLinearMap.fst ℝ (Coordinates d) ℝ
  have hterm (i : Fin d) : HasFDerivWithinAt
      (fun x => spatialGradient f U x i * x.1 i) (z.1 i • (P i).comp L) U z := by
    have hp := (P i).hasFDerivAt.comp_hasFDerivWithinAt z hg.hasFDerivWithinAt
    have hx := ((P i).comp X).hasFDerivAt.hasFDerivWithinAt (s := U) (x := z)
    change HasFDerivWithinAt
      ((fun x => spatialGradient f U x i) * ⇑((P i).comp X)) _ U z
    simpa [Function.comp_def, P, X, L, hzero, add_comm] using hp.mul hx
  have hp := HasFDerivWithinAt.sum (u := Finset.univ) (fun i _ => hterm i)
  have hj := hg.hasFDerivWithinAt.prodMk (hf.hasFDerivWithinAt.sub hp)
  have hdiff : HasFDerivWithinAt (affineJet f U)
      (L.prod (fderivWithin ℝ f U z - ∑ i, z.1 i • (P i).comp L)) U z := by
    change HasFDerivWithinAt
      (fun x => (spatialGradient f U x, f x - spatialPairing (spatialGradient f U x) x.1)) _ U z
    simpa only [spatialPairing, Pi.sub_apply, Finset.sum_apply, L] using hj
  rw [hdiff.fderivWithin hU]
  simp [L, P, spatialPairing, smul_eq_mul, mul_comm]

private theorem height_time_derivative_apply {d : ℕ} {f : AmbientCoordinates d → ℝ}
    {U : Set (AmbientCoordinates d)} {z : AmbientCoordinates d}
    (hzero : spatialGradient f U z = 0) (w : AmbientCoordinates d) :
    fderivWithin ℝ f U z w = w.2 * fderivWithin ℝ f U z (0, 1) := by
  have hw : (∑ i : Fin d, w.1 i • ((Pi.single i 1, 0) : AmbientCoordinates d)) +
      w.2 • ((0, 1) : AmbientCoordinates d) = w := by
    apply Prod.ext
    · have hp : (∑ i : Fin d, w.1 i • Pi.single i (1 : ℝ)) = w.1 := by
        funext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [Pi.single_eq_of_ne hij.symm]
        · simp
      simpa [Prod.fst_sum] using hp
    · simp [Prod.snd_sum]
  have hz (i : Fin d) : fderivWithin ℝ f U z (Pi.single i 1, 0) = 0 :=
    congrFun hzero i
  conv_lhs => rw [← hw]
  simp only [map_add, map_sum, map_smul, hz, smul_zero, Finset.sum_const_zero,
    zero_add, smul_eq_mul, mul_zero]

private theorem regular_height_derivatives {d : ℕ} {f : AmbientCoordinates d → ℝ}
    {U : Set (AmbientCoordinates d)} {z : AmbientCoordinates d}
    (hf : DifferentiableWithinAt ℝ f U z)
    (hg : DifferentiableWithinAt ℝ (spatialGradient f U) U z)
    (hU : UniqueDiffWithinAt ℝ U z) (hzero : spatialGradient f U z = 0)
    (hdet : (fderivWithin ℝ (affineJet f U) U z).det ≠ 0) :
    fderivWithin ℝ f U z (0, 1) ≠ 0 ∧
    Function.Injective (fun x : Coordinates d =>
      fderivWithin ℝ (spatialGradient f U) U z (x, 0)) := by
  let L := fderivWithin ℝ (affineJet f U) U z
  let e := L.toContinuousLinearEquivOfDetNeZero hdet
  have he (w : AmbientCoordinates d) : e w = L w :=
    L.toContinuousLinearEquivOfDetNeZero_apply hdet w
  have hL (w : AmbientCoordinates d) : L w =
      let D := fderivWithin ℝ (spatialGradient f U) U z w
      (D, w.2 * fderivWithin ℝ f U z (0, 1) - spatialPairing D z.1) := by
    dsimp only [L]
    rw [fderivWithin_affineJet_apply hf hg hU hzero, height_time_derivative_apply hzero w]
  constructor
  · obtain ⟨w, hw⟩ := e.surjective (0, 1)
    rw [he, hL] at hw
    intro ht
    have h₁ := congrArg Prod.fst hw
    have h₂ := congrArg Prod.snd hw
    change fderivWithin ℝ (spatialGradient f U) U z w = 0 at h₁
    simp [ht, h₁, spatialPairing] at h₂
  · intro x y hxy
    have hw : ((x, 0) : AmbientCoordinates d) = (y, 0) := by
      apply e.injective
      rw [he, he, hL, hL]
      simp only [hxy]
    exact congrArg Prod.fst hw

private theorem regular_affineJet_locally_injective {d : ℕ} {f : AmbientCoordinates d → ℝ}
    {U : Set (AmbientCoordinates d)} {z : AmbientCoordinates d}
    (hU : UniqueDiffOn ℝ U) (hf : ContDiffOn ℝ 2 f U) (hz : U ∈ nhds z)
    (hdet : (fderivWithin ℝ (affineJet f U) U z).det ≠ 0) :
    ∀ᶠ w in nhds z, affineJet f U w = affineJet f U z → w = z := by
  let J := affineJet f U
  let L := fderivWithin ℝ J U z
  let e := L.toContinuousLinearEquivOfDetNeZero hdet
  have hJ : ContDiffAt ℝ 1 J z := (affineJet_contDiffOn hU hf).contDiffAt hz
  have hD : HasStrictFDerivAt J e.toContinuousLinearMap z := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    simpa only [L, fderivWithin_of_mem_nhds hz] using hJ.hasStrictFDerivAt (by norm_num)
  have hleft := hD.eventually_left_inverse
  have hbase := hleft.self_of_nhds
  filter_upwards [hleft] with w hw heq
  rw [← hw, show J w = J z from heq, hbase]

private theorem finite_regular_affineJet_zeroSet {d : ℕ} {f : AmbientCoordinates d → ℝ}
    {U S : Set (AmbientCoordinates d)} (hU : UniqueDiffOn ℝ U) (hf : ContDiffOn ℝ 2 f U)
    (hS : IsCompact S) (hSU : S ⊆ U)
    (hregular : ∀ z ∈ S, affineJet f U z = 0 →
      U ∈ nhds z ∧ (fderivWithin ℝ (affineJet f U) U z).det ≠ 0) :
    {z ∈ S | affineJet f U z = 0}.Finite := by
  have hcont := (affineJet_contDiffOn hU hf).continuousOn.mono hSU
  have hclosed : IsClosed {z ∈ S | affineJet f U z = 0} :=
    hcont.preimage_isClosed_of_isClosed hS.isClosed isClosed_singleton
  apply (hS.of_isClosed_subset hclosed (fun z hz => hz.1)).finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro z hz
  obtain ⟨hUz, hdet⟩ := hregular z hz.1 hz.2
  have hlocal := regular_affineJet_locally_injective hU hf hUz hdet
  obtain ⟨W, hW, ho, hWz⟩ := mem_nhds_iff.mp hlocal
  refine ⟨W, ho, Subset.antisymm ?_ ?_⟩
  · rintro w ⟨hw, hws⟩
    exact hW hw (hws.2.trans hz.2.symm)
  · intro w hw
    obtain rfl : w = z := hw
    exact ⟨hWz, hz⟩


private theorem normalDerivative_transfer {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {K : Set M} {F : N → M} {p : N}
    (hF : ContMDiffAt (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, AmbientCoordinates d)) ∞ F p)
    (c b : SmoothChart (X := M) (E := AmbientCoordinates d))
    (hK : F p ∈ K) (hc : F p ∈ c.chart.source) (hb : F p ∈ b.chart.source)
    (hfc : Flattens K c) (hfb : Flattens K b)
    (hzero : mfderiv (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ))
      (fun x => (c.chart (F x)).2) p = 0) :
    mfderiv (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ))
      (fun x => (b.chart (F x)).2) p = 0 := by
  let u : N → AmbientCoordinates d := fun x => c.chart (F x)
  let φ : AmbientCoordinates d → ℝ := fun y => (b.chart (c.chart.symm y)).2
  let S := ContinuousLinearMap.snd ℝ (Coordinates d) ℝ
  let I : Coordinates d →L[ℝ] AmbientCoordinates d := (ContinuousLinearMap.id ℝ _).prod 0
  have huu : ContMDiffAt (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, AmbientCoordinates d)) ∞ u p :=
    (c.smoothToFun.contMDiffAt (c.chart.open_source.mem_nhds hc)).comp p hF
  have huc : u p ∈ c.chart.target := c.chart.map_source hc
  have hcinv := c.smoothInvFun.contMDiffAt (c.chart.open_target.mem_nhds huc)
  have hleft : c.chart.symm (u p) = F p := c.chart.left_inv hc
  have hbc : c.chart.symm (u p) ∈ b.chart.source := hleft ▸ hb
  have hbt := b.smoothToFun.contMDiffAt (b.chart.open_source.mem_nhds hbc)
  have hφm : ContMDiffAt (𝓘(ℝ, AmbientCoordinates d)) (𝓘(ℝ, ℝ)) ∞ φ (u p) :=
    (S.contDiff.contMDiff.contMDiffAt).comp (u p) (hbt.comp (u p) hcinv)
  have hφ : DifferentiableAt ℝ φ (u p) :=
    hφm.contDiffAt.differentiableAt (by simp)
  have hu0 : (u p).2 = 0 := (hfc _ hc).mp hK
  have hI : I (u p).1 = u p := Prod.ext rfl (by simpa [I] using hu0.symm)
  have hnear : ∀ᶠ y in nhds (u p), y ∈ c.chart.target ∧ c.chart.symm y ∈ b.chart.source := by
    have h₁ := c.chart.open_target.eventually_mem huc
    have h₂ := hcinv.continuousAt.preimage_mem_nhds (b.chart.open_source.mem_nhds hbc)
    exact h₁.and h₂
  have hevent : (φ ∘ I) =ᶠ[nhds (u p).1] (fun _ => (0 : ℝ)) := by
    have hInear : Tendsto I (nhds (u p).1) (nhds (u p)) := by
      have hT : Tendsto I (nhds (u p).1) (nhds (I (u p).1)) := I.continuous.continuousAt
      rwa [hI] at hT
    filter_upwards [hInear.eventually hnear] with x hx
    have hh : c.chart.symm (I x) ∈ K := by
      apply (hfc _ (c.chart.map_target hx.1)).mpr
      rw [c.chart.right_inv hx.1]
      rfl
    exact (hfb _ hx.2).mp hh
  have hD : (fderiv ℝ φ (u p)).comp I = 0 := by
    have hd : HasFDerivAt φ (fderiv ℝ φ (u p)) (I (u p).1) := by
      rw [hI]
      exact hφ.hasFDerivAt
    rw [← (hd.comp _ I.hasFDerivAt).fderiv, hevent.fderiv_eq]
    exact (hasFDerivAt_const (c := (0 : ℝ)) (x := (u p).1)).fderiv
  have hS : S.comp (mfderiv (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, AmbientCoordinates d)) u p) = 0 := by
    have hSm : ContMDiffAt (𝓘(ℝ, AmbientCoordinates d)) (𝓘(ℝ, ℝ)) ∞ S (u p) :=
      S.contDiff.contMDiff.contMDiffAt
    have h := mfderiv_comp p (hSm.mdifferentiableAt (by simp)) (huu.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, S.hasFDerivAt.fderiv] at h
    change mfderiv (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) (S ∘ u) p = 0 at hzero
    exact h.symm.trans hzero
  have hcongr : (fun x => (b.chart (F x)).2) =ᶠ[nhds p] (φ ∘ u) := by
    filter_upwards [hF.continuousAt.preimage_mem_nhds (c.chart.open_source.mem_nhds hc)] with x hx
    change (b.chart (F x)).2 = (b.chart (c.chart.symm (c.chart (F x)))).2
    rw [c.chart.left_inv hx]
  rw [hcongr.mfderiv_eq, mfderiv_comp p (hφm.mdifferentiableAt (by simp))
    (huu.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv]
  ext v
  let w := mfderiv (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, AmbientCoordinates d)) u p v
  change fderiv ℝ φ (u p) w = 0
  have hw0 : w.2 = 0 := DFunLike.congr_fun hS v
  have hw : I w.1 = w := Prod.ext rfl (by simpa [I] using hw0.symm)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply, hw]
    using DFunLike.congr_fun hD w.1

private theorem tangency_iff_height {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {K : Set M} {G : N × Time → M} {z : N × Time} (hG : SmoothIsotopy (d := d) G)
    (b : SmoothChart (X := M) (E := AmbientCoordinates d))
    (hb : G z ∈ b.chart.source) (hfb : Flattens K b) :
    Tangency (d := d) K G z ↔
      (b.chart (G z)).2 = 0 ∧
      mfderiv (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ))
        (fun x : N => (b.chart (G (x, z.2))).2) z.1 = 0 := by
  constructor
  · rintro ⟨hK, c, hc, hfc, hzero⟩
    exact ⟨(hfb _ hb).mp hK,
      normalDerivative_transfer (hG.2 z.2).contMDiff.contMDiffAt c b hK hc hb hfc hfb hzero⟩
  · rintro ⟨hK, hzero⟩
    exact ⟨(hfb _ hb).mpr hK, b, hb, hfb, hzero⟩

private theorem chartIsotopy_contMDiffOn {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {G : N × Time → M} (hG : SmoothIsotopy (d := d) G)
    (a : SmoothChart (X := N) (E := Coordinates d))
    {U : Set (AmbientCoordinates d)} (hU : U ⊆ a.chart.target ×ˢ Icc 0 1) :
    ContMDiffOn (𝓘(ℝ, AmbientCoordinates d)) (𝓘(ℝ, AmbientCoordinates d)) ∞
      (fun x : AmbientCoordinates d => G (a.chart.symm x.1, clampTime x.2)) U := by
  let P := ContinuousLinearMap.fst ℝ (Coordinates d) ℝ
  let S := ContinuousLinearMap.snd ℝ (Coordinates d) ℝ
  have hP : ContMDiff (𝓘(ℝ, AmbientCoordinates d)) (𝓘(ℝ, Coordinates d)) ∞ P :=
    P.contDiff.contMDiff
  have hS : ContMDiff (𝓘(ℝ, AmbientCoordinates d)) (𝓘(ℝ, ℝ)) ∞ S :=
    S.contDiff.contMDiff
  have ha₁ := a.smoothInvFun.comp (hP.contMDiffOn (s := U)) (fun x hx => (hU hx).1)
  have ha := ha₁.prodMk (hS.contMDiffOn (s := U))
  exact hG.1.comp ha (fun x hx => (hU hx).2)

private theorem chartHeight_contDiffOn {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {G : N × Time → M} (hG : SmoothIsotopy (d := d) G)
    (a : SmoothChart (X := N) (E := Coordinates d))
    (b : SmoothChart (X := M) (E := AmbientCoordinates d))
    {U : Set (AmbientCoordinates d)} (hU : U ⊆ a.chart.target ×ˢ Icc 0 1)
    (hb : ∀ x ∈ U, G (a.chart.symm x.1, clampTime x.2) ∈ b.chart.source) :
    ContDiffOn ℝ ∞ (fun x : AmbientCoordinates d =>
      (b.chart (G (a.chart.symm x.1, clampTime x.2))).2) U := by
  let S := ContinuousLinearMap.snd ℝ (Coordinates d) ℝ
  have hS : ContMDiff (𝓘(ℝ, AmbientCoordinates d)) (𝓘(ℝ, ℝ)) ∞ S := S.contDiff.contMDiff
  have hbU := b.smoothToFun.comp (chartIsotopy_contMDiffOn hG a hU) hb
  exact (hS.comp_contMDiffOn hbU).contDiffOn

private theorem clampTime_coe (t : Time) : clampTime t = t := by
  apply Subtype.ext
  change max 0 (min 1 (t : ℝ)) = (t : ℝ)
  rw [min_eq_right t.2.2, max_eq_right t.2.1]

private theorem smoothIsotopy_continuous {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    {G : N × Time → M} (hG : SmoothIsotopy (d := d) G) : Continuous G := by
  have hi : Continuous (fun z : N × Time => (z.1, (z.2 : ℝ))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have h : ContinuousOn G univ := by
    simpa only [Function.comp_def, clampTime_coe] using
      hG.1.continuousOn.comp (hi.continuousOn (s := univ)) (fun z _ => z.2.2)
  exact continuousOn_univ.mp h

private theorem chartHeight_gradient_zero_iff {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {G : N × Time → M} (hG : SmoothIsotopy (d := d) G)
    (a : SmoothChart (X := N) (E := Coordinates d))
    (b : SmoothChart (X := M) (E := AmbientCoordinates d))
    (z : N × Time) (ha : z.1 ∈ a.chart.source) (hb : G z ∈ b.chart.source)
    {U : Set (AmbientCoordinates d)}
    (hU : U ⊆ a.chart.target ×ˢ Icc 0 1)
    (hbU : ∀ x ∈ U, G (a.chart.symm x.1, clampTime x.2) ∈ b.chart.source)
    (hsl : {x : Coordinates d | (x, (z.2 : ℝ)) ∈ U} ∈ nhds (a.chart z.1)) :
    let f := fun x : AmbientCoordinates d => (b.chart (G (a.chart.symm x.1, clampTime x.2))).2
    spatialGradient f U (a.chart z.1, (z.2 : ℝ)) = 0 ↔
      mfderiv (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ))
        (fun x : N => (b.chart (G (x, z.2))).2) z.1 = 0 := by
  let f := fun x : AmbientCoordinates d => (b.chart (G (a.chart.symm x.1, clampTime x.2))).2
  let F := fun x : N => (b.chart (G (x, z.2))).2
  let p := a.chart z.1
  let u : AmbientCoordinates d := (p, (z.2 : ℝ))
  let I : Coordinates d →L[ℝ] AmbientCoordinates d := (ContinuousLinearMap.id ℝ _).prod 0
  let ι : Coordinates d → AmbientCoordinates d := fun x => I x + (0, (z.2 : ℝ))
  have hι (x : Coordinates d) : ι x = (x, (z.2 : ℝ)) := by simp [ι, I]
  have hp : p ∈ {x : Coordinates d | (x, (z.2 : ℝ)) ∈ U} := mem_of_mem_nhds hsl
  have hpin : u ∈ U := hp
  have hf := chartHeight_contDiffOn hG a b hU hbU
  have hιd : HasFDerivWithinAt ι I (ι ⁻¹' U) p :=
    (I.hasFDerivAt.add_const (0, (z.2 : ℝ))).hasFDerivWithinAt
  have hFcomp : f ∘ ι = F ∘ a.chart.symm := by
    funext x
    change (b.chart (G (a.chart.symm (ι x).1, clampTime (ι x).2))).2 =
      (b.chart (G (a.chart.symm x, z.2))).2
    simp [hι, clampTime_coe]
  have hd : HasFDerivWithinAt f (fderivWithin ℝ f U u) U (ι p) := by
    rw [hι]
    exact ((hf u hpin).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hnh : ι ⁻¹' U ∈ nhds p := by simpa only [preimage, hι] using hsl
  have hderiv : fderiv ℝ (F ∘ a.chart.symm) p = (fderivWithin ℝ f U u).comp I := by
    have h := hd.comp p hιd (mapsTo_preimage ι U)
    rw [hFcomp] at h
    exact (h.hasFDerivAt hnh).fderiv
  have hgrad : spatialGradient f U u = 0 ↔ (fderivWithin ℝ f U u).comp I = 0 := by
    constructor
    · intro hzero
      ext v
      change fderivWithin ℝ f U u (v, 0) = 0
      rw [height_time_derivative_apply hzero]
      simp
    · intro hzero
      funext i
      exact DFunLike.congr_fun hzero (Pi.single i 1)
  let S := ContinuousLinearMap.snd ℝ (Coordinates d) ℝ
  have hS : ContMDiff (𝓘(ℝ, AmbientCoordinates d)) (𝓘(ℝ, ℝ)) ∞ S := S.contDiff.contMDiff
  have hF : ContMDiffAt (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ F z.1 :=
    hS.contMDiffAt.comp z.1 ((b.smoothToFun.contMDiffAt (b.chart.open_source.mem_nhds hb)).comp
      z.1 (hG.2 z.2).contMDiff.contMDiffAt)
  have hap : a.chart.symm p = z.1 := a.chart.left_inv ha
  have hainv := a.smoothInvFun.contMDiffAt (a.chart.open_target.mem_nhds (a.chart.map_source ha))
  have hF' : ContMDiffAt (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ F (a.chart.symm p) :=
    hap.symm ▸ hF
  have hga := hF'.comp p hainv
  have hgf := mfderiv_comp p (hF'.mdifferentiableAt (by simp)) (hainv.mdifferentiableAt (by simp))
  have hto : ContMDiffAt (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Coordinates d)) ∞
      (a.chart : N → Coordinates d) z.1 :=
    a.smoothToFun.contMDiffAt (a.chart.open_source.mem_nhds ha)
  have heq : F =ᶠ[nhds z.1] ((F ∘ a.chart.symm) ∘ a.chart) := by
    filter_upwards [a.chart.open_source.eventually_mem ha] with x hx
    simp [Function.comp_def, a.chart.left_inv hx]
  change spatialGradient f U u = 0 ↔ mfderiv (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) F z.1 = 0
  rw [hgrad, ← hderiv]
  constructor
  · intro h
    have h₁ : mfderiv (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) (F ∘ a.chart.symm) p = 0 :=
      mfderiv_eq_fderiv.trans h
    have hcomp := mfderiv_comp z.1 (hga.mdifferentiableAt (by simp))
      (hto.mdifferentiableAt (by simp))
    exact heq.mfderiv_eq.trans (hcomp.trans (by
      change (mfderiv (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) (F ∘ a.chart.symm) p).comp _ = 0
      rw [h₁]
      exact ContinuousLinearMap.ext (fun _ => rfl)))
  · intro h
    have h₁ : mfderiv (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) F (a.chart.symm p) = 0 := by
      rwa [hap]
    exact mfderiv_eq_fderiv.symm.trans (hgf.trans (by
      rw [h₁]
      exact ContinuousLinearMap.ext (fun _ => rfl)))

private def timeSlab (d : ℕ) : Set (AmbientCoordinates d) :=
  univ ×ˢ Icc 0 1

private theorem uniqueDiffOn_timeSlab (d : ℕ) : UniqueDiffOn ℝ (timeSlab d) :=
  uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one

private theorem chartRegion {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {G : N × Time → M} (hG : SmoothIsotopy (d := d) G)
    (a : SmoothChart (X := N) (E := Coordinates d))
    (b : SmoothChart (X := M) (E := AmbientCoordinates d))
    (z : N × Time) (ha : z.1 ∈ a.chart.source) (hb : G z ∈ b.chart.source) :
    ∃ W : Set (AmbientCoordinates d), IsOpen W ∧ (a.chart z.1, (z.2 : ℝ)) ∈ W ∧
      timeSlab d ∩ W ⊆ a.chart.target ×ˢ Icc 0 1 ∧
      ∀ x ∈ timeSlab d ∩ W, G (a.chart.symm x.1, clampTime x.2) ∈ b.chart.source := by
  let u : AmbientCoordinates d := (a.chart z.1, (z.2 : ℝ))
  let U := a.chart.target ×ˢ Icc (0 : ℝ) 1
  let F := fun x : AmbientCoordinates d => G (a.chart.symm x.1, clampTime x.2)
  have hu : u ∈ U := ⟨a.chart.map_source ha, z.2.2⟩
  have hFu : F u ∈ b.chart.source := by
    simpa [F, u, a.chart.left_inv ha, clampTime_coe] using hb
  have hF : ContinuousOn F U := (chartIsotopy_contMDiffOn hG a Subset.rfl).continuousOn
  have hpre : F ⁻¹' b.chart.source ∈ nhdsWithin u U :=
    (hF u hu) (b.chart.open_source.mem_nhds hFu)
  obtain ⟨V, hV, hVs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
  obtain ⟨V', hV'V, hV', huV'⟩ := mem_nhds_iff.mp hV
  let W := V' ∩ (a.chart.target ×ˢ (univ : Set ℝ))
  have hW : IsOpen W := hV'.inter (a.chart.open_target.prod isOpen_univ)
  have hWU : timeSlab d ∩ W ⊆ U := fun x hx => ⟨hx.2.2.1, hx.1.2⟩
  exact ⟨W, hW, ⟨huV', hu.1, mem_univ _⟩, hWU,
    fun x hx => hVs ⟨hV'V hx.2.1, hWU hx⟩⟩

private theorem tangency_iff_affineJet_zero {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {K : Set M} {G : N × Time → M} (hG : SmoothIsotopy (d := d) G)
    (a : SmoothChart (X := N) (E := Coordinates d))
    (b : SmoothChart (X := M) (E := AmbientCoordinates d)) (hfb : Flattens K b)
    {W : Set (AmbientCoordinates d)} (hW : IsOpen W)
    (hU : timeSlab d ∩ W ⊆ a.chart.target ×ˢ Icc 0 1)
    (hbU : ∀ x ∈ timeSlab d ∩ W, G (a.chart.symm x.1, clampTime x.2) ∈ b.chart.source)
    (z : N × Time) (ha : z.1 ∈ a.chart.source) (hz : (a.chart z.1, (z.2 : ℝ)) ∈ W) :
    let f := fun x : AmbientCoordinates d => (b.chart (G (a.chart.symm x.1, clampTime x.2))).2
    Tangency (d := d) K G z ↔ affineJet f (timeSlab d ∩ W) (a.chart z.1, (z.2 : ℝ)) = 0 := by
  let U := timeSlab d ∩ W
  let p := a.chart z.1
  let u : AmbientCoordinates d := (p, (z.2 : ℝ))
  let f := fun x : AmbientCoordinates d => (b.chart (G (a.chart.symm x.1, clampTime x.2))).2
  have hu : u ∈ U := ⟨⟨mem_univ _, z.2.2⟩, hz⟩
  have hzu : G (a.chart.symm u.1, clampTime u.2) = G z := by
    simp [u, p, a.chart.left_inv ha, clampTime_coe]
  have hb : G z ∈ b.chart.source := hzu ▸ hbU u hu
  have hsl : {x : Coordinates d | (x, (z.2 : ℝ)) ∈ U} ∈ nhds p := by
    have h : Continuous (fun x : Coordinates d => (x, (z.2 : ℝ))) :=
      continuous_id.prodMk continuous_const
    filter_upwards [h.continuousAt (x := p) (hW.mem_nhds hz)] with x hx
    exact ⟨⟨mem_univ _, z.2.2⟩, hx⟩
  have hval : f u = (b.chart (G z)).2 := congrArg (fun q => (b.chart q).2) hzu
  have hgrad := chartHeight_gradient_zero_iff hG a b z ha hb hU hbU hsl
  change Tangency (d := d) K G z ↔ affineJet f U u = 0
  refine (tangency_iff_height hG b hb hfb).trans
    ((and_congr (congrArg (fun v : ℝ => v = 0) hval.symm).to_iff hgrad.symm).trans ?_)
  constructor
  · rintro ⟨h0, hg⟩
    apply Prod.ext
    · exact hg
    · change f u - spatialPairing (spatialGradient f U u) u.1 = 0
      rw [h0, hg]
      simp [spatialPairing]
  · intro h
    have hg : spatialGradient f U u = 0 := congrArg Prod.fst h
    exact ⟨by simpa [affineJet, hg, spatialPairing] using congrArg Prod.snd h, hg⟩

private def isotopyCoordinates {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (Coordinates d) N] (a : SmoothChart (X := N) (E := Coordinates d))
    (z : N × Time) : AmbientCoordinates d := (a.chart z.1, (z.2 : ℝ))

private theorem continuousAt_isotopyCoordinates {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (Coordinates d) N] (a : SmoothChart (X := N) (E := Coordinates d))
    {z : N × Time} (ha : z.1 ∈ a.chart.source) : ContinuousAt (isotopyCoordinates a) z := by
  have h := a.smoothToFun.continuousOn.continuousAt (a.chart.open_source.mem_nhds ha)
  exact (h.comp continuous_fst.continuousAt).prodMk
    (continuous_subtype_val.comp continuous_snd).continuousAt

private theorem tangencies_isClosed {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N] [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {K : Set M} (hK : ClosedHypersurface (d := d) K)
    {G : N × Time → M} (hG : SmoothIsotopy (d := d) G) :
    IsClosed {z | Tangency (d := d) K G z} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  change ¬ Tangency (d := d) K G z at hz
  by_cases hKz : G z ∈ K
  · obtain ⟨b, hb, hfb⟩ := hK.2 (G z) hKz
    let a : SmoothChart (X := N) (E := Coordinates d) :=
      ⟨chartAt (Coordinates d) z.1, contMDiffOn_chart, contMDiffOn_chart_symm⟩
    have ha : z.1 ∈ a.chart.source := mem_chart_source _ _
    obtain ⟨W, hW, hWz, hU, htarget⟩ := chartRegion hG a b z ha hb
    let U := timeSlab d ∩ W
    let f := fun x : AmbientCoordinates d => (b.chart (G (a.chart.symm x.1, clampTime x.2))).2
    let e := isotopyCoordinates a
    have he : ContinuousAt e z := continuousAt_isotopyCoordinates a ha
    have hWev : ∀ᶠ w in nhds z, e w ∈ W := he (hW.mem_nhds hWz)
    have hUev : ∀ᶠ w in nhds z, e w ∈ U := by
      filter_upwards [hWev] with w hw
      exact ⟨⟨mem_univ _, w.2.2⟩, hw⟩
    have haev : ∀ᶠ w : N × Time in nhds z, w.1 ∈ a.chart.source :=
      continuous_fst.continuousAt (a.chart.open_source.mem_nhds ha)
    have hf : ContDiffOn ℝ 2 f U := contDiffOn_infty.mp (chartHeight_contDiffOn hG a b hU htarget) 2
    have hj := (affineJet_contDiffOn ((uniqueDiffOn_timeSlab d).inter hW) hf).continuousOn
    have h0 : affineJet f U (e z) ≠ 0 := fun h =>
      hz ((tangency_iff_affineJet_zero hG a b hfb hW hU htarget z ha hWz).mpr h)
    have heU : Tendsto e (nhds z) (nhdsWithin (e z) U) :=
      tendsto_nhdsWithin_iff.mpr ⟨he, hUev⟩
    have hjT : Tendsto (affineJet f U) (nhdsWithin (e z) U) (nhds (affineJet f U (e z))) :=
      hj (e z) hUev.self_of_nhds
    have hcont : ContinuousAt (affineJet f U ∘ e) z := hjT.comp heU
    have h0ev : ∀ᶠ w in nhds z, affineJet f U (e w) ≠ 0 :=
      hcont (isOpen_compl_singleton.mem_nhds h0)
    filter_upwards [haev, hWev, h0ev] with w hwa hwW hw0
    exact fun ht => hw0 ((tangency_iff_affineJet_zero hG a b hfb hW hU htarget w hwa hwW).mp ht)
  · have hcont := (smoothIsotopy_continuous hG).continuousAt (x := z)
    have he := hcont (hK.1.isOpen_compl.mem_nhds hKz)
    filter_upwards [he] with w hw
    exact fun ht => hw ht.1

private def IsRegularTangency {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N] [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    (K : Set M) (G : N × Time → M) (z : N × Time) : Prop :=
  (z.2 : ℝ) ∈ Ioo 0 1 ∧
    ∃ (a : SmoothChart (X := N) (E := Coordinates d))
      (b : SmoothChart (X := M) (E := AmbientCoordinates d))
      (W : Set (AmbientCoordinates d)),
      z.1 ∈ a.chart.source ∧ Flattens K b ∧ IsOpen W ∧ isotopyCoordinates a z ∈ W ∧
      timeSlab d ∩ W ⊆ a.chart.target ×ˢ Icc 0 1 ∧
      (∀ x ∈ timeSlab d ∩ W, G (a.chart.symm x.1, clampTime x.2) ∈ b.chart.source) ∧
      let U := timeSlab d ∩ W
      let f := fun x : AmbientCoordinates d => (b.chart (G (a.chart.symm x.1, clampTime x.2))).2
      (fderivWithin ℝ (affineJet f U) U (isotopyCoordinates a z)).det ≠ 0

private theorem tangencies_finite_of_regular {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [CompactSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N] [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {K : Set M} (hK : ClosedHypersurface (d := d) K)
    {G : N × Time → M} (hG : SmoothIsotopy (d := d) G)
    (hreg : ∀ z : N × Time, Tangency (d := d) K G z → IsRegularTangency (d := d) K G z) :
    {z | Tangency (d := d) K G z}.Finite := by
  let T : Set (N × Time) := {z | Tangency (d := d) K G z}
  letI : CompactSpace Time := isCompact_iff_compactSpace.mp isCompact_Icc
  apply (tangencies_isClosed hK hG).isCompact.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro z hz
  obtain ⟨ht, a, b, W, ha, hfb, hW, hzW, hU, htarget, hdet⟩ := hreg z hz
  let U := timeSlab d ∩ W
  let f := fun x : AmbientCoordinates d => (b.chart (G (a.chart.symm x.1, clampTime x.2))).2
  let e := isotopyCoordinates a
  have htime : timeSlab d ∈ nhds (e z) := by
    have ho : (univ : Set (Coordinates d)) ×ˢ Ioo (0 : ℝ) 1 ∈ nhds (e z) :=
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, ht⟩
    exact Filter.mem_of_superset ho (fun x hx => ⟨hx.1, hx.2.1.le, hx.2.2.le⟩)
  have hUnear : U ∈ nhds (e z) := inter_mem htime (hW.mem_nhds hzW)
  have hf : ContDiffOn ℝ 2 f U := contDiffOn_infty.mp (chartHeight_contDiffOn hG a b hU htarget) 2
  have hlocal := regular_affineJet_locally_injective ((uniqueDiffOn_timeSlab d).inter hW)
    hf hUnear hdet
  have hzero : affineJet f U (e z) = 0 :=
    (tangency_iff_affineJet_zero hG a b hfb hW hU htarget z ha hzW).mp hz
  have he : ContinuousAt e z := continuousAt_isotopyCoordinates a ha
  have hWev : ∀ᶠ w in nhds z, e w ∈ W := he (hW.mem_nhds hzW)
  have hJev : ∀ᶠ w in nhds z, affineJet f U (e w) = affineJet f U (e z) → e w = e z :=
    he hlocal
  have haev : ∀ᶠ w : N × Time in nhds z, w.1 ∈ a.chart.source :=
    continuous_fst.continuousAt (a.chart.open_source.mem_nhds ha)
  have hzev : ∀ᶠ w in nhds z, w ∈ T → w = z := by
    filter_upwards [hWev, hJev, haev] with w hwW hwJ hwa
    intro hw
    have hwzero : affineJet f U (e w) = 0 :=
      (tangency_iff_affineJet_zero hG a b hfb hW hU htarget w hwa hwW).mp hw
    have heq := hwJ (hwzero.trans hzero.symm)
    exact Prod.ext (a.chart.injOn hwa ha (congrArg Prod.fst heq))
      (Subtype.ext (congrArg Prod.snd heq))
  obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.mp hzev
  refine ⟨V, hVo, Subset.antisymm ?_ ?_⟩
  · rintro w ⟨hwV, hw⟩
    exact hV hwV hw
  · intro w hw
    obtain rfl : w = z := hw
    exact ⟨hzV, hz⟩


private theorem det_ne_zero_of_injective {d : ℕ} {A : AmbientCoordinates d →L[ℝ] AmbientCoordinates d}
    (hA : Function.Injective A) : A.det ≠ 0 := by
  change A.toLinearMap.det ≠ 0
  rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff]
  exact LinearMap.ker_eq_bot_of_injective hA

private theorem track_det_ne_zero {d : ℕ} (A : AmbientCoordinates d →L[ℝ] AmbientCoordinates d)
    (horiz : ∀ x : Coordinates d, (A (x, 0)).2 = 0)
    (slice : Function.Injective (fun x : Coordinates d => A (x, 0)))
    (time : (A (0, 1)).2 ≠ 0) : A.det ≠ 0 := by
  apply det_ne_zero_of_injective
  rintro ⟨x, s⟩ ⟨y, t⟩ heq
  have decomp (p : Coordinates d) (u : ℝ) :
      A (p, u) = A (p, 0) + u • A (0, 1) := by
    have h : ((p, u) : AmbientCoordinates d) = (p, 0) + u • (0, 1) := by
      ext <;> simp
    conv_lhs => rw [h]
    rw [map_add, map_smul]
  have hnormal := congrArg Prod.snd heq
  rw [decomp x s, decomp y t] at hnormal
  change (A (x, 0)).2 + s * (A (0, 1)).2 = (A (y, 0)).2 + t * (A (0, 1)).2 at hnormal
  rw [horiz, horiz, zero_add, zero_add] at hnormal
  have hst : s = t := mul_right_cancel₀ time hnormal
  subst t
  rw [decomp x s, decomp y s] at heq
  exact Prod.ext (slice (add_right_cancel heq)) rfl

private theorem height_level_coordinates {d : ℕ} {f : AmbientCoordinates d → ℝ}
    {z : AmbientCoordinates d} (hf : ContDiffAt ℝ ∞ f z)
    (h0 : f z = 0) (htime : fderiv ℝ f z (0, 1) ≠ 0) :
    ∃ e : OpenPartialHomeomorph (AmbientCoordinates d) (AmbientCoordinates d),
      z ∈ e.source ∧ (z.1, 0) ∈ e.target ∧
      (∀ u, e u = (u.1, f u)) ∧ ContDiffAt ℝ ∞ e.symm (z.1, 0) := by
  let F := fun u : AmbientCoordinates d => (u.1, f u)
  let L := fderiv ℝ f z
  let A := (ContinuousLinearMap.fst ℝ (Coordinates d) ℝ).prod L
  have hAinj : Function.Injective A := by
    rintro ⟨x, s⟩ ⟨y, t⟩ h
    have hxy : x = y := congrArg Prod.fst h
    have hst : L (x, s) = L (y, t) := congrArg Prod.snd h
    subst y
    have hvec : (s - t) • ((0, 1) : AmbientCoordinates d) = (x, s) - (x, t) := by
      ext <;> simp
    have hzL : L ((s - t) • (0, 1)) = 0 := by rw [hvec, map_sub, hst, sub_self]
    rw [map_smul, smul_eq_mul] at hzL
    have ht := sub_eq_zero.mp ((mul_eq_zero.mp hzL).resolve_right htime)
    subst t
    rfl
  have hAdet : A.det ≠ 0 := det_ne_zero_of_injective hAinj
  let l := A.toContinuousLinearEquivOfDetNeZero hAdet
  have hF : ContDiffAt ℝ ∞ F z := contDiff_fst.contDiffAt.prodMk hf
  have hD : HasFDerivAt F l.toContinuousLinearMap z := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (ContinuousLinearMap.fst ℝ (Coordinates d) ℝ).hasFDerivAt.prodMk
      (hf.differentiableAt (by simp)).hasFDerivAt
  have hDs : HasStrictFDerivAt F l.toContinuousLinearMap z := by
    rw [← hD.fderiv]
    exact hF.hasStrictFDerivAt (by simp)
  let e := hDs.toOpenPartialHomeomorph F
  have he (u : AmbientCoordinates d) : e u = F u := rfl
  have hzsrc : z ∈ e.source := hDs.mem_toOpenPartialHomeomorph_source
  have hFz : F z = (z.1, 0) := Prod.ext rfl h0
  have hzt : (z.1, 0) ∈ e.target := by
    rw [← hFz, ← he]
    exact e.map_source hzsrc
  refine ⟨e, hzsrc, hzt, he, ?_⟩
  rw [← hFz]
  exact hF.to_localInverse hD (by simp)

private theorem level_coordinates_graph {d : ℕ} {f : AmbientCoordinates d → ℝ}
    (e : OpenPartialHomeomorph (AmbientCoordinates d) (AmbientCoordinates d))
    (he : ∀ u, e u = (u.1, f u)) {u : AmbientCoordinates d}
    (hu : u ∈ e.source) (ht : (u.1, 0) ∈ e.target) :
    f u = 0 ↔ u.2 = (e.symm (u.1, 0)).2 := by
  constructor
  · intro h
    have heq : e u = (u.1, 0) := by rw [he, h]
    exact congrArg Prod.snd ((congrArg e.symm heq).symm.trans (e.left_inv hu)).symm
  · intro h
    have hr := e.right_inv ht
    rw [he] at hr
    have hu' : u = e.symm (u.1, 0) := Prod.ext (congrArg Prod.fst hr).symm h
    exact (congrArg f hu').trans (congrArg Prod.snd hr)

private theorem regular_affineJet_level_coordinates {d : ℕ} {f : AmbientCoordinates d → ℝ}
    {U : Set (AmbientCoordinates d)} {z : AmbientCoordinates d}
    (hU : UniqueDiffOn ℝ U) (hz : U ∈ nhds z) (hf : ContDiffOn ℝ ∞ f U)
    (hzero : affineJet f U z = 0) (hdet : (fderivWithin ℝ (affineJet f U) U z).det ≠ 0) :
    Function.Injective (fun x : Coordinates d => fderivWithin ℝ (spatialGradient f U) U z (x, 0)) ∧
    ∃ e : OpenPartialHomeomorph (AmbientCoordinates d) (AmbientCoordinates d),
      z ∈ e.source ∧ (z.1, 0) ∈ e.target ∧
      (∀ u, e u = (u.1, f u)) ∧ ContDiffAt ℝ ∞ e.symm (z.1, 0) := by
  have hzU : z ∈ U := mem_of_mem_nhds hz
  have hf2 := contDiffOn_infty.mp hf 2
  have hgrad := (spatialGradient_contDiffOn hU hf2).differentiableOn (by simp) z hzU
  have hgzero : spatialGradient f U z = 0 := congrArg Prod.fst hzero
  have h0 : f z = 0 := by
    simpa [affineJet, hgzero, spatialPairing] using congrArg Prod.snd hzero
  obtain ⟨ht, hess⟩ :=
    regular_height_derivatives (hf2.differentiableOn (by simp) z hzU) hgrad (hU z hzU) hgzero hdet
  rw [fderivWithin_of_mem_nhds hz] at ht
  exact ⟨hess, height_level_coordinates (hf.contDiffAt hz) h0 ht⟩

private theorem level_graph_critical {d : ℕ} {f : AmbientCoordinates d → ℝ}
    {z : AmbientCoordinates d} (hf : ContDiffAt ℝ ∞ f z)
    (hhoriz : ∀ x : Coordinates d, fderiv ℝ f z (x, 0) = 0)
    (htime : fderiv ℝ f z (0, 1) ≠ 0) (h0 : f z = 0)
    (e : OpenPartialHomeomorph (AmbientCoordinates d) (AmbientCoordinates d))
    (hz : z ∈ e.source) (he : ∀ u, e u = (u.1, f u))
    (hsmooth : ContDiffAt ℝ ∞ e.symm (z.1, 0)) :
    let τ := fun x : Coordinates d => (e.symm (x, 0)).2
    ContDiffAt ℝ ∞ τ z.1 ∧ τ z.1 = z.2 ∧ fderiv ℝ τ z.1 = 0 := by
  let τ := fun x : Coordinates d => (e.symm (x, 0)).2
  have hez : e z = (z.1, 0) := by rw [he, h0]
  have hzt : (z.1, 0) ∈ e.target := hez ▸ e.map_source hz
  have hinv : e.symm (z.1, 0) = z := hez ▸ e.left_inv hz
  have hτz : τ z.1 = z.2 := congrArg Prod.snd hinv
  have hτ : ContDiffAt ℝ ∞ τ z.1 :=
    (hsmooth.comp z.1 (contDiff_id.contDiffAt.prodMk contDiffAt_const)).snd
  let g := fun p : Coordinates d => (p, τ p)
  have hgraph : (fun p => f (g p)) =ᶠ[nhds z.1] (fun _ => 0) := by
    have hc : Continuous (fun p : Coordinates d => (p, (0 : ℝ))) :=
      continuous_id.prodMk continuous_const
    filter_upwards [hc.continuousAt (e.open_target.mem_nhds hzt)] with p hp
    have hr := e.right_inv hp
    rw [he] at hr
    have hpr : g p = e.symm (p, 0) := Prod.ext (congrArg Prod.fst hr).symm rfl
    exact (congrArg f hpr).trans (congrArg Prod.snd hr)
  have hg_z : g z.1 = z := Prod.ext rfl hτz
  let L := fderiv ℝ f z
  let D := fderiv ℝ τ z.1
  have hLf : HasFDerivAt f L (g z.1) := by
    rw [hg_z]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have hDg : HasFDerivAt g ((ContinuousLinearMap.id ℝ (Coordinates d)).prod D) z.1 :=
    (hasFDerivAt_id _).prodMk ((hτ.differentiableAt (by simp)).hasFDerivAt)
  have hc := hLf.comp z.1 hDg
  have hc0 : L.comp ((ContinuousLinearMap.id ℝ (Coordinates d)).prod D) = 0 :=
    hc.fderiv.symm.trans (hgraph.fderiv_eq.trans (fderiv_const_apply (0 : ℝ)))
  refine ⟨hτ, hτz, ?_⟩
  ext x
  have hm := congrArg (fun A : Coordinates d →L[ℝ] ℝ => A x) hc0
  change L (x, D x) = 0 at hm
  have hv : ((x, D x) : AmbientCoordinates d) = (x, 0) + (D x) • (0, 1) := by
    ext <;> simp
  rw [hv, map_add, map_smul, hhoriz, zero_add, smul_eq_mul] at hm
  exact (mul_eq_zero.mp hm).resolve_right htime


private noncomputable def chartExtension {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (b : SmoothChart (X := M) (E := E)) (F : E → E) (q : M) : M := by
  classical
  exact if q ∈ b.chart.source then b.chart.symm (F (b.chart q)) else q

private theorem chartExtension_apply_outside {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    (b : SmoothChart (X := M) (E := E)) {F : E → E} {C : Set E}
    (hF : ∀ x ∉ C, F x = x) {q : M} (hq : q ∉ b.chart.symm '' C) :
    chartExtension b F q = q := by
  classical
  by_cases hs : q ∈ b.chart.source
  · have hC : b.chart q ∉ C := fun h => hq ⟨b.chart q, h, b.chart.left_inv hs⟩
    simp [chartExtension, hs, hF _ hC, b.chart.left_inv hs]
  · simp [chartExtension, hs]

private theorem chartExtension_smoothFamily {A E M : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    (b : SmoothChart (X := M) (E := E)) {C : Set E}
    (hC : IsCompact C) (hCb : C ⊆ b.chart.target)
    {V : Set A} (hV : IsOpen V) {F : A → E → E}
    (hF : ContDiffOn ℝ ∞ (fun w : A × E => F w.1 w.2) (V ×ˢ univ))
    (hFt : ∀ a ∈ V, MapsTo (F a) b.chart.target b.chart.target)
    (hFix : ∀ a ∈ V, ∀ x ∉ C, F a x = x) :
    ContMDiffOn ((𝓘(ℝ, A)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E)) ∞
      (fun w : A × M => chartExtension b (F w.1) w.2) (V ×ˢ univ) := by
  let S := b.chart.symm '' C
  have hS : IsClosed S :=
    (hC.image_of_continuousOn (b.chart.symm.continuousOn.mono hCb)).isClosed
  intro w hw
  have hVn : V ∈ nhds w.1 := hV.mem_nhds hw.1
  have hVev : ∀ᶠ p : A × M in nhds w, p.1 ∈ V := continuous_fst.continuousAt hVn
  apply ContMDiffAt.contMDiffWithinAt
  by_cases hq : w.2 ∈ b.chart.source
  · let u : A × M → A × E := fun p => (p.1, b.chart p.2)
    have hb := b.smoothToFun.contMDiffAt (b.chart.open_source.mem_nhds hq)
    have hu : ContMDiffAt ((𝓘(ℝ, A)).prod (𝓘(ℝ, E))) (𝓘(ℝ, A × E)) ∞ u w := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact contMDiffAt_fst.prodMk (hb.comp w contMDiffAt_snd)
    have hf : ContMDiffAt (𝓘(ℝ, A × E)) (𝓘(ℝ, E)) ∞
        (fun p : A × E => F p.1 p.2) (u w) :=
      (hF.contDiffAt ((hV.prod isOpen_univ).mem_nhds ⟨hw.1, mem_univ _⟩)).contMDiffAt
    have ht : F w.1 (b.chart w.2) ∈ b.chart.target :=
      hFt w.1 hw.1 (b.chart.map_source hq)
    have hinv := b.smoothInvFun.contMDiffAt (b.chart.open_target.mem_nhds ht)
    refine (hinv.comp w (hf.comp w hu)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt (x := w) (b.chart.open_source.mem_nhds hq)] with p hp
    change chartExtension b (F p.1) p.2 = b.chart.symm (F p.1 (b.chart p.2))
    exact if_pos (show p.2 ∈ b.chart.source from hp)
  · have hqS : w.2 ∉ S := by
      rintro ⟨x, hx, heq⟩
      exact hq (heq ▸ b.chart.map_target (hCb hx))
    have hSev : ∀ᶠ p : A × M in nhds w, p.2 ∉ S :=
      continuous_snd.continuousAt (hS.isOpen_compl.mem_nhds hqS)
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [hVev, hSev] with p hp hpS
    exact chartExtension_apply_outside b (hFix p.1 hp) hpS

private theorem chartExtension_contMDiff {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    (b : SmoothChart (X := M) (E := E)) {C : Set E}
    (hC : IsCompact C) (hCb : C ⊆ b.chart.target) {F : E → E}
    (hF : ContDiff ℝ ∞ F) (hFt : MapsTo F b.chart.target b.chart.target)
    (hFix : ∀ x ∉ C, F x = x) :
    ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (chartExtension b F) := by
  have hF' : ContDiffOn ℝ ∞ (fun w : ℝ × E => F w.2) (univ ×ˢ univ) :=
    (hF.comp contDiff_snd).contDiffOn
  have h := chartExtension_smoothFamily b hC hCb isOpen_univ hF'
    (fun _ _ => hFt) (fun _ _ => hFix)
  have hi : ContMDiff (𝓘(ℝ, E)) ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E))) ∞ (fun q : M => ((0 : ℝ), q)) :=
    contMDiff_const.prodMk contMDiff_id
  have h' := h.comp (hi.contMDiffOn (s := univ))
    (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
  exact contMDiffOn_univ.mp h'

private theorem chartExtension_diffeomorph {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    (b : SmoothChart (X := M) (E := E)) {C : Set E}
    (hC : IsCompact C) (hCb : C ⊆ b.chart.target)
    (e : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (hFix : ∀ x ∉ C, e x = x) :
    ∃ g : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, ∀ q, g q = chartExtension b e q := by
  classical
  have hFix' : ∀ x ∉ C, e.symm x = x := by
    intro x hx
    apply e.injective
    change e (e.symm x) = e x
    rw [e.apply_symm_apply, hFix x hx]
  have hm {F : E → E} (hFi : Function.Injective F) (hF : ∀ x ∉ C, F x = x) :
      MapsTo F b.chart.target b.chart.target := by
    intro x hx
    by_contra hy
    have hFx : F (F x) = F x := hF _ (fun h => hy (hCb h))
    exact hy ((hFi hFx).symm ▸ hx)
  have hm₁ : MapsTo e b.chart.target b.chart.target := hm e.injective hFix
  have hm₂ : MapsTo e.symm b.chart.target b.chart.target := hm e.symm.injective hFix'
  have hc₁ : ContDiff ℝ ∞ e := e.contMDiff_toFun.contDiff
  have hc₂ : ContDiff ℝ ∞ e.symm := e.contMDiff_invFun.contDiff
  have hleft : Function.LeftInverse (chartExtension b e.symm) (chartExtension b e) := by
    intro q
    by_cases hq : q ∈ b.chart.source
    · have ht := hm₁ (b.chart.map_source hq)
      have hqs := b.chart.map_target ht
      change chartExtension b (⇑e.symm) (chartExtension b (⇑e) q) = q
      simp only [chartExtension, if_pos hq, if_pos hqs, b.chart.right_inv ht,
        e.symm_apply_apply, b.chart.left_inv hq]
    · simp [chartExtension, hq]
  have hright : Function.RightInverse (chartExtension b e.symm) (chartExtension b e) := by
    intro q
    by_cases hq : q ∈ b.chart.source
    · have ht := hm₂ (b.chart.map_source hq)
      have hqs := b.chart.map_target ht
      change chartExtension b (⇑e) (chartExtension b (⇑e.symm) q) = q
      simp only [chartExtension, if_pos hq, if_pos hqs, b.chart.right_inv ht,
        e.apply_symm_apply, b.chart.left_inv hq]
    · simp [chartExtension, hq]
  let g : M ≃ M := ⟨chartExtension b e, chartExtension b e.symm, hleft, hright⟩
  exact ⟨⟨g, chartExtension_contMDiff b hC hCb hc₁ hm₁ hFix,
    chartExtension_contMDiff b hC hCb hc₂ hm₂ hFix'⟩, fun _ => rfl⟩

private theorem smoothEmbedding_postcompDiffeomorph {D E N M : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace N] [ChartedSpace D N] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M]
    {f : N → M} (hf : IsSmoothEmbedding (𝓘(ℝ, D)) (𝓘(ℝ, E)) ∞ f)
    (e : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :
    IsSmoothEmbedding (𝓘(ℝ, D)) (𝓘(ℝ, E)) ∞ (e ∘ f) := by
  refine ⟨?_, e.toHomeomorph.isEmbedding.comp hf.isEmbedding⟩
  let h := hf.isImmersion
  letI := (inferInstance : NormedAddCommGroup h.complement)
  letI := (inferInstance : NormedSpace ℝ h.complement)
  refine ⟨h.complement, inferInstance, inferInstance, fun x => ?_⟩
  let hx := h.isImmersionOfComplement_complement x
  let c := e.symm.toHomeomorph.toOpenPartialHomeomorph.trans hx.codChart
  have hcs : c.source = e.symm ⁻¹' hx.codChart.source := by
    simp [c, OpenPartialHomeomorph.trans_source]
  have hct : c.target = hx.codChart.target := by
    simp [c, OpenPartialHomeomorph.trans_target]
  have hce (q : M) : c q = hx.codChart (e.symm q) := rfl
  have hci (y : E) : c.symm y = e (hx.codChart.symm y) := rfl
  have hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M := by
    apply c.mem_maximalAtlas_of_contMDiffOn
    · rw [hcs]
      exact ((contMDiffOn_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas).comp
        e.contMDiff_invFun.contMDiffOn (mapsTo_preimage _ _)).congr (fun q _ => hce q)
    · rw [hct]
      exact (e.contMDiff_toFun.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas)).congr (fun y _ => hci y)
  have hcs_f (p : N) (hp : p ∈ hx.domChart.source) : (e ∘ f) p ∈ c.source := by
    rw [hcs]
    change e.symm (e (f p)) ∈ hx.codChart.source
    rw [e.symm_apply_apply]
    exact hx.mapsto_domChart_source_codChart_source hp
  refine IsImmersionAtOfComplement.mk_of_charts hx.equiv hx.domChart c
    hx.mem_domChart_source (hcs_f x hx.mem_domChart_source)
    hx.domChart_mem_maximalAtlas hc (fun p hp => hcs_f p hp) ?_
  intro u hu
  have heq : (c.extend (𝓘(ℝ, E))) ∘ (e ∘ f) =
      (hx.codChart.extend (𝓘(ℝ, E))) ∘ f := by
    funext p
    change c (e (f p)) = hx.codChart (f p)
    rw [hce, e.symm_apply_apply]
  rw [← Function.comp_assoc, heq, Function.comp_assoc]
  exact hx.writtenInCharts hu

private theorem diffeomorphOfSmallLipschitz {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {R : E → E} (hR : ContDiff ℝ ∞ R) {K : ℝ≥0} (hL : LipschitzWith K R)
    (hsmall : K < 1) :
    ∃ e : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ∀ x, e x = x + R x := by
  let F : E → E := fun x => x + R x
  have hF : ContDiff ℝ ∞ F := contDiff_id.add hR
  have hlt : (K : ℝ) < 1 := hsmall
  have hn (x : E) : ‖fderiv ℝ R x‖ ≤ (K : ℝ) := norm_fderiv_le_of_lipschitz ℝ hL
  have hinj : Function.Injective F := by
    intro x y hxy
    have hsub : x - y = R y - R x := by
      change x + R x = y + R y at hxy
      exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm y] using hxy)
    have hle := (lipschitzWith_iff_norm_sub_le.mp hL) y x
    rw [← hsub, norm_sub_rev y x] at hle
    by_contra hne
    exact (not_le_of_gt (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hlt)) hle
  have hsurj : Function.Surjective F := by
    intro y
    have hLip : LipschitzWith (K) (fun x => y - R x) := by
      simpa using (LipschitzWith.const y : LipschitzWith 0 (fun _ : E => y)).sub hL
    let hCont : ContractingWith (K) (fun x => y - R x) := ⟨hsmall, hLip⟩
    let x := ContractingWith.fixedPoint _ hCont
    have hx : y - R x = x := hCont.fixedPoint_isFixedPt
    exact ⟨x, eq_comm.mp (sub_eq_iff_eq_add.mp hx)⟩
  let e := Equiv.ofBijective F ⟨hinj, hsurj⟩
  refine ⟨⟨e, hF.contMDiff, contMDiff_iff_contDiff.mpr ?_⟩, fun _ => rfl⟩
  apply contDiff_iff_contDiffAt.mpr
  intro y
  let x := e.symm y
  have hy : F x = y := e.apply_symm_apply y
  let L := fderiv ℝ R x
  let D := ContinuousLinearMap.id ℝ E + L
  have hD : HasFDerivAt F D x :=
    (hasFDerivAt_id x).add ((hR.differentiable (by simp)) x).hasFDerivAt
  have hDin : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro v hv
    change v + L v = 0 at hv
    have heq : v = -(L v) := eq_neg_of_add_eq_zero_left hv
    have hle := L.le_opNorm v
    have hvle : ‖v‖ ≤ (K : ℝ) * ‖v‖ := by
      calc
        ‖v‖ = ‖L v‖ := by simpa only [norm_neg] using congrArg norm heq
        _ ≤ ‖L‖ * ‖v‖ := hle
        _ ≤ _ := mul_le_mul_of_nonneg_right (hn x) (norm_nonneg _)
    by_contra hv0
    exact (not_le_of_gt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hv0) hlt)) hvle
  have hdet : D.det ≠ 0 := by
    change D.toLinearMap.det ≠ 0
    exact fun hd => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hd)
      (LinearMap.ker_eq_bot.mpr hDin)
  let D' := D.toContinuousLinearEquivOfDetNeZero hdet
  have hD' : HasFDerivAt F D'.toContinuousLinearMap x := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hD
  have hFc := hF.contDiffAt (x := x)
  have hInv := hFc.to_localInverse hD' (by simp)
  have hRight : ∀ᶠ u in nhds (F x), F (hFc.localInverse hD' (by simp) u) = u :=
    (hFc.hasStrictFDerivAt' hD' (by simp)).eventually_right_inverse
  rw [← hy]
  refine hInv.congr_of_eventuallyEq ?_
  filter_upwards [hRight] with u hu
  exact hinj ((e.apply_symm_apply u).trans hu.symm)

private theorem compact_parameter_eventually {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X]
    {K S : Set X} (hK : IsCompact K) (hKS : K ⊆ S)
    {V : Set A} {a : A} (hV : V ∈ nhds a) {P : A × X → Prop}
    (h : ∀ x ∈ K, ∀ᶠ p in nhdsWithin (a, x) (V ×ˢ S), P p) :
    ∀ᶠ b in nhds a, ∀ x ∈ K, P (b, x) := by
  let U := interior ({p | P p} ∪ (V ×ˢ S)ᶜ)
  have hU : ({a} : Set A) ×ˢ K ⊆ U := by
    rintro ⟨b, x⟩ ⟨hb, hx⟩
    have hba : b = a := hb
    subst b
    obtain ⟨W, hW, hWP⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (h x hx)
    apply mem_interior_iff_mem_nhds.mpr
    refine Filter.mem_of_superset hW ?_
    intro p hp
    by_cases hps : p ∈ V ×ˢ S
    · exact Or.inl (hWP ⟨hp, hps⟩)
    · exact Or.inr hps
  obtain ⟨Ua, Ux, hUa, _, haUa, hKUx, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior hU
  filter_upwards [hUa.mem_nhds (haUa (mem_singleton a)), hV] with b hb hbV
  intro x hx
  have hbx : (b, x) ∈ Ua ×ˢ Ux := ⟨hb, hKUx hx⟩
  rcases interior_subset (hprod hbx) with hp | hp
  · exact hp
  · exact False.elim (hp ⟨hbV, hKS hx⟩)

private theorem iteratedFDerivWithin_family {A E F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Set A} (hV : IsOpen V) {S : Set E} (hS : UniqueDiffOn ℝ S)
    {G : A × E → F} (hG : ContDiffOn ℝ ∞ G (V ×ˢ S)) (j : ℕ)
    {a : A} (ha : a ∈ V) {x : E} (hx : x ∈ S) :
    iteratedFDerivWithin ℝ j (fun y => G (a, y)) S x =
      (iteratedFDerivWithin ℝ j G (V ×ˢ S) (a, x)).compContinuousLinearMap
        (fun _ => (0 : E →L[ℝ] A).prod (ContinuousLinearMap.id ℝ E)) := by
  let i : E →L[ℝ] A × E := (0 : E →L[ℝ] A).prod (ContinuousLinearMap.id ℝ E)
  let c : A × E := (a, 0)
  let T : A × E → A × E := fun w => w + c
  let V' : Set A := (fun b : A => b + a) ⁻¹' V
  have hV' : IsOpen V' := hV.preimage (continuous_id.add continuous_const)
  have hT : T ⁻¹' (V ×ˢ S) = V' ×ˢ S := by
    ext p
    simp [T, c, V']
  have hG' : ContDiffOn ℝ ∞ (G ∘ T) (V' ×ˢ S) := by
    rw [← hT]
    exact hG.comp (contDiff_id.add contDiff_const).contDiffOn (mapsTo_preimage _ _)
  have hI : i ⁻¹' (V' ×ˢ S) = S := by
    ext y
    simp [i, V', ha]
  have hdI : UniqueDiffOn ℝ (i ⁻¹' (V' ×ˢ S)) := by rw [hI]; exact hS
  have hix : i x ∈ V' ×ˢ S := by simp [i, V', ha, hx]
  have hG'j := contDiffOn_infty.mp hG' j
  have hj := i.iteratedFDerivWithin_comp_right hG'j (hV'.uniqueDiffOn.prod hS)
    hdI hix (le_refl (j : ℕ∞ω))
  rw [hI] at hj
  have hShift : c +ᵥ (V' ×ˢ S) = V ×ˢ S := by
    rw [← hT]
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      simpa [T, vadd_eq_add, add_comm] using hq
    · intro hp
      refine ⟨p - c, ?_, ?_⟩
      · simpa [T] using hp
      · simp [vadd_eq_add, add_comm]
  have hGcomp : (G ∘ T) ∘ i = fun y => G (a, y) := by
    funext y
    simp [T, c, i, Function.comp_def]
  rw [hGcomp] at hj
  change _ = (iteratedFDerivWithin ℝ j (fun z => G (z + c)) (V' ×ˢ S) (i x)).compContinuousLinearMap
    (fun _ => i) at hj
  rw [iteratedFDerivWithin_comp_add_right, hShift] at hj
  simpa [i, c] using hj

private theorem continuousOn_iteratedFDerivWithin_family {A E F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Set A} (hV : IsOpen V) {S : Set E} (hS : UniqueDiffOn ℝ S)
    {G : A × E → F} (hG : ContDiffOn ℝ ∞ G (V ×ˢ S)) (j : ℕ) :
    ContinuousOn (fun p : A × E => iteratedFDerivWithin ℝ j (fun y => G (p.1, y)) S p.2)
      (V ×ˢ S) := by
  let i : E →L[ℝ] A × E := (0 : E →L[ℝ] A).prod (ContinuousLinearMap.id ℝ E)
  let L := ContinuousMultilinearMap.compContinuousLinearMapL (F := F) (fun _ : Fin j => i)
  have h := (contDiffOn_infty.mp hG j).continuousOn_iteratedFDerivWithin
    (m := j) le_rfl (hV.uniqueDiffOn.prod hS)
  exact (L.continuous.comp_continuousOn h).congr fun p hp =>
    iteratedFDerivWithin_family hV hS hG j hp.1 hp.2

private theorem iteratedFDerivWithin_family_close {A E F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Set A} (hV : IsOpen V) {a : A} (ha : a ∈ V) {S K : Set E}
    (hS : UniqueDiffOn ℝ S) (hK : IsCompact K) (hKS : K ⊆ S)
    {G : A × E → F} (hG : ContDiffOn ℝ ∞ G (V ×ˢ S)) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in nhds a, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ j (fun y => G (b, y)) S x -
        iteratedFDerivWithin ℝ j (fun y => G (a, y)) S x‖ < ε := by
  let J := fun p : A × E => iteratedFDerivWithin ℝ j (fun y => G (p.1, y)) S p.2
  have hJ : ContinuousOn J (V ×ˢ S) := continuousOn_iteratedFDerivWithin_family hV hS hG j
  let f : A × E → A × E := fun p => (a, p.2)
  have hf : Continuous f := continuous_const.prodMk continuous_snd
  have hmap : MapsTo f (V ×ˢ S) (V ×ˢ S) := fun p hp => ⟨ha, hp.2⟩
  have hdiff : ContinuousOn (fun p => ‖J p - J (f p)‖) (V ×ˢ S) :=
    (hJ.sub (hJ.comp hf.continuousOn hmap)).norm
  apply compact_parameter_eventually hK hKS (hV.mem_nhds ha) (P := fun p => ‖J p - J (f p)‖ < ε)
  intro x hx
  exact hdiff (a, x) ⟨ha, hKS hx⟩ (isOpen_Iio.mem_nhds (by simpa [f] using hε))


private theorem whitneyTest_eventually_close {d : ℕ} {A N M : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    {G : A → N × Time → M} {V : Set A} (hV : IsOpen V) {a₀ : A} (ha₀ : a₀ ∈ V)
    (hG : ContMDiffOn
      ((𝓘(ℝ, A)).prod ((𝓘(ℝ, Coordinates d)).prod (𝓘(ℝ, ℝ))))
      (𝓘(ℝ, AmbientCoordinates d)) ∞
      (fun w : A × (N × ℝ) => G w.1 (w.2.1, clampTime w.2.2))
      (V ×ˢ {z | z.2 ∈ Icc (0 : ℝ) 1}))
    (test : WhitneyTest (d := d) (G a₀)) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in nhds a₀, test.close (G a) r ε := by
  let X := AmbientCoordinates d
  let S : Set X := univ ×ˢ Icc (0 : ℝ) 1
  let W₀ : Set X := test.sourceChart.chart.target ×ˢ univ
  have hW₀ : IsOpen W₀ := test.sourceChart.chart.open_target.prod isOpen_univ
  let F : A × X → M := fun z => G z.1 (test.sourceChart.chart.symm z.2.1, clampTime z.2.2)
  have hF : ContMDiffOn (𝓘(ℝ, A × X)) (𝓘(ℝ, X)) ∞ F (V ×ˢ (S ∩ W₀)) := by
    let e : A × X → A × (N × ℝ) := fun z =>
      (z.1, (test.sourceChart.chart.symm z.2.1, z.2.2))
    have hsnd : ContMDiff (𝓘(ℝ, A × X)) (𝓘(ℝ, X)) ∞ (Prod.snd : A × X → X) :=
      (ContinuousLinearMap.snd ℝ A X).contDiff.contMDiff
    have hfst : ContMDiff (𝓘(ℝ, A × X)) (𝓘(ℝ, A)) ∞ (Prod.fst : A × X → A) :=
      (ContinuousLinearMap.fst ℝ A X).contDiff.contMDiff
    have hp : ContMDiff (𝓘(ℝ, A × X)) (𝓘(ℝ, Coordinates d)) ∞
        (fun z : A × X => z.2.1) :=
      (ContinuousLinearMap.fst ℝ (Coordinates d) ℝ).contDiff.contMDiff.comp hsnd
    have ht : ContMDiff (𝓘(ℝ, A × X)) (𝓘(ℝ, ℝ)) ∞ (fun z : A × X => z.2.2) :=
      (ContinuousLinearMap.snd ℝ (Coordinates d) ℝ).contDiff.contMDiff.comp hsnd
    have hxe := test.sourceChart.smoothInvFun.comp (hp.contMDiffOn (s := V ×ˢ (S ∩ W₀)))
      (fun z hz => hz.2.2.1)
    exact hG.comp (hfst.contMDiffOn.prodMk (hxe.prodMk ht.contMDiffOn))
      (fun z hz => (show e z ∈ V ×ˢ {z | z.2 ∈ Icc (0 : ℝ) 1} from ⟨hz.1, hz.2.1.2⟩))
  let D : Set (A × X) := V ×ˢ (S ∩ W₀)
  let Q : Set (A × X) := F ⁻¹' test.targetChart.chart.source
  let O := interior (Q ∪ Dᶜ)
  have hsub : ({a₀} : Set A) ×ˢ test.points ⊆ O := by
    rintro ⟨a, z⟩ ⟨ha, hz⟩
    have ha' : a = a₀ := ha
    subst a
    have hzD : (a₀, z) ∈ D :=
      ⟨ha₀, ⟨mem_univ _, (test.within_source hz).2⟩, ⟨(test.within_source hz).1, mem_univ _⟩⟩
    have hq : Q ∈ nhdsWithin (a₀, z) D :=
      hF.continuousOn (a₀, z) hzD
        (test.targetChart.chart.open_source.mem_nhds (test.within_target z hz))
    obtain ⟨U, hU, hUQ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hq
    apply mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hU ?_)
    intro p hp
    by_cases hpD : p ∈ D
    · exact Or.inl (hUQ ⟨hp, hpD⟩)
    · exact Or.inr hpD
  obtain ⟨V₁, W₁, hV₁, hW₁, haV₁, hKW₁, hbox⟩ :=
    generalized_tube_lemma isCompact_singleton test.compact isOpen_interior hsub
  let V' := V ∩ V₁
  let W := W₀ ∩ W₁
  let S' := S ∩ W
  have hV' : IsOpen V' := hV.inter hV₁
  have ha' : a₀ ∈ V' := ⟨ha₀, haV₁ (mem_singleton _)⟩
  have hW : IsOpen W := hW₀.inter hW₁
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have hS' : UniqueDiffOn ℝ S' := hS.inter hW
  have hKS' : test.points ⊆ S' := fun z hz =>
    ⟨⟨mem_univ _, (test.within_source hz).2⟩,
      ⟨(test.within_source hz).1, mem_univ _⟩, hKW₁ hz⟩
  have hboxD : V' ×ˢ S' ⊆ D := fun p hp => ⟨hp.1.1, hp.2.1, hp.2.2.1⟩
  have hboxQ : V' ×ˢ S' ⊆ Q := by
    intro p hp
    have hO : p ∈ O := hbox ⟨hp.1.2, hp.2.2.2⟩
    exact (interior_subset hO).resolve_right (fun hn => hn (hboxD hp))
  let P : A × X → X := fun p => test.targetChart.chart (F p)
  have hP : ContDiffOn ℝ ∞ P (V' ×ˢ S') :=
    (test.targetChart.smoothToFun.comp (hF.mono hboxD) hboxQ).contDiffOn
  have hest (j : ℕ) : ∀ᶠ a in nhds a₀, ∀ z ∈ test.points,
      ‖iteratedFDerivWithin ℝ j (test.inCoordinates (G a)) S' z -
        iteratedFDerivWithin ℝ j (test.inCoordinates (G a₀)) S' z‖ < ε :=
    iteratedFDerivWithin_family_close hV' ha' hS' test.compact hKS' hP j hε
  have hj : ∀ᶠ a in nhds a₀, ∀ j ≤ r, ∀ z ∈ test.points,
      ‖iteratedFDerivWithin ℝ j (test.inCoordinates (G a)) S' z -
        iteratedFDerivWithin ℝ j (test.inCoordinates (G a₀)) S' z‖ < ε := by
    induction r with
    | zero => simpa using hest 0
    | succ r ih =>
      filter_upwards [ih, hest (r + 1)] with a ha₁ ha₂ j hj
      rcases Nat.eq_or_lt_of_le hj with heq | hlt
      · exact heq ▸ ha₂
      · exact ha₁ j (Nat.le_of_lt_succ hlt)
  filter_upwards [hV'.mem_nhds ha', hj] with a ha happ
  intro z hz
  refine ⟨hboxQ (show (a, z) ∈ V' ×ˢ S' from ⟨ha, hKS' hz⟩), ?_⟩
  intro j hj
  have hnear : W ∈ nhds z := hW.mem_nhds (hKS' hz).2
  have heq (g : X → X) :
      iteratedFDerivWithin ℝ j g S' z = iteratedFDerivWithin ℝ j g S z :=
    iteratedFDerivWithin_congr_set (by
      filter_upwards [hnear] with w hw
      exact propext (and_iff_left hw)) _
  simpa only [heq] using happ j hj z hz

private noncomputable def affineCoefficient {d : ℕ} :
    Coordinates d →L[ℝ] (AmbientCoordinates d →L[ℝ] ℝ) :=
  ∑ i : Fin d, (ContinuousLinearMap.proj i).smulRight
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Coordinates d) ℝ))

private noncomputable def affineEvaluation {d : ℕ} (x : Coordinates d) : AmbientCoordinates d →L[ℝ] ℝ :=
  affineCoefficient x + ContinuousLinearMap.snd ℝ (Coordinates d) ℝ

private theorem affineEvaluation_apply {d : ℕ} (x : Coordinates d) (a : AmbientCoordinates d) :
    affineEvaluation x a = spatialCovector a.1 (x, 0) + a.2 := by
  simp [affineEvaluation, affineCoefficient, spatialCovector_apply, spatialPairing, mul_comm]

private noncomputable def coefficientGradient {d : ℕ}
    (B : AmbientCoordinates d → AmbientCoordinates d →L[ℝ] ℝ)
    (U : Set (AmbientCoordinates d)) (z : AmbientCoordinates d) :
    AmbientCoordinates d →L[ℝ] Coordinates d :=
  ContinuousLinearMap.pi fun i => fderivWithin ℝ B U z (Pi.single i 1, 0)

private noncomputable def coefficientJet {d : ℕ}
    (B : AmbientCoordinates d → AmbientCoordinates d →L[ℝ] ℝ)
    (U : Set (AmbientCoordinates d)) (z : AmbientCoordinates d) :
    AmbientCoordinates d →L[ℝ] AmbientCoordinates d :=
  (coefficientGradient B U z).prod
    (B z - (affineCoefficient z.1).comp
      ((coefficientGradient B U z).prod (0 : AmbientCoordinates d →L[ℝ] ℝ)))

private theorem coefficientJet_apply {d : ℕ}
    {B : AmbientCoordinates d → AmbientCoordinates d →L[ℝ] ℝ}
    {U : Set (AmbientCoordinates d)} {z : AmbientCoordinates d}
    (hB : DifferentiableWithinAt ℝ B U z) (hU : UniqueDiffWithinAt ℝ U z)
    (a : AmbientCoordinates d) :
    coefficientJet B U z a = affineJet (fun x => B x a) U z := by
  have hD := (hB.hasFDerivWithinAt.clm_apply
    (hasFDerivWithinAt_const a z U)).fderivWithin hU
  have hg : (coefficientGradient B U z) a = spatialGradient (fun x => B x a) U z := by
    funext i
    simp [spatialGradient, hD, coefficientGradient]
  apply Prod.ext
  · exact hg
  · change B z a - affineCoefficient z.1 ((coefficientGradient B U z) a, 0) =
      B z a - spatialPairing (spatialGradient (fun x => B x a) U z) z.1
    rw [hg]
    simp [affineCoefficient, spatialPairing, mul_comm]

private theorem coefficientJet_contDiffOn {d : ℕ}
    {B : AmbientCoordinates d → AmbientCoordinates d →L[ℝ] ℝ}
    {U : Set (AmbientCoordinates d)} (hU : UniqueDiffOn ℝ U)
    (hB : ContDiffOn ℝ 2 B U) :
    ContDiffOn ℝ 1 (coefficientJet B U) U := by
  apply contDiffOn_clm_apply.mpr
  intro a
  have haB : ContDiffOn ℝ 2 (fun x => B x a) U := hB.clm_apply contDiffOn_const
  refine (affineJet_contDiffOn hU haB).congr ?_
  intro z hz
  exact coefficientJet_apply ((hB z hz).differentiableWithinAt (by norm_num)) (hU z hz) a

private theorem affineJet_sub {d : ℕ} {f g : AmbientCoordinates d → ℝ}
    {U : Set (AmbientCoordinates d)} {z : AmbientCoordinates d}
    (hf : DifferentiableWithinAt ℝ f U z) (hg : DifferentiableWithinAt ℝ g U z)
    (hU : UniqueDiffWithinAt ℝ U z) :
    affineJet (fun w => f w - g w) U z = affineJet f U z - affineJet g U z := by
  have hd := (hf.hasFDerivWithinAt.sub hg.hasFDerivWithinAt).fderivWithin hU
  have hgrad : spatialGradient (fun w => f w - g w) U z =
      spatialGradient f U z - spatialGradient g U z := by
    funext i
    change fderivWithin ℝ (f - g) U z (Pi.single i 1, 0) = _
    simp [hd, spatialGradient]
  rw [affineJet, affineJet, affineJet, hgrad]
  apply Prod.ext
  · rfl
  simp only [Prod.snd_sub, spatialPairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring
private theorem coefficientJet_affine_invertible {d : ℕ} {F : AmbientCoordinates d → Coordinates d}
    {U : Set (AmbientCoordinates d)} {z : AmbientCoordinates d}
    (hF : DifferentiableWithinAt ℝ F U z) (hU : UniqueDiffWithinAt ℝ U z)
    (hSurj : Function.Surjective (fun v : Coordinates d => fderivWithin ℝ F U z (v, 0))) :
    (coefficientJet (fun w => affineEvaluation (F w)) U z).IsInvertible := by
  let B : AmbientCoordinates d → AmbientCoordinates d →L[ℝ] ℝ :=
    fun w => affineEvaluation (F w)
  have hB : DifferentiableWithinAt ℝ B U z :=
    (affineCoefficient.differentiableAt.comp_differentiableWithinAt z hF).add_const _
  let L := coefficientJet B U z
  have hL : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro a ha
    let g := fun w => B w a
    have hj : affineJet g U z = 0 := (coefficientJet_apply hB hU a).symm.trans ha
    have hgrad : spatialGradient g U z = 0 := congrArg Prod.fst hj
    have hgz : g z = 0 := by
      have h := congrArg Prod.snd hj
      simpa [affineJet, hgrad, spatialPairing] using h
    have hp : HasFDerivWithinAt (fun w => (F w, (0 : ℝ)))
        ((fderivWithin ℝ F U z).prod 0) U z :=
      hF.hasFDerivWithinAt.prodMk (hasFDerivWithinAt_const (0 : ℝ) z U)
    have hd := ((spatialCovector a.1).hasFDerivAt.comp_hasFDerivWithinAt z hp).add_const a.2
    have hd' : HasFDerivWithinAt g
        ((spatialCovector a.1).comp ((fderivWithin ℝ F U z).prod 0)) U z := by
      exact hd.congr (fun w _ => affineEvaluation_apply (F w) a)
        (affineEvaluation_apply (F z) a)
    have hkill (v : Coordinates d) : spatialCovector a.1 (v, 0) = 0 := by
      obtain ⟨w, rfl⟩ := hSurj v
      have h := height_time_derivative_apply hgrad (w, 0)
      simpa [hd'.fderivWithin hU] using h
    have ha₁ : a.1 = 0 := by
      funext i
      simpa [spatialCovector_apply, spatialPairing, Pi.single_apply] using hkill (Pi.single i 1)
    have ha₂ : a.2 = 0 := by
      simpa [g, B, affineEvaluation_apply, ha₁, spatialCovector_apply, spatialPairing] using hgz
    exact Prod.ext ha₁ ha₂
  exact ⟨L.toContinuousLinearEquivOfDetNeZero (det_ne_zero_of_injective hL),
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _⟩

private theorem regularAmbientAffinePerturbation {d : ℕ}
    {F : AmbientCoordinates d → Coordinates d} {f : AmbientCoordinates d → ℝ}
    {U V : Set (AmbientCoordinates d)} (hU : UniqueDiffOn ℝ U)
    (hF : ContDiffOn ℝ 2 F U) (hf : ContDiffOn ℝ 2 f U)
    (hSurj : ∀ z ∈ U, Function.Surjective (fun v : Coordinates d =>
      fderivWithin ℝ F U z (v, 0)))
    (forbidden : Finset ℝ) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ a ∈ V, let g := fun z => f z - affineEvaluation (F z) a
      ∀ z ∈ U, affineJet g U z = 0 →
        (fderivWithin ℝ (affineJet g U) U z).det ≠ 0 ∧ z.2 ∉ forbidden := by
  let B : AmbientCoordinates d → AmbientCoordinates d →L[ℝ] ℝ :=
    fun w => affineEvaluation (F w)
  have hB : ContDiffOn ℝ 2 B U :=
    (affineCoefficient.contDiff.comp_contDiffOn hF).add contDiffOn_const
  have hi z (hz : z ∈ U) : (coefficientJet B U z).IsInvertible :=
    coefficientJet_affine_invertible ((hF z hz).differentiableWithinAt (by norm_num))
      (hU z hz) (hSurj z hz)
  obtain ⟨a, ha, h⟩ := regularVaryingAffinePerturbation hU
    ((affineJet_contDiffOn hU hf).differentiableOn (by norm_num))
    ((coefficientJet_contDiffOn hU hB).differentiableOn (by norm_num))
    hi forbidden hV hne
  let g := fun w => f w - B w a
  have hEq : EqOn (affineJet g U) (fun w => affineJet f U w - coefficientJet B U w a) U := by
    intro z hz
    change affineJet g U z = affineJet f U z - coefficientJet B U z a
    have hBd := (hB z hz).differentiableWithinAt (by norm_num)
    rw [coefficientJet_apply hBd (hU z hz) a]
    exact affineJet_sub ((hf z hz).differentiableWithinAt (by norm_num))
      (hBd.clm_apply (differentiableWithinAt_const a)) (hU z hz)
  refine ⟨a, ha, ?_⟩
  change ∀ z ∈ U, affineJet g U z = 0 → _
  intro z hz hj
  have hd := h z hz ((hEq hz).symm.trans hj)
  rw [fderivWithin_congr hEq (hEq hz)]
  exact hd

private theorem smoothIsotopy_chartPerturbation {d : ℕ} {N M A : Type*}
    [TopologicalSpace N] [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {H : N × Time → M} (hH : SmoothIsotopy (d := d) H)
    (b : SmoothChart (X := M) (E := AmbientCoordinates d))
    {C : Set (AmbientCoordinates d)} (hC : IsCompact C) (hCb : C ⊆ b.chart.target)
    {V : Set A} (hV : IsOpen V) {F : A → AmbientCoordinates d → AmbientCoordinates d}
    (hF : ContDiffOn ℝ ∞ (fun w : A × AmbientCoordinates d => F w.1 w.2) (V ×ˢ univ))
    (hFix : ∀ a ∈ V, ∀ x ∉ C, F a x = x)
    (hD : ∀ a ∈ V,
      ∃ e : AmbientCoordinates d ≃ₘ^∞⟮𝓘(ℝ, AmbientCoordinates d), 𝓘(ℝ, AmbientCoordinates d)⟯
          AmbientCoordinates d, ∀ x, e x = F a x) :
    let G := fun a z => chartExtension b (F a) (H z)
    (∀ a ∈ V, SmoothIsotopy (d := d) (G a)) ∧
    ContMDiffOn
      ((𝓘(ℝ, A)).prod ((𝓘(ℝ, Coordinates d)).prod (𝓘(ℝ, ℝ))))
      (𝓘(ℝ, AmbientCoordinates d)) ∞
      (fun w : A × (N × ℝ) => G w.1 (w.2.1, clampTime w.2.2))
      (V ×ˢ {z | z.2 ∈ Icc (0 : ℝ) 1}) := by
  let S : Set (N × ℝ) := {z | z.2 ∈ Icc (0 : ℝ) 1}
  let G := fun a z => chartExtension b (F a) (H z)
  have hi (a : A) (ha : a ∈ V) : Function.Injective (F a) := by
    obtain ⟨e, he⟩ := hD a ha
    intro x y hxy
    exact e.injective ((he x).trans (hxy.trans (he y).symm))
  have hMaps (a : A) (ha : a ∈ V) : MapsTo (F a) b.chart.target b.chart.target := by
    intro x hx
    by_contra hy
    exact hy ((hi a ha (hFix a ha _ (fun h => hy (hCb h)))).symm ▸ hx)
  have hs := chartExtension_smoothFamily b hC hCb hV hF hMaps hFix
  have hP : ContMDiffOn
      ((𝓘(ℝ, A)).prod ((𝓘(ℝ, Coordinates d)).prod (𝓘(ℝ, ℝ))))
      ((𝓘(ℝ, A)).prod (𝓘(ℝ, AmbientCoordinates d))) ∞
      (fun w : A × (N × ℝ) => (w.1, H (w.2.1, clampTime w.2.2))) (V ×ˢ S) :=
    contMDiff_fst.contMDiffOn.prodMk
      (hH.1.comp contMDiff_snd.contMDiffOn (fun w hw => hw.2))
  have hGF := hs.comp hP (fun w hw => ⟨hw.1, mem_univ _⟩)
  refine ⟨?_, hGF⟩
  intro a ha
  obtain ⟨e, he⟩ := hD a ha
  have hef : (e : AmbientCoordinates d → AmbientCoordinates d) = F a := funext he
  obtain ⟨g, hg⟩ := chartExtension_diffeomorph b hC hCb e (by simpa [hef] using hFix a ha)
  have hgf : (g : M → M) = chartExtension b (F a) := by rw [funext hg, hef]
  refine ⟨?_, ?_⟩
  · change ContMDiffOn _ _ ∞ (chartExtension b (F a) ∘ _) _
    rw [← hgf]
    exact g.contMDiff_toFun.comp_contMDiffOn hH.1
  · intro t
    simpa only [G, ← hgf, Function.comp_def] using smoothEmbedding_postcompDiffeomorph (hH.2 t) g

private theorem lipschitz_of_smooth_compactSupport {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : E → F} (hB : ContDiff ℝ ∞ B) (hBs : HasCompactSupport B) :
    ∃ K : ℝ≥0, LipschitzWith K B := by
  have hBc : Continuous (fderiv ℝ B) := hB.continuous_fderiv (by simp)
  have hs : HasCompactSupport (fderiv ℝ B) := HasCompactSupport.fderiv ℝ hBs
  obtain ⟨C, hC⟩ := HasCompactSupport.exists_bound_of_continuous hs hBc
  let K : ℝ≥0 := ⟨max 0 C, le_max_left _ _⟩
  refine ⟨K, lipschitzWith_of_nnnorm_fderiv_le (hB.differentiable (by simp)) ?_⟩
  intro x
  exact (hC x).trans (le_max_right _ _)

private theorem diffeomorph_eventually_of_lipschitzFamily {A E : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : E → A →L[ℝ] E} (hB : ContDiff ℝ ∞ B) {K : ℝ≥0} (hL : LipschitzWith K B) :
    ∀ᶠ a in nhds (0 : A), ∃ e : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      ∀ x, e x = x + B x a := by
  have hnear : ∀ᶠ a : A in nhds 0, ‖a‖ * (K : ℝ) < 1 := by
    have hc : Continuous (fun a : A => ‖a‖ * (K : ℝ)) := continuous_norm.mul continuous_const
    exact hc.continuousAt (isOpen_Iio.mem_nhds (by simp : ‖(0 : A)‖ * (K : ℝ) ∈ Iio 1))
  filter_upwards [hnear] with a ha
  let P : (A →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E a
  have hP : ‖P‖ ≤ ‖a‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T =>
    by simpa [P, mul_comm] using T.le_opNorm a
  have hPn : ‖P‖₊ ≤ ‖a‖₊ := hP
  have hsmall : ‖P‖₊ * K < 1 :=
    (mul_le_mul_of_nonneg_right hPn (zero_le : 0 ≤ K)).trans_lt ha
  let R : E → E := fun x => B x a
  have hc : ContDiff ℝ ∞ R := P.contDiff.comp hB
  have hLip : LipschitzWith (‖P‖₊ * K) R := P.lipschitz.comp hL
  exact diffeomorphOfSmallLipschitz hc hLip hsmall


private theorem affineBumpFamily {d : ℕ} {c : AmbientCoordinates d}
    (φ : ContDiffBump c) :
    ∃ V : Set (AmbientCoordinates d), IsOpen V ∧ (0 : AmbientCoordinates d) ∈ V ∧
      let F := fun (a x : AmbientCoordinates d) =>
        x + (0, -φ x * affineEvaluation x.1 a)
      (∀ a ∈ V, ∃ e : AmbientCoordinates d ≃ₘ^∞⟮𝓘(ℝ, AmbientCoordinates d),
          𝓘(ℝ, AmbientCoordinates d)⟯ AmbientCoordinates d, ∀ x, e x = F a x) ∧
      ContDiff ℝ ∞ (fun w : AmbientCoordinates d × AmbientCoordinates d => F w.1 w.2) ∧
      ∀ a x, x ∉ Metric.closedBall c φ.rOut → F a x = x := by
  let Y := AmbientCoordinates d
  let ι : ℝ →L[ℝ] Y := (0 : ℝ →L[ℝ] Coordinates d).prod (ContinuousLinearMap.id ℝ ℝ)
  let B : Y → Y →L[ℝ] Y := fun x => (-φ x) • ι.comp (affineEvaluation x.1)
  have hF (a x : Y) : x + B x a = x + (0, -φ x * affineEvaluation x.1 a) := by
    change x + (-φ x) • (0, affineEvaluation x.1 a) = _
    rw [Prod.smul_mk, smul_zero, smul_eq_mul]
  have hEval : ContDiff ℝ ∞ (fun x : Y => affineEvaluation x.1) :=
    (affineCoefficient.contDiff.comp contDiff_fst).add contDiff_const
  have hB : ContDiff ℝ ∞ B :=
    φ.contDiff.neg.smul (contDiff_const.clm_comp hEval)
  have hBs : HasCompactSupport B := by
    change IsCompact (closure (Function.support B))
    refine (isCompact_closedBall c φ.rOut).of_isClosed_subset isClosed_closure ?_
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    by_contra h
    have h0 : φ x = 0 := φ.zero_of_le_dist (le_of_lt (not_le.mp h))
    exact hx (by simp [B, h0])
  obtain ⟨K, hK⟩ := lipschitz_of_smooth_compactSupport hB hBs
  have hNear := diffeomorph_eventually_of_lipschitzFamily hB hK
  obtain ⟨V, hV₁, hV₂, hV₃⟩ := _root_.mem_nhds_iff.mp hNear
  refine ⟨V, hV₂, hV₃, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨e, he⟩ := hV₁ ha
    exact ⟨e, fun x => (he x).trans (hF a x)⟩
  · have h := contDiff_snd.add ((hB.comp contDiff_snd).clm_apply contDiff_fst)
    change ContDiff ℝ ∞ (fun w : Y × Y => w.2 + B w.2 w.1) at h
    rwa [show (fun w : Y × Y => w.2 + B w.2 w.1) =
      (fun w : Y × Y => w.2 + (0, -φ w.2 * affineEvaluation w.2.1 w.1)) from
      funext (fun w => hF w.1 w.2)] at h
  · intro a x hx
    have h0 : φ x = 0 := φ.zero_of_le_dist (le_of_lt (not_le.mp hx))
    simp [h0]
private theorem affineJet_congr {d : ℕ} {f g : AmbientCoordinates d → ℝ}
    {U : Set (AmbientCoordinates d)} (he : EqOn f g U) :
    EqOn (affineJet f U) (affineJet g U) U := by
  intro z hz
  have hd := fderivWithin_congr (𝕜 := ℝ) he (he hz)
  have hs : spatialGradient f U z = spatialGradient g U z := by
    unfold spatialGradient
    rw [hd]
  simp only [affineJet, hs, he hz]

private def SmoothParameterFamily {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    (V : Set (AmbientCoordinates d)) (G : AmbientCoordinates d → N × Time → M) : Prop :=
  ContMDiffOn
    ((𝓘(ℝ, AmbientCoordinates d)).prod ((𝓘(ℝ, Coordinates d)).prod (𝓘(ℝ, ℝ))))
    (𝓘(ℝ, AmbientCoordinates d)) ∞
    (fun w : AmbientCoordinates d × (N × ℝ) => G w.1 (w.2.1, clampTime w.2.2))
    (V ×ˢ {z | z.2 ∈ Icc (0 : ℝ) 1})

private def ParameterStable {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    (P : (N × Time → M) → Prop) : Prop :=
  ∀ {V : Set (AmbientCoordinates d)} {G : AmbientCoordinates d → N × Time → M}
    {p : AmbientCoordinates d}, IsOpen V → p ∈ V → SmoothParameterFamily V G →
      P (G p) → ∀ᶠ q in nhds p, P (G q)

private theorem chartAffineRegularization {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {H : N × Time → M} (hH : SmoothIsotopy (d := d) H)
    (a : SmoothChart (X := N) (E := Coordinates d))
    (b : SmoothChart (X := M) (E := AmbientCoordinates d))
    {c : AmbientCoordinates d} (φ : ContDiffBump c)
    (hφ : Metric.closedBall c φ.rOut ⊆ b.chart.target)
    (U : Set (AmbientCoordinates d)) (hU : UniqueDiffOn ℝ U)
    (hUa : U ⊆ a.chart.target ×ˢ Icc 0 1)
    (hUb : ∀ x ∈ U, H (a.chart.symm x.1, clampTime x.2) ∈ b.chart.source)
    (hBall : ∀ x ∈ U, b.chart (H (a.chart.symm x.1, clampTime x.2))
      ∈ Metric.closedBall c φ.rIn)
    (hSurj : ∀ z ∈ U, Function.Surjective (fun v : Coordinates d =>
      fderivWithin ℝ
        (fun x : AmbientCoordinates d => (b.chart (H (a.chart.symm x.1, clampTime x.2))).1)
        U z (v, 0)))
    (keep : (N × Time → M) → Prop)
    (hkeep : ∀ {V : Set (AmbientCoordinates d)} {G : AmbientCoordinates d → N × Time → M}
      {p : AmbientCoordinates d}, IsOpen V → p ∈ V → SmoothParameterFamily V G →
      (∀ q ∈ V, SmoothIsotopy (d := d) (G q)) → G p = H → keep (G p) →
      ∀ᶠ q in nhds p, keep (G q))
    (hkeepH : keep H) (forbidden : Finset ℝ) :
    ∃ G : N × Time → M, SmoothIsotopy (d := d) G ∧ keep G ∧
      (∀ q, H q ∉ b.chart.symm '' Metric.closedBall c φ.rOut → G q = H q) ∧
      (∀ x ∈ U, G (a.chart.symm x.1, clampTime x.2) ∈ b.chart.source) ∧
      let g := fun x : AmbientCoordinates d =>
        (b.chart (G (a.chart.symm x.1, clampTime x.2))).2
      ∀ z ∈ U, affineJet g U z = 0 →
        (fderivWithin ℝ (affineJet g U) U z).det ≠ 0 ∧ z.2 ∉ forbidden := by
  let X := AmbientCoordinates d
  let F := fun (p x : X) => x + (0, -φ x * affineEvaluation x.1 p)
  obtain ⟨V, hV, h0, hD, hF, hFix⟩ := affineBumpFamily φ
  let G := fun p z => chartExtension b (F p) (H z)
  obtain ⟨hG, hFamily⟩ := smoothIsotopy_chartPerturbation hH b
    (isCompact_closedBall c φ.rOut) hφ hV (F := F) hF.contDiffOn
    (fun p _ x hx => hFix p x hx) hD
  have hG₀ : G 0 = H := by
    funext z
    apply chartExtension_apply_outside b (C := ∅)
    · intro x _
      simp [F]
    · simp
  have hKeeps : ∀ᶠ p in nhds (0 : X), keep (G p) :=
    hkeep hV h0 hFamily hG hG₀ (hG₀.symm ▸ hkeepH)
  have hVE : ∀ᶠ p in nhds (0 : X), p ∈ V := hV.mem_nhds h0
  obtain ⟨V', hV'sub, hV', hV'₀⟩ := mem_nhds_iff.mp (hVE.and hKeeps)
  let P := fun x : X => b.chart (H (a.chart.symm x.1, clampTime x.2))
  have hP : ContDiffOn ℝ 2 P U := contDiffOn_infty.mp
    ((b.smoothToFun.comp (chartIsotopy_contMDiffOn hH a hUa) hUb).contDiffOn) 2
  obtain ⟨p, hp, hreg⟩ := regularAmbientAffinePerturbation hU
    hP.fst hP.snd hSurj forbidden hV' ⟨0, hV'₀⟩
  have hVp : p ∈ V := (hV'sub hp).1
  obtain ⟨e, he⟩ := hD p hVp
  have hm : MapsTo (F p) b.chart.target b.chart.target := by
    intro y hy
    by_contra hn
    have hxy : F p (F p y) = F p y := hFix p _ (fun hx => hn (hφ hx))
    have hEq : F p y = y := e.injective ((he _).trans (hxy.trans (he _).symm))
    exact hn (hEq.symm ▸ hy)
  have hGF (x : X) (hx : x ∈ U) :
      G p (a.chart.symm x.1, clampTime x.2) = b.chart.symm (F p (P x)) := by
    classical
    exact if_pos (hUb x hx)
  have hMem (x : X) (hx : x ∈ U) : F p (P x) ∈ b.chart.target :=
    hm (b.chart.map_source (hUb x hx))
  refine ⟨G p, hG p hVp, (hV'sub hp).2, ?_, ?_, ?_⟩
  · exact fun q hq => chartExtension_apply_outside b (hFix p) hq
  · intro x hx
    rw [hGF x hx]
    exact b.chart.map_target (hMem x hx)
  · let g := fun x : X => (b.chart (G p (a.chart.symm x.1, clampTime x.2))).2
    have heq : EqOn g (fun x => (P x).2 - affineEvaluation (P x).1 p) U := by
      intro x hx
      change (b.chart (G p (a.chart.symm x.1, clampTime x.2))).2 = _
      rw [hGF x hx, b.chart.right_inv (hMem x hx)]
      have hOne : φ (P x) = 1 := φ.one_of_mem_closedBall (hBall x hx)
      change (P x).2 + -φ (P x) * affineEvaluation (P x).1 p = _
      rw [hOne, neg_mul, one_mul]
      exact (sub_eq_add_neg _ _).symm
    have hj := affineJet_congr heq
    change ∀ z ∈ U, affineJet g U z = 0 → _
    intro z hz hjz
    rw [fderivWithin_congr hj (hj hz)]
    exact hreg z hz ((hj hz).symm.trans hjz)

private theorem smoothEmbedding_mfderiv_injective {D E N M : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace N] [ChartedSpace D N] [TopologicalSpace M] [ChartedSpace E M]
    {f : N → M} (hf : IsSmoothEmbedding (𝓘(ℝ, D)) (𝓘(ℝ, E)) ∞ f) (p : N) :
    Function.Injective (mfderiv (𝓘(ℝ, D)) (𝓘(ℝ, E)) f p) := by
  let h := hf.isImmersion
  letI := (inferInstance : NormedAddCommGroup h.complement)
  letI := (inferInstance : NormedSpace ℝ h.complement)
  let hx := h.isImmersionOfComplement_complement p
  let L : E →L[ℝ] D := (ContinuousLinearMap.fst ℝ D h.complement).comp
    hx.equiv.symm.toContinuousLinearMap
  let g : M → N := hx.domChart.symm ∘ L ∘ hx.codChart
  have hw (x : N) (hx₀ : x ∈ hx.domChart.source) :
      hx.codChart (f x) = hx.equiv (hx.domChart x, 0) := by
    have ht : hx.domChart x ∈ (hx.domChart.extend (𝓘(ℝ, D))).target := by
      simpa using hx.domChart.map_source hx₀
    have hh := hx.writtenInCharts ht
    change hx.codChart (f (hx.domChart.symm (hx.domChart x))) = hx.equiv (hx.domChart x, 0) at hh
    rwa [hx.domChart.left_inv hx₀] at hh
  have hL (x : N) (hx₀ : x ∈ hx.domChart.source) :
      L (hx.codChart (f x)) = hx.domChart x := by
    rw [hw x hx₀]
    change (hx.equiv.symm (hx.equiv (hx.domChart x, 0))).1 = hx.domChart x
    rw [hx.equiv.symm_apply_apply]
  have hg : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, D)) ∞ g (f p) := by
    have hc := (contMDiffOn_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas).contMDiffAt
      (hx.codChart.open_source.mem_nhds hx.mem_codChart_source)
    have ht : L (hx.codChart (f p)) ∈ hx.domChart.target := by
      rw [hL p hx.mem_domChart_source]
      exact hx.domChart.map_source hx.mem_domChart_source
    exact ((contMDiffOn_symm_of_mem_maximalAtlas hx.domChart_mem_maximalAtlas).contMDiffAt
      (hx.domChart.open_target.mem_nhds ht)).comp (f p)
      (L.contDiff.contMDiff.contMDiffAt.comp (f p) hc)
  have he : g ∘ f =ᶠ[nhds p] id := by
    filter_upwards [hx.domChart.open_source.eventually_mem hx.mem_domChart_source] with x hxs
    change hx.domChart.symm (L (hx.codChart (f x))) = x
    rw [hL x hxs, hx.domChart.left_inv hxs]
  have hd := he.mfderiv_eq (I := 𝓘(ℝ, D)) (I' := 𝓘(ℝ, D))
  rw [mfderiv_comp p (hg.mdifferentiableAt (by simp))
    (hf.contMDiff.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_id] at hd
  intro u v huv
  have h := congrArg (fun w => mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, D)) g (f p) w) huv
  change (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, D)) g (f p)).comp
      (mfderiv (𝓘(ℝ, D)) (𝓘(ℝ, E)) f p) u =
    (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, D)) g (f p)).comp
      (mfderiv (𝓘(ℝ, D)) (𝓘(ℝ, E)) f p) v at h
  rw [hd] at h
  exact h

private theorem smoothChart_mfderiv_injective {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    (a : SmoothChart (X := X) (E := E)) {x : X} (hx : x ∈ a.chart.source) :
    Function.Injective (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) a.chart x) := by
  have ha := a.smoothToFun.contMDiffAt (a.chart.open_source.mem_nhds hx)
  have hi := a.smoothInvFun.contMDiffAt (a.chart.open_target.mem_nhds (a.chart.map_source hx))
  have he : a.chart.symm ∘ a.chart =ᶠ[nhds x] id := by
    filter_upwards [a.chart.open_source.eventually_mem hx] with y hy
    exact a.chart.left_inv hy
  have hd := he.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
  rw [mfderiv_comp x (hi.mdifferentiableAt (by simp))
    (ha.mdifferentiableAt (by simp)), mfderiv_id] at hd
  intro u v huv
  have h := congrArg (fun w => mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) a.chart.symm (a.chart x) w) huv
  change (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) a.chart.symm (a.chart x)).comp
      (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) a.chart x) u =
    (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) a.chart.symm (a.chart x)).comp
      (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) a.chart x) v at h
  rw [hd] at h
  exact h

private theorem chartTrack_slice_derivative {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {H : N × Time → M} (hH : SmoothIsotopy (d := d) H)
    (a : SmoothChart (X := N) (E := Coordinates d))
    (b : SmoothChart (X := M) (E := AmbientCoordinates d))
    {W : Set (AmbientCoordinates d)} (hW : IsOpen W)
    (hUa : timeSlab d ∩ W ⊆ a.chart.target ×ˢ Icc 0 1)
    (hUb : ∀ x ∈ timeSlab d ∩ W, H (a.chart.symm x.1, clampTime x.2) ∈ b.chart.source)
    {z : AmbientCoordinates d} (hz : z ∈ timeSlab d ∩ W) :
    let P := fun x : AmbientCoordinates d => b.chart (H (a.chart.symm x.1, clampTime x.2))
    let P₀ := fun y : Coordinates d => b.chart (H (a.chart.symm y, clampTime z.2))
    let I : Coordinates d →L[ℝ] AmbientCoordinates d := (ContinuousLinearMap.id ℝ _).prod 0
    fderiv ℝ P₀ z.1 = (fderivWithin ℝ P (timeSlab d ∩ W) z).comp I ∧
      Function.Injective (fderiv ℝ P₀ z.1) := by
  let U := timeSlab d ∩ W
  let P := fun x : AmbientCoordinates d => b.chart (H (a.chart.symm x.1, clampTime x.2))
  let P₀ := fun y : Coordinates d => b.chart (H (a.chart.symm y, clampTime z.2))
  let I : Coordinates d →L[ℝ] AmbientCoordinates d := (ContinuousLinearMap.id ℝ _).prod 0
  let ι : Coordinates d → AmbientCoordinates d := fun x => I x + (0, z.2)
  have hι (x : Coordinates d) : ι x = (x, z.2) := by simp [ι, I]
  have hzι : ι z.1 = z := by rw [hι]
  have hP : ContDiffOn ℝ ∞ P U :=
    (b.smoothToFun.comp (chartIsotopy_contMDiffOn hH a hUa) hUb).contDiffOn
  have hnh : ι ⁻¹' U ∈ nhds z.1 := by
    have hιc : Continuous ι := I.continuous.add continuous_const
    filter_upwards [hιc.continuousAt (x := z.1) (hzι ▸ hW.mem_nhds hz.2)] with y hy
    exact ⟨⟨mem_univ _, by rw [hι]; exact hz.1.2⟩, hy⟩
  have heq : P ∘ ι = P₀ := by
    funext x
    simp [P, P₀, Function.comp_def, hι]
  have hD : fderiv ℝ P₀ z.1 = (fderivWithin ℝ P U z).comp I := by
    have h := ((hP z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
    rw [← hzι] at h
    have hi : HasFDerivWithinAt ι I (ι ⁻¹' U) z.1 :=
      (I.hasFDerivAt.add_const (0, z.2)).hasFDerivWithinAt
    have hd := h.comp z.1 hi (mapsTo_preimage ι U)
    rw [heq, hzι] at hd
    exact (hd.hasFDerivAt hnh).fderiv
  refine ⟨hD, ?_⟩
  let A := 𝓘(ℝ, Coordinates d)
  let B := 𝓘(ℝ, AmbientCoordinates d)
  let i : Coordinates d → N := a.chart.symm
  let S : N → M := fun p => H (p, clampTime z.2)
  have hi := a.smoothInvFun.contMDiffAt (a.chart.open_target.mem_nhds (hUa hz).1)
  have hb := b.smoothToFun.contMDiffAt (b.chart.open_source.mem_nhds (hUb z hz))
  have hs := (hH.2 (clampTime z.2)).contMDiff.contMDiffAt (x := i z.1)
  have hsi := hs.comp z.1 hi
  have hd₁ := mfderiv_comp z.1 (hs.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  have hd₂ := mfderiv_comp z.1 (hb.mdifferentiableAt (by simp)) (hsi.mdifferentiableAt (by simp))
  have hi_inj : Function.Injective (mfderiv A A i z.1) := by
    have hto := a.smoothToFun.contMDiffAt
      (a.chart.open_source.mem_nhds (a.chart.map_target (hUa hz).1))
    have he : a.chart ∘ i =ᶠ[nhds z.1] id := by
      filter_upwards [a.chart.open_target.eventually_mem (hUa hz).1] with y hy
      exact a.chart.right_inv hy
    have hd := he.mfderiv_eq (I := A) (I' := A)
    rw [mfderiv_comp z.1 (hto.mdifferentiableAt (by simp))
      (hi.mdifferentiableAt (by simp)), mfderiv_id] at hd
    intro u v huv
    have h := congrArg (fun w => mfderiv A A a.chart (i z.1) w) huv
    change ((mfderiv A A a.chart (i z.1)).comp (mfderiv A A i z.1)) u =
      ((mfderiv A A a.chart (i z.1)).comp (mfderiv A A i z.1)) v at h
    rw [hd] at h
    exact h
  have hS := smoothEmbedding_mfderiv_injective (hH.2 (clampTime z.2)) (i z.1)
  have hB := smoothChart_mfderiv_injective b (hUb z hz)
  change Function.Injective (fderiv ℝ (b.chart ∘ (S ∘ i)) z.1)
  rw [← mfderiv_eq_fderiv, hd₂, hd₁]
  exact hB.comp (hS.comp hi_inj)

private theorem chartTrack_horizontal_surjective {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {H : N × Time → M} (hH : SmoothIsotopy (d := d) H)
    (a : SmoothChart (X := N) (E := Coordinates d))
    (b : SmoothChart (X := M) (E := AmbientCoordinates d))
    {W : Set (AmbientCoordinates d)} (hW : IsOpen W)
    (hUa : timeSlab d ∩ W ⊆ a.chart.target ×ˢ Icc 0 1)
    (hUb : ∀ x ∈ timeSlab d ∩ W, H (a.chart.symm x.1, clampTime x.2) ∈ b.chart.source)
    {z : AmbientCoordinates d} (hz : z ∈ timeSlab d ∩ W)
    (hzero : spatialGradient
      (fun x : AmbientCoordinates d => (b.chart (H (a.chart.symm x.1, clampTime x.2))).2)
      (timeSlab d ∩ W) z = 0) :
    Function.Surjective (fun v : Coordinates d => fderivWithin ℝ
      (fun x : AmbientCoordinates d => (b.chart (H (a.chart.symm x.1, clampTime x.2))).1)
      (timeSlab d ∩ W) z (v, 0)) := by
  let U := timeSlab d ∩ W
  let P := fun x : AmbientCoordinates d => b.chart (H (a.chart.symm x.1, clampTime x.2))
  let D := fderivWithin ℝ P U z
  let I : Coordinates d →L[ℝ] AmbientCoordinates d := (ContinuousLinearMap.id ℝ _).prod 0
  let F := (ContinuousLinearMap.fst ℝ (Coordinates d) ℝ).comp (D.comp I)
  have hUc := ((uniqueDiffOn_timeSlab d).inter hW) z hz
  have hP : ContDiffOn ℝ ∞ P U :=
    (b.smoothToFun.comp (chartIsotopy_contMDiffOn hH a hUa) hUb).contDiffOn
  have hD := ((hP z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hF := hD.fst.fderivWithin hUc
  have hS := hD.snd.fderivWithin hUc
  have hDI : Function.Injective (D.comp I) := by
    obtain ⟨he, hi⟩ := chartTrack_slice_derivative hH a b hW hUa hUb hz
    rwa [he] at hi
  have hnormal (v : Coordinates d) : (D (v, 0)).2 = 0 := by
    have h := height_time_derivative_apply hzero (v, 0)
    rw [hS] at h
    change (D (v, 0)).2 = (0 : ℝ) * (D (0, 1)).2 at h
    simpa only [zero_mul] using h
  have hFi : Function.Injective F := by
    intro x y hxy
    apply hDI
    exact Prod.ext hxy ((hnormal x).trans (hnormal y).symm)
  have hFs : Function.Surjective F := LinearMap.injective_iff_surjective.mp hFi
  rw [hF]
  exact hFs

private theorem ParameterStable.and {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    {P Q : (N × Time → M) → Prop}
    (hP : ParameterStable (d := d) P) (hQ : ParameterStable (d := d) Q) :
    ParameterStable (d := d) (fun G => P G ∧ Q G) := by
  intro V G p hV hp hG h
  exact (hP hV hp hG h.1).and (hQ hV hp hG h.2)

private theorem parameterStable_finset {d : ℕ} {N M ι : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    (S : Finset ι) (P : ι → (N × Time → M) → Prop)
    (hP : ∀ i ∈ S, ParameterStable (d := d) (P i)) :
    ParameterStable (d := d) (fun G => ∀ i ∈ S, P i G) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro V G p hV hp hG h
      simp
  | @insert i S hi ih =>
      intro V G p hV hp hG h
      have hi' := hP i (Finset.mem_insert_self i S) hV hp hG
        (h i (Finset.mem_insert_self i S))
      have hS := ih (fun j hj => hP j (Finset.mem_insert_of_mem hj)) hV hp hG
        (fun j hj => h j (Finset.mem_insert_of_mem hj))
      filter_upwards [hi', hS] with q hqi hqS j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hqi
      · exact hqS j hj

private theorem whitneyTests_slack_parameterStable {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    (H : N × Time → M) (tests : List (WhitneyTest (d := d) H)) (r : ℕ) (ε : ℝ) :
    ParameterStable (d := d) (fun G => ∃ η < ε, ∀ test ∈ tests, test.close G r η) := by
  intro V G p hV hp hG h
  obtain ⟨η, hη, ht⟩ := h
  let δ := (ε - η) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have single (test : WhitneyTest (d := d) H) (hc : test.close (G p) r η) :
      ∀ᶠ q in nhds p, test.close (G q) r (δ + η) := by
    let test' : WhitneyTest (d := d) (G p) :=
      ⟨test.sourceChart, test.targetChart, test.points, test.compact, test.within_source,
        fun x hx => (hc x hx).1⟩
    filter_upwards [whitneyTest_eventually_close hV hp hG test' r hδ] with q hq
    intro x hx
    have hh := hq x hx
    refine ⟨hh.1, fun j hj => ?_⟩
    have h₁ := hh.2 j hj
    have h₂ := (hc x hx).2 j hj
    change ‖iteratedFDerivWithin ℝ j (test.inCoordinates (G q)) (timeSlab d) x -
      iteratedFDerivWithin ℝ j (test.inCoordinates (G p)) (timeSlab d) x‖ < δ at h₁
    change ‖iteratedFDerivWithin ℝ j (test.inCoordinates (G p)) (timeSlab d) x -
      iteratedFDerivWithin ℝ j (test.inCoordinates H) (timeSlab d) x‖ < η at h₂
    have hsum := (norm_add_le _ _).trans_lt (add_lt_add h₁ h₂)
    rwa [sub_add_sub_cancel] at hsum
  have he : ∀ᶠ q in nhds p, ∀ test ∈ tests, test.close (G q) r (δ + η) := by
    induction tests with
    | nil => simp
    | cons head tail ih =>
      filter_upwards [single head (ht head (by simp)), ih (fun t h => ht t (by simp [h]))]
        with q hq hqs t h
      rcases List.mem_cons.mp h with rfl | h
      · exact hq
      · exact hqs t h
  filter_upwards [he] with q hq
  exact ⟨δ + η, by dsimp [δ]; linarith, hq⟩

private structure LocalRegularizationRequirement {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    (K : Set M) where
  domain : Set (N × Time)
  open_domain : IsOpen domain
  ready : (N × Time → M) → Prop
  good : (N × Time → M) → Prop
  stable_ready : ParameterStable (d := d) ready
  stable_good : ParameterStable (d := d) good
  regular : ∀ G, SmoothIsotopy (d := d) G → good G →
    ∀ z ∈ domain, Tangency (d := d) K G z → IsRegularTangency (d := d) K G z
  perturb : ∀ H, SmoothIsotopy (d := d) H → ready H →
    ∀ (keep : (N × Time → M) → Prop), ParameterStable (d := d) keep → keep H →
      ∃ G, SmoothIsotopy (d := d) G ∧ keep G ∧ good G

private theorem regularize_from_local_requirements {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [CompactSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {K : Set M} {H : N × Time → M} (hH : SmoothIsotopy (d := d) H)
    (cover : N × Time → LocalRegularizationRequirement (d := d) K)
    (hcover : ∀ z, z ∈ (cover z).domain)
    (hready : ∀ z, (cover z).ready H)
    (keep : (N × Time → M) → Prop)
    (hkeep : ParameterStable (d := d) keep) (hkeepH : keep H) :
    ∃ G, SmoothIsotopy (d := d) G ∧ keep G ∧
      ∀ z, Tangency (d := d) K G z → IsRegularTangency (d := d) K G z := by
  classical
  letI : CompactSpace Time := isCompact_iff_compactSpace.mp isCompact_Icc
  have hunion : (univ : Set (N × Time)) ⊆ ⋃ z, (cover z).domain := by
    intro z _
    exact mem_iUnion.mpr ⟨z, hcover z⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun z => (cover z).domain)
    (fun z => (cover z).open_domain) hunion
  let keep' : (N × Time → M) → Prop := fun G =>
    keep G ∧ ∀ i ∈ S, (cover i).ready G
  have hskeep : ParameterStable (d := d) keep' := by
    intro V F p hV hp hF h
    have hready' := parameterStable_finset S (fun i => (cover i).ready)
      (fun i _ => (cover i).stable_ready) hV hp hF h.2
    exact (hkeep hV hp hF h.1).and hready'
  have hinit : keep' H := ⟨hkeepH, fun i _ => hready i⟩
  have aux (J : Finset (N × Time)) (hJ : J ⊆ S) :
      ∃ G, SmoothIsotopy (d := d) G ∧ keep' G ∧ ∀ i ∈ J, (cover i).good G := by
    induction J using Finset.induction_on with
    | empty => exact ⟨H, hH, hinit, by simp⟩
    | @insert i J hi ih =>
      have hJS : J ⊆ S := fun j hj => hJ (Finset.mem_insert_of_mem hj)
      obtain ⟨F, hF, hFkeep, hFgood⟩ := ih hJS
      have hreadyF := hFkeep.2 i (hJ (Finset.mem_insert_self i J))
      have hp : ParameterStable (d := d) (fun F => keep' F ∧ ∀ j ∈ J, (cover j).good F) := by
        intro V F p hV hp hF h
        have hs := parameterStable_finset J (fun j => (cover j).good)
          (fun j _ => (cover j).stable_good) hV hp hF h.2
        exact (hskeep hV hp hF h.1).and hs
      obtain ⟨G, hG, hGkeep, hGgood⟩ := (cover i).perturb F hF hreadyF (fun F => keep' F ∧ ∀ j ∈ J, (cover j).good F)
        (@hp) ⟨hFkeep, hFgood⟩
      refine ⟨G, hG, hGkeep.1, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hGgood
      · exact hGkeep.2 j hj
  obtain ⟨G, hG, hGkeep, hGgood⟩ := aux S Subset.rfl
  refine ⟨G, hG, hGkeep.1, fun z hz => ?_⟩
  have hzU := hS (mem_univ z)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hzU
  obtain ⟨hiS, hzi⟩ := mem_iUnion.mp hi
  exact (cover i).regular G hG (hGgood i hiS) z hzi hz

private theorem chartFamily_source {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    {V : Set (AmbientCoordinates d)} {G : AmbientCoordinates d → N × Time → M}
    (hG : SmoothParameterFamily V G)
    (a : SmoothChart (X := N) (E := Coordinates d)) :
    ContMDiffOn (𝓘(ℝ, AmbientCoordinates d × AmbientCoordinates d))
      (𝓘(ℝ, AmbientCoordinates d)) ∞
      (fun z => G z.1 (a.chart.symm z.2.1, clampTime z.2.2))
      (V ×ˢ (timeSlab d ∩ (a.chart.target ×ˢ univ))) := by
  let A := AmbientCoordinates d
  let X := AmbientCoordinates d
  let S : Set X := univ ×ˢ Icc (0 : ℝ) 1
  let W₀ : Set X := a.chart.target ×ˢ univ
  let F : A × X → M := fun z => G z.1 (a.chart.symm z.2.1, clampTime z.2.2)
  have hF : ContMDiffOn (𝓘(ℝ, A × X)) (𝓘(ℝ, X)) ∞ F (V ×ˢ (S ∩ W₀)) := by
    let e : A × X → A × (N × ℝ) := fun z =>
      (z.1, (a.chart.symm z.2.1, z.2.2))
    have hsnd : ContMDiff (𝓘(ℝ, A × X)) (𝓘(ℝ, X)) ∞ (Prod.snd : A × X → X) :=
      (ContinuousLinearMap.snd ℝ A X).contDiff.contMDiff
    have hfst : ContMDiff (𝓘(ℝ, A × X)) (𝓘(ℝ, A)) ∞ (Prod.fst : A × X → A) :=
      (ContinuousLinearMap.fst ℝ A X).contDiff.contMDiff
    have hp : ContMDiff (𝓘(ℝ, A × X)) (𝓘(ℝ, Coordinates d)) ∞
        (fun z : A × X => z.2.1) :=
      (ContinuousLinearMap.fst ℝ (Coordinates d) ℝ).contDiff.contMDiff.comp hsnd
    have ht : ContMDiff (𝓘(ℝ, A × X)) (𝓘(ℝ, ℝ)) ∞ (fun z : A × X => z.2.2) :=
      (ContinuousLinearMap.snd ℝ (Coordinates d) ℝ).contDiff.contMDiff.comp hsnd
    have hxe := a.smoothInvFun.comp (hp.contMDiffOn (s := V ×ˢ (S ∩ W₀)))
      (fun z hz => hz.2.2.1)
    exact hG.comp (hfst.contMDiffOn.prodMk (hxe.prodMk ht.contMDiffOn))
      (fun z hz => (show e z ∈ V ×ˢ {z | z.2 ∈ Icc (0 : ℝ) 1} from ⟨hz.1, hz.2.1.2⟩))
  exact hF

private theorem chartFamily_targets {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    {V : Set (AmbientCoordinates d)} (hV : IsOpen V)
    {G : AmbientCoordinates d → N × Time → M} (hG : SmoothParameterFamily V G)
    {a₀ : AmbientCoordinates d} (ha₀ : a₀ ∈ V)
    (a : SmoothChart (X := N) (E := Coordinates d))
    (b : SmoothChart (X := M) (E := AmbientCoordinates d))
    {C : Set (AmbientCoordinates d)} (hC : IsCompact C)
    (hCa : C ⊆ a.chart.target ×ˢ Icc 0 1)
    (hCb : ∀ x ∈ C, G a₀ (a.chart.symm x.1, clampTime x.2) ∈ b.chart.source) :
    ∃ V' W : Set (AmbientCoordinates d), IsOpen V' ∧ a₀ ∈ V' ∧ IsOpen W ∧
      C ⊆ timeSlab d ∩ W ∧
      (∀ p ∈ V', ∀ x ∈ timeSlab d ∩ W,
        G p (a.chart.symm x.1, clampTime x.2) ∈ b.chart.source) ∧
      ContDiffOn ℝ ∞ (fun z : AmbientCoordinates d × AmbientCoordinates d =>
        b.chart (G z.1 (a.chart.symm z.2.1, clampTime z.2.2))) (V' ×ˢ (timeSlab d ∩ W)) := by
  let A := AmbientCoordinates d
  let X := AmbientCoordinates d
  let S := timeSlab d
  let W₀ : Set X := a.chart.target ×ˢ univ
  have hW₀ : IsOpen W₀ := a.chart.open_target.prod isOpen_univ
  let F : A × X → M := fun z => G z.1 (a.chart.symm z.2.1, clampTime z.2.2)
  have hF := chartFamily_source hG a
  let D : Set (A × X) := V ×ˢ (S ∩ W₀)
  let Q : Set (A × X) := F ⁻¹' b.chart.source
  let O := interior (Q ∪ Dᶜ)
  have hsub : ({a₀} : Set A) ×ˢ C ⊆ O := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    have hp' : p = a₀ := hp
    subst p
    have hzD : (a₀, z) ∈ D :=
      ⟨ha₀, ⟨mem_univ _, (hCa hz).2⟩, ⟨(hCa hz).1, mem_univ _⟩⟩
    have hq : Q ∈ nhdsWithin (a₀, z) D :=
      hF.continuousOn (a₀, z) hzD
        (b.chart.open_source.mem_nhds (hCb z hz))
    obtain ⟨U, hU, hUQ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hq
    apply mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hU ?_)
    intro p hp
    by_cases hpD : p ∈ D
    · exact Or.inl (hUQ ⟨hp, hpD⟩)
    · exact Or.inr hpD
  obtain ⟨V₁, W₁, hV₁, hW₁, haV₁, hKW₁, hbox⟩ :=
    generalized_tube_lemma isCompact_singleton hC isOpen_interior hsub
  let V' := V ∩ V₁
  let W := W₀ ∩ W₁
  let S' := S ∩ W
  have hV' : IsOpen V' := hV.inter hV₁
  have ha' : a₀ ∈ V' := ⟨ha₀, haV₁ (mem_singleton _)⟩
  have hW : IsOpen W := hW₀.inter hW₁
  have hKS' : C ⊆ S' := fun z hz =>
    ⟨⟨mem_univ _, (hCa hz).2⟩,
      ⟨(hCa hz).1, mem_univ _⟩, hKW₁ hz⟩
  have hboxD : V' ×ˢ S' ⊆ D := fun p hp => ⟨hp.1.1, hp.2.1, hp.2.2.1⟩
  have hboxQ : V' ×ˢ S' ⊆ Q := by
    intro p hp
    have hO : p ∈ O := hbox ⟨hp.1.2, hp.2.2.2⟩
    exact (interior_subset hO).resolve_right (fun hn => hn (hboxD hp))
  let P : A × X → X := fun p => b.chart (F p)
  have hP : ContDiffOn ℝ ∞ P (V' ×ˢ S') :=
    (b.smoothToFun.comp (hF.mono hboxD) hboxQ).contDiffOn
  exact ⟨V', W, hV', ha', hW, hKS', fun p hp x hx => hboxQ (show (p, x) ∈ V' ×ˢ S' from ⟨hp, hx⟩), hP⟩

private theorem fderivWithin_family {A E F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Set A} {U : Set E}
    {f : A × E → F} {a : A} {x : E}
    (ha : a ∈ V) (hx : UniqueDiffWithinAt ℝ U x)
    (hf : DifferentiableWithinAt ℝ f (V ×ˢ U) (a, x)) :
    fderivWithin ℝ (fun y => f (a, y)) U x =
      (fderivWithin ℝ f (V ×ˢ U) (a, x)).comp
        ((0 : E →L[ℝ] A).prod (ContinuousLinearMap.id ℝ E)) := by
  let i : E → A × E := fun y => (a, y)
  let L : E →L[ℝ] A × E := (0 : E →L[ℝ] A).prod (ContinuousLinearMap.id ℝ E)
  have hi : HasFDerivWithinAt i L U x :=
    (hasFDerivWithinAt_const a x U).prodMk (hasFDerivAt_id x).hasFDerivWithinAt
  exact (hf.hasFDerivWithinAt.comp x hi (fun y hy => ⟨ha, hy⟩)).fderivWithin hx

private theorem affineJet_family_contDiffOn {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] {d : ℕ}
    {V : Set A} (hV : IsOpen V) {U : Set (AmbientCoordinates d)} (hU : UniqueDiffOn ℝ U)
    {f : A × AmbientCoordinates d → ℝ} (hf : ContDiffOn ℝ 2 f (V ×ˢ U)) :
    ContDiffOn ℝ 1 (fun p : A × AmbientCoordinates d =>
      affineJet (fun y => f (p.1, y)) U p.2) (V ×ˢ U) := by
  let D := fderivWithin ℝ f (V ×ˢ U)
  let g : A × AmbientCoordinates d → Coordinates d :=
    fun p i => D p (0, (Pi.single i 1, 0))
  have hD : ContDiffOn ℝ 1 D (V ×ˢ U) :=
    hf.fderivWithin (hV.uniqueDiffOn.prod hU) (by norm_num)
  have hg : ContDiffOn ℝ 1 g (V ×ˢ U) :=
    contDiffOn_pi.mpr (fun i => hD.clm_apply contDiffOn_const)
  have hp : ContDiffOn ℝ 1 (fun p : A × AmbientCoordinates d => spatialPairing (g p) p.2.1)
      (V ×ˢ U) := by
    unfold spatialPairing
    apply ContDiffOn.sum
    intro i _
    exact ((contDiffOn_pi.mp hg) i).mul (by fun_prop)
  refine (hg.prodMk ((hf.of_le (by norm_num)).sub hp)).congr ?_
  intro p hp
  have hDf := fderivWithin_family hp.1 (hU p.2 hp.2)
    ((hf p hp).differentiableWithinAt (by norm_num))
  have hgrad : spatialGradient (fun y => f (p.1, y)) U p.2 = g p := by
    funext i
    simp [spatialGradient, g, D, hDf]
  simp only [affineJet, hgrad]

private theorem affineJet_regular_eventually {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] {d : ℕ}
    {V : Set A} (hV : IsOpen V) {a : A} (ha : a ∈ V)
    {U C : Set (AmbientCoordinates d)} (hU : UniqueDiffOn ℝ U)
    (hC : IsCompact C) (hCU : C ⊆ U) {B : Set ℝ} (hB : IsOpen B)
    {f : A × AmbientCoordinates d → ℝ} (hf : ContDiffOn ℝ 2 f (V ×ˢ U))
    (hgood : ∀ x ∈ C, affineJet (fun y => f (a, y)) U x = 0 →
      (fderivWithin ℝ (affineJet (fun y => f (a, y)) U) U x).det ≠ 0 ∧ x.2 ∈ B) :
    ∀ᶠ b in nhds a, ∀ x ∈ C, affineJet (fun y => f (b, y)) U x = 0 →
      (fderivWithin ℝ (affineJet (fun y => f (b, y)) U) U x).det ≠ 0 ∧ x.2 ∈ B := by
  let E := AmbientCoordinates d
  let J : A × E → E := fun p => affineJet (fun y => f (p.1, y)) U p.2
  let L : E →L[ℝ] A × E := (0 : E →L[ℝ] A).prod (ContinuousLinearMap.id ℝ E)
  let Q := fun p : A × E => ((fderivWithin ℝ J (V ×ˢ U) p).comp L).det
  have hJ : ContDiffOn ℝ 1 J (V ×ˢ U) := affineJet_family_contDiffOn hV hU hf
  have hQ : ContinuousOn Q (V ×ˢ U) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (((hJ.fderivWithin (m := 0) (hV.uniqueDiffOn.prod hU) (by norm_num)).continuousOn).clm_comp
        continuousOn_const)
  have heq (p : A × E) (hp : p ∈ V ×ˢ U) :
      Q p = (fderivWithin ℝ (affineJet (fun y => f (p.1, y)) U) U p.2).det := by
    unfold Q
    rw [fderivWithin_family hp.1 (hU p.2 hp.2) ((hJ p hp).differentiableWithinAt (by norm_num))]
  have hev : ∀ᶠ b in nhds a, ∀ x ∈ C,
      J (b, x) ≠ 0 ∨ (Q (b, x) ≠ 0 ∧ x.2 ∈ B) := by
    apply compact_parameter_eventually hC hCU (hV.mem_nhds ha)
      (P := fun p : A × E => J p ≠ 0 ∨ (Q p ≠ 0 ∧ p.2.2 ∈ B))
    intro x hx
    have hp : (a, x) ∈ V ×ˢ U := ⟨ha, hCU hx⟩
    by_cases hh : J (a, x) = 0
    · obtain ⟨hd, ht⟩ := hgood x hx hh
      have hQn : ∀ᶠ p in nhdsWithin (a, x) (V ×ˢ U), Q p ≠ 0 :=
        hQ _ hp (isOpen_compl_singleton.mem_nhds ((heq _ hp).trans_ne hd))
      have hBn := continuous_snd.comp continuous_snd |>.continuousAt (x := (a, x)) (hB.mem_nhds ht)
      have hBt : ∀ᶠ p : A × E in nhdsWithin (a, x) (V ×ˢ U), p.2.2 ∈ B :=
        mem_nhdsWithin_of_mem_nhds hBn
      exact (hQn.and hBt).mono fun _ h => Or.inr h
    · have hJn : ∀ᶠ p in nhdsWithin (a, x) (V ×ˢ U), J p ≠ 0 :=
        hJ.continuousOn _ hp (isOpen_compl_singleton.mem_nhds hh)
      exact hJn.mono fun _ h => Or.inl h
  filter_upwards [hev, (show ∀ᶠ b in nhds a, b ∈ V from hV.mem_nhds ha)] with b hb hbV x hx hz
  have hr := (hb x hx).resolve_left (fun hn => hn hz)
  exact ⟨(heq (b, x) ⟨hbV, hCU hx⟩) ▸ hr.1, hr.2⟩

private theorem fderivWithin_open_restriction {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (S : Set E) {W : Set E} (hW : IsOpen W) {x : E} (hx : x ∈ W) :
    fderivWithin ℝ f (S ∩ W) x = fderivWithin ℝ f S x :=
  fderivWithin_congr_set (by
    filter_upwards [hW.mem_nhds hx] with _ hy
    exact propext (and_iff_left hy))

private theorem affineJet_open_restriction {d : ℕ} (f : AmbientCoordinates d → ℝ)
    (S : Set (AmbientCoordinates d)) {W : Set (AmbientCoordinates d)} (hW : IsOpen W)
    {x : AmbientCoordinates d} (hx : x ∈ W) :
    affineJet f (S ∩ W) x = affineJet f S x := by
  have h := fderivWithin_open_restriction f S hW hx
  have hg : spatialGradient f (S ∩ W) x = spatialGradient f S x :=
    funext fun i => DFunLike.congr_fun h (Pi.single i 1, 0)
  simp only [affineJet, hg]

private theorem affineJet_derivative_open_restriction {d : ℕ}
    (f : AmbientCoordinates d → ℝ) (S : Set (AmbientCoordinates d))
    {W : Set (AmbientCoordinates d)} (hW : IsOpen W)
    {x : AmbientCoordinates d} (hx : x ∈ S ∩ W) :
    fderivWithin ℝ (affineJet f (S ∩ W)) (S ∩ W) x =
      fderivWithin ℝ (affineJet f S) S x := by
  have he : EqOn (affineJet f (S ∩ W)) (affineJet f S) (S ∩ W) :=
    fun y hy => affineJet_open_restriction f S hW hy.2
  rw [fderivWithin_congr he (he hx), fderivWithin_open_restriction _ S hW hx.2]

private def chartRegularOn {d : ℕ} {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    (a : SmoothChart (X := N) (E := Coordinates d))
    (b : SmoothChart (X := M) (E := AmbientCoordinates d))
    (C : Set (AmbientCoordinates d)) (G : N × Time → M) : Prop :=
  (∀ x ∈ C, G (a.chart.symm x.1, clampTime x.2) ∈ b.chart.source) ∧
    let f := fun x : AmbientCoordinates d => (b.chart (G (a.chart.symm x.1, clampTime x.2))).2
    ∀ x ∈ C, affineJet f (timeSlab d) x = 0 →
      (fderivWithin ℝ (affineJet f (timeSlab d)) (timeSlab d) x).det ≠ 0 ∧ x.2 ∈ Ioo 0 1

private theorem chartRegularOn_parameterStable {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    (a : SmoothChart (X := N) (E := Coordinates d))
    (b : SmoothChart (X := M) (E := AmbientCoordinates d))
    {C : Set (AmbientCoordinates d)} (hC : IsCompact C)
    (hCa : C ⊆ a.chart.target ×ˢ Icc 0 1) :
    ParameterStable (d := d) (chartRegularOn a b C) := by
  intro V G p hV hp hG h
  obtain ⟨V', W, hV', hp', hW, hCW, htarget, hP⟩ :=
    chartFamily_targets hV hG hp a b hC hCa h.1
  let f := fun z : AmbientCoordinates d × AmbientCoordinates d =>
    (b.chart (G z.1 (a.chart.symm z.2.1, clampTime z.2.2))).2
  have hf : ContDiffOn ℝ 2 f (V' ×ˢ (timeSlab d ∩ W)) :=
    contDiffOn_infty.mp hP.snd 2
  have hlocal (q : AmbientCoordinates d) (x : AmbientCoordinates d) (hx : x ∈ C) :
      affineJet (fun y => f (q, y)) (timeSlab d ∩ W) x =
        affineJet (fun y => f (q, y)) (timeSlab d) x :=
    affineJet_open_restriction _ _ hW (hCW hx).2
  have hdlocal (q : AmbientCoordinates d) (x : AmbientCoordinates d) (hx : x ∈ C) :
      fderivWithin ℝ (affineJet (fun y => f (q, y)) (timeSlab d ∩ W))
          (timeSlab d ∩ W) x =
        fderivWithin ℝ (affineJet (fun y => f (q, y)) (timeSlab d)) (timeSlab d) x :=
    affineJet_derivative_open_restriction _ _ hW (hCW hx)
  have he := affineJet_regular_eventually hV' hp'
    ((uniqueDiffOn_timeSlab d).inter hW) hC hCW isOpen_Ioo hf (by
      intro x hx hzero
      rw [hdlocal p x hx]
      exact h.2 x hx ((hlocal p x hx).symm.trans hzero))
  filter_upwards [hV'.mem_nhds hp', he] with q hq hg
  refine ⟨fun x hx => htarget q hq x (hCW hx), fun x hx hzero => ?_⟩
  rw [← hdlocal q x hx]
  exact hg x hx ((hlocal q x hx).trans hzero)

private theorem chartAvoids_parameterStable {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    (a : SmoothChart (X := N) (E := Coordinates d)) {K : Set M} (hK : IsClosed K)
    {C : Set (AmbientCoordinates d)} (hC : IsCompact C)
    (hCa : C ⊆ a.chart.target ×ˢ Icc 0 1) :
    ParameterStable (d := d) (fun G =>
      ∀ x ∈ C, G (a.chart.symm x.1, clampTime x.2) ∉ K) := by
  intro V G p hV hp hG h
  have hCa' : C ⊆ timeSlab d ∩ (a.chart.target ×ˢ univ) := fun x hx =>
    ⟨⟨mem_univ _, (hCa hx).2⟩, ⟨(hCa hx).1, mem_univ _⟩⟩
  refine compact_parameter_eventually hC hCa' (hV.mem_nhds hp)
    (P := fun w => G w.1 (a.chart.symm w.2.1, clampTime w.2.2) ∉ K) ?_
  intro x hx
  exact (chartFamily_source hG a).continuousOn (p, x) ⟨hp, hCa' hx⟩
    (hK.isOpen_compl.mem_nhds (h x hx))

private noncomputable def horizontalDerivative {d : ℕ} (F : AmbientCoordinates d → Coordinates d)
    (S : Set (AmbientCoordinates d)) (x : AmbientCoordinates d) :
    Coordinates d →L[ℝ] Coordinates d :=
  (fderivWithin ℝ F S x).comp ((ContinuousLinearMap.id ℝ (Coordinates d)).prod 0)

private theorem horizontalDerivative_det_iff {d : ℕ} (F : AmbientCoordinates d → Coordinates d)
    (S : Set (AmbientCoordinates d)) (x : AmbientCoordinates d) :
    (horizontalDerivative F S x).det ≠ 0 ↔
      Function.Surjective (fun v : Coordinates d => fderivWithin ℝ F S x (v, 0)) := by
  change (horizontalDerivative F S x).toLinearMap.det ≠ 0 ↔
    Function.Surjective (horizontalDerivative F S x).toLinearMap
  rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff, LinearMap.ker_eq_bot]
  exact LinearMap.injective_iff_surjective

private theorem horizontalDerivative_continuousOn {d : ℕ}
    {F : AmbientCoordinates d → Coordinates d} {S : Set (AmbientCoordinates d)}
    (hS : UniqueDiffOn ℝ S) (hF : ContDiffOn ℝ 1 F S) :
    ContinuousOn (horizontalDerivative F S) S :=
  (hF.fderivWithin (m := 0) hS (by norm_num)).continuousOn.clm_comp continuousOn_const

private theorem horizontalDerivative_open_restriction {d : ℕ}
    (F : AmbientCoordinates d → Coordinates d) (S : Set (AmbientCoordinates d))
    {W : Set (AmbientCoordinates d)} (hW : IsOpen W) {x : AmbientCoordinates d} (hx : x ∈ W) :
    horizontalDerivative F (S ∩ W) x = horizontalDerivative F S x := by
  unfold horizontalDerivative
  rw [fderivWithin_open_restriction F S hW hx]

private def chartAffineReady {d : ℕ} {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    (a : SmoothChart (X := N) (E := Coordinates d))
    (b : SmoothChart (X := M) (E := AmbientCoordinates d))
    (C : Set (AmbientCoordinates d)) (c : AmbientCoordinates d) (r : ℝ)
    (G : N × Time → M) : Prop :=
  let P := fun x : AmbientCoordinates d => b.chart (G (a.chart.symm x.1, clampTime x.2))
  ∀ x ∈ C, G (a.chart.symm x.1, clampTime x.2) ∈ b.chart.source ∧ P x ∈ Metric.ball c r ∧
    (horizontalDerivative (fun y => (P y).1) (timeSlab d) x).det ≠ 0

private theorem chartAffineReady_parameterStable {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    (a : SmoothChart (X := N) (E := Coordinates d))
    (b : SmoothChart (X := M) (E := AmbientCoordinates d))
    {C : Set (AmbientCoordinates d)} (hC : IsCompact C)
    (hCa : C ⊆ a.chart.target ×ˢ Icc 0 1) (c : AmbientCoordinates d) (r : ℝ) :
    ParameterStable (d := d) (chartAffineReady a b C c r) := by
  intro V G p hV hp hG h
  obtain ⟨V', W, hV', hp', hW, hCW, htarget, hP⟩ :=
    chartFamily_targets hV hG hp a b hC hCa (fun x hx => (h x hx).1)
  let X := AmbientCoordinates d
  let S := timeSlab d
  let U := S ∩ W
  let P := fun w : X × X => b.chart (G w.1 (a.chart.symm w.2.1, clampTime w.2.2))
  let F := fun w : X × X => (P w).1
  let I : Coordinates d →L[ℝ] X := (ContinuousLinearMap.id ℝ _).prod 0
  let L : X →L[ℝ] X × X := (0 : X →L[ℝ] X).prod (ContinuousLinearMap.id ℝ X)
  let D := fun w => ((fderivWithin ℝ F (V' ×ˢ U) w).comp (L.comp I)).det
  have hU : UniqueDiffOn ℝ U := (uniqueDiffOn_timeSlab d).inter hW
  have hF : ContDiffOn ℝ 1 F (V' ×ˢ U) := contDiffOn_infty.mp hP.fst 1
  have hD : ContinuousOn D (V' ×ˢ U) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((hF.fderivWithin (m := 0) (hV'.uniqueDiffOn.prod hU) (by norm_num)).continuousOn.clm_comp
        continuousOn_const)
  have heq (q : X) (hq : q ∈ V') (x : X) (hx : x ∈ C) :
      D (q, x) = (horizontalDerivative (fun y => F (q, y)) S x).det := by
    rw [← horizontalDerivative_open_restriction _ S hW (hCW hx).2]
    unfold horizontalDerivative D
    rw [fderivWithin_family hq (hU x (hCW hx))
      ((hF (q, x) ⟨hq, hCW hx⟩).differentiableWithinAt (by norm_num))]
    rfl
  have he : ∀ᶠ q in nhds p, ∀ x ∈ C, P (q, x) ∈ Metric.ball c r ∧ D (q, x) ≠ 0 := by
    refine compact_parameter_eventually hC hCW (hV'.mem_nhds hp')
      (P := fun w => P w ∈ Metric.ball c r ∧ D w ≠ 0) ?_
    intro x hx
    have hx' : (p, x) ∈ V' ×ˢ U := ⟨hp', hCW hx⟩
    have hb : P (p, x) ∈ Metric.ball c r := (h x hx).2.1
    have hn : D (p, x) ≠ 0 := (heq p hp' x hx).trans_ne (h x hx).2.2
    have he₁ : ∀ᶠ w in nhdsWithin (p, x) (V' ×ˢ U), P w ∈ Metric.ball c r :=
      hP.continuousOn _ hx' (Metric.isOpen_ball.mem_nhds hb)
    have he₂ : ∀ᶠ w in nhdsWithin (p, x) (V' ×ˢ U), D w ≠ 0 :=
      hD _ hx' (isOpen_compl_singleton.mem_nhds hn)
    exact he₁.and he₂
  filter_upwards [hV'.mem_nhds hp', he] with q hq hgood x hx
  exact ⟨htarget q hq x (hCW hx), (hgood x hx).1, (heq q hq x hx).symm.trans_ne (hgood x hx).2⟩

private theorem chartRegularOn_isRegularTangency {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {K : Set M} {G : N × Time → M} (hG : SmoothIsotopy (d := d) G)
    (a : SmoothChart (X := N) (E := Coordinates d))
    (b : SmoothChart (X := M) (E := AmbientCoordinates d)) (hfb : Flattens K b)
    {C : Set (AmbientCoordinates d)} (hC : chartRegularOn a b C G)
    {z : N × Time} (ha : z.1 ∈ a.chart.source) (hz : isotopyCoordinates a z ∈ C)
    (ht : Tangency (d := d) K G z) :
    IsRegularTangency (d := d) K G z := by
  let x := isotopyCoordinates a z
  have hval : G (a.chart.symm x.1, clampTime x.2) = G z := by
    simp [x, isotopyCoordinates, a.chart.left_inv ha, clampTime_coe]
  have hb : G z ∈ b.chart.source := hval ▸ hC.1 x hz
  obtain ⟨W, hW, hxW, hWa, hWb⟩ := chartRegion hG a b z ha hb
  let f := fun u : AmbientCoordinates d => (b.chart (G (a.chart.symm u.1, clampTime u.2))).2
  have hxU : x ∈ timeSlab d ∩ W := ⟨⟨mem_univ _, z.2.2⟩, hxW⟩
  have hzJ : affineJet f (timeSlab d ∩ W) x = 0 :=
    (tangency_iff_affineJet_zero hG a b hfb hW hWa hWb z ha hxW).mp ht
  obtain ⟨hdet, htime⟩ := hC.2 x hz ((affineJet_open_restriction f _ hW hxW).symm.trans hzJ)
  refine ⟨htime, a, b, W, ha, hfb, hW, hxW, hWa, hWb, ?_⟩
  change (fderivWithin ℝ (affineJet f (timeSlab d ∩ W)) (timeSlab d ∩ W) x).det ≠ 0
  rwa [affineJet_derivative_open_restriction f (timeSlab d) hW hxU]

private theorem chartNeighborhood_open {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (Coordinates d) N]
    (a : SmoothChart (X := N) (E := Coordinates d))
    {W : Set (AmbientCoordinates d)} (hW : IsOpen W) :
    IsOpen {z : N × Time | z.1 ∈ a.chart.source ∧ isotopyCoordinates a z ∈ W} := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨ha, hz⟩
  have he : ∀ᶠ w : N × Time in nhds z, w.1 ∈ a.chart.source :=
    continuous_fst.continuousAt (a.chart.open_source.mem_nhds ha)
  exact he.and (continuousAt_isotopyCoordinates a ha (hW.mem_nhds hz))

private theorem closedBall_in_relative_event {E : Type*} [PseudoMetricSpace E]
    {S W : Set E} {x : E} (hW : IsOpen W) (hxW : x ∈ W) {P : E → Prop}
    (hP : ∀ᶠ y in nhdsWithin x (S ∩ W), P y) :
    ∃ r > 0, S ∩ Metric.closedBall x r ⊆ S ∩ W ∧
      ∀ y ∈ S ∩ Metric.closedBall x r, P y := by
  obtain ⟨U, hU, hUP⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hP
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (hW.mem_nhds hxW))
  have hp : 0 < δ / 2 := half_pos hδ
  have hsub : Metric.closedBall x (δ / 2) ⊆ U ∩ W := by
    intro y hy
    exact hδU (lt_of_le_of_lt hy (half_lt_self hδ))
  refine ⟨δ / 2, hp, fun y hy => ⟨hy.1, (hsub hy.2).2⟩, ?_⟩
  exact fun y hy => hUP ⟨(hsub hy.2).1, hy.1, (hsub hy.2).2⟩

private theorem timeSlab_closedBall_compact {d : ℕ} (x : AmbientCoordinates d) (r : ℝ) :
    IsCompact (timeSlab d ∩ Metric.closedBall x r) :=
  (isCompact_closedBall x r).inter_left (isClosed_univ.prod isClosed_Icc)

private theorem affineLocalRequirement {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {K : Set M} {a : SmoothChart (X := N) (E := Coordinates d)}
    {b : SmoothChart (X := M) (E := AmbientCoordinates d)} (hb : Flattens K b)
    {c : AmbientCoordinates d} (φ : ContDiffBump c)
    (hφ : Metric.closedBall c φ.rOut ⊆ b.chart.target)
    {u : AmbientCoordinates d} {ρ : ℝ} (hρ : 0 < ρ)
    (hUa : timeSlab d ∩ Metric.closedBall u ρ ⊆ a.chart.target ×ˢ Icc 0 1) :
    ∃ R : LocalRegularizationRequirement (d := d) K,
      R.domain = {z | z.1 ∈ a.chart.source ∧ isotopyCoordinates a z ∈ Metric.ball u (ρ / 2)} ∧
      R.ready = chartAffineReady a b (timeSlab d ∩ Metric.closedBall u ρ) c φ.rIn := by
  let C := timeSlab d ∩ Metric.closedBall u ρ
  let C' := timeSlab d ∩ Metric.closedBall u (ρ / 2)
  let W := Metric.ball u ρ
  let U := timeSlab d ∩ W
  have hUC : U ⊆ C := inter_subset_inter Subset.rfl Metric.ball_subset_closedBall
  have hC'U : C' ⊆ U := fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 (half_lt_self hρ)⟩
  let ready := chartAffineReady a b C c φ.rIn
  let good := chartRegularOn a b C'
  refine ⟨⟨_, chartNeighborhood_open a Metric.isOpen_ball, ready, good,
    chartAffineReady_parameterStable a b (timeSlab_closedBall_compact u ρ) hUa c φ.rIn,
    chartRegularOn_parameterStable a b (timeSlab_closedBall_compact u (ρ / 2)) (hC'U.trans (hUC.trans hUa)),
    ?_, ?_⟩, rfl, rfl⟩
  · intro G hG hg z hz ht
    have hza : z.1 ∈ a.chart.source := hz.1
    have hzC : isotopyCoordinates a z ∈ C' :=
      ⟨⟨mem_univ _, z.2.2⟩, Metric.ball_subset_closedBall hz.2⟩
    exact chartRegularOn_isRegularTangency hG a b hb hg hza hzC ht
  · intro H hH hready keep hkeep hkeepH
    have hUb : ∀ x ∈ U, H (a.chart.symm x.1, clampTime x.2) ∈ b.chart.source :=
      fun x hx => (hready x (hUC hx)).1
    have hBall : ∀ x ∈ U, b.chart (H (a.chart.symm x.1, clampTime x.2)) ∈
        Metric.closedBall c φ.rIn := fun x hx => Metric.ball_subset_closedBall (hready x (hUC hx)).2.1
    have hSurj : ∀ z ∈ U, Function.Surjective (fun v : Coordinates d => fderivWithin ℝ
        (fun x : AmbientCoordinates d => (b.chart (H (a.chart.symm x.1, clampTime x.2))).1)
        U z (v, 0)) := by
      intro z hz
      apply (horizontalDerivative_det_iff _ U z).mp
      rw [horizontalDerivative_open_restriction _ (timeSlab d) Metric.isOpen_ball hz.2]
      exact (hready z (hUC hz)).2.2
    obtain ⟨G, hG, hkeepG, _, hGb, hreg⟩ := chartAffineRegularization hH a b φ hφ U
      ((uniqueDiffOn_timeSlab d).inter Metric.isOpen_ball) (hUC.trans hUa)
      hUb hBall hSurj keep (fun {_ _ _} hV hp hF _ _ => hkeep hV hp hF) hkeepH {0, 1}
    refine ⟨G, hG, hkeepG, ?_⟩
    change chartRegularOn a b C' G
    refine ⟨fun x hx => hGb x (hC'U hx), ?_⟩
    dsimp only
    intro x hx hzero
    let f := fun y : AmbientCoordinates d => (b.chart (G (a.chart.symm y.1, clampTime y.2))).2
    have hxU := hC'U hx
    have hzJ : affineJet f U x = 0 :=
      (affineJet_open_restriction f (timeSlab d) Metric.isOpen_ball hxU.2).trans hzero
    obtain ⟨hd, ht⟩ := hreg x hxU hzJ
    rw [affineJet_derivative_open_restriction f (timeSlab d) Metric.isOpen_ball hxU] at hd
    have hne : x.2 ≠ 0 ∧ x.2 ≠ 1 := by simpa using ht
    exact ⟨hd, lt_of_le_of_ne hx.1.2.1 hne.1.symm, lt_of_le_of_ne hx.1.2.2 hne.2⟩

private def unchangedLocalRequirement {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {K : Set M} (domain : Set (N × Time)) (hD : IsOpen domain)
    (P : (N × Time → M) → Prop) (hP : ParameterStable (d := d) P)
    (hreg : ∀ G, SmoothIsotopy (d := d) G → P G →
      ∀ z ∈ domain, Tangency (d := d) K G z → IsRegularTangency (d := d) K G z) :
    LocalRegularizationRequirement (d := d) (N := N) K where
  domain := domain
  open_domain := hD
  ready := P
  good := P
  stable_ready := hP
  stable_good := hP
  regular := hreg
  perturb := fun H hH h _ _ hk => ⟨H, hH, hk, h⟩

private theorem localRegularizationRequirement_exists {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {K : Set M} (hK : ClosedHypersurface (d := d) K)
    {H : N × Time → M} (hH : SmoothIsotopy (d := d) H) (z : N × Time) :
    ∃ R : LocalRegularizationRequirement (d := d) K, z ∈ R.domain ∧ R.ready H := by
  let a : SmoothChart (X := N) (E := Coordinates d) :=
    ⟨chartAt (Coordinates d) z.1, contMDiffOn_chart, contMDiffOn_chart_symm⟩
  have ha : z.1 ∈ a.chart.source := mem_chart_source _ _
  let u := isotopyCoordinates a z
  let S := timeSlab d
  let Q := fun (G : N × Time → M) (x : AmbientCoordinates d) =>
    G (a.chart.symm x.1, clampTime x.2)
  have hu : u ∈ S := ⟨mem_univ _, z.2.2⟩
  have hQu : Q H u = H z := by simp [Q, u, isotopyCoordinates, a.chart.left_inv ha, clampTime_coe]
  have hQe (G : N × Time → M) (w : N × Time) (hw : w.1 ∈ a.chart.source) :
      Q G (isotopyCoordinates a w) = G w := by
    simp [Q, isotopyCoordinates, a.chart.left_inv hw, clampTime_coe]
  by_cases hzK : H z ∈ K
  · obtain ⟨b, hb, hfb⟩ := hK.2 (H z) hzK
    obtain ⟨W, hW, huW, hWa, hWb⟩ := chartRegion hH a b z ha hb
    let U := S ∩ W
    let P := fun x : AmbientCoordinates d => b.chart (Q H x)
    let f := fun x : AmbientCoordinates d => (P x).2
    have hU : UniqueDiffOn ℝ U := (uniqueDiffOn_timeSlab d).inter hW
    have huU : u ∈ U := ⟨hu, huW⟩
    have hP : ContDiffOn ℝ ∞ P U :=
      (b.smoothToFun.comp (chartIsotopy_contMDiffOn hH a hWa) hWb).contDiffOn
    by_cases ht : Tangency (d := d) K H z
    · let c := P u
      have hc : c ∈ b.chart.target := b.chart.map_source (hWb u huU)
      obtain ⟨r, hr, hrb⟩ := Metric.mem_nhds_iff.mp (b.chart.open_target.mem_nhds hc)
      let φ : ContDiffBump c := ⟨r / 4, r / 2, by linarith, by linarith⟩
      have hφ : Metric.closedBall c φ.rOut ⊆ b.chart.target :=
        fun _ hx => hrb (lt_of_le_of_lt hx (half_lt_self hr))
      have hcu : P u ∈ Metric.ball c φ.rIn := Metric.mem_ball_self φ.rIn_pos
      have hJ : affineJet f U u = 0 :=
        (tangency_iff_affineJet_zero hH a b hfb hW hWa hWb z ha huW).mp ht
      have hzgrad : spatialGradient f U u = 0 := congrArg Prod.fst hJ
      have hsurj := chartTrack_horizontal_surjective hH a b hW hWa hWb huU hzgrad
      have hdet := (horizontalDerivative_det_iff (fun x => (P x).1) U u).mpr hsurj
      have hD : ContinuousOn (fun x => (horizontalDerivative (fun y => (P y).1) U x).det) U :=
        ContinuousLinearMap.continuous_det.comp_continuousOn
          (horizontalDerivative_continuousOn hU (contDiffOn_infty.mp hP.fst 1))
      have he₁ : ∀ᶠ x in nhdsWithin u U, P x ∈ Metric.ball c φ.rIn :=
        hP.continuousOn u huU (Metric.isOpen_ball.mem_nhds hcu)
      have he₂ : ∀ᶠ x in nhdsWithin u U,
          (horizontalDerivative (fun y => (P y).1) U x).det ≠ 0 :=
        hD u huU (isOpen_compl_singleton.mem_nhds hdet)
      have he := he₁.and he₂
      obtain ⟨ρ, hρ, hsub, hs⟩ := closedBall_in_relative_event hW huW he
      obtain ⟨R, hdom, hready⟩ := affineLocalRequirement hfb φ hφ hρ (hsub.trans hWa)
      refine ⟨R, ?_, ?_⟩
      · rw [hdom]
        exact ⟨ha, Metric.mem_ball_self (half_pos hρ)⟩
      · rw [hready]
        intro x hx
        have hxU := hsub hx
        obtain ⟨hball, hd⟩ := hs x hx
        refine ⟨hWb x hxU, hball, ?_⟩
        rw [← horizontalDerivative_open_restriction _ S hW hxU.2]
        exact hd
    · have hJ : affineJet f U u ≠ 0 := by
        intro h
        exact ht ((tangency_iff_affineJet_zero hH a b hfb hW hWa hWb z ha huW).mpr h)
      have hJcont := (affineJet_contDiffOn hU (contDiffOn_infty.mp hP.snd 2)).continuousOn
      have he := hJcont u huU (isOpen_compl_singleton.mem_nhds hJ)
      obtain ⟨ρ, hρ, hsub, hs⟩ := closedBall_in_relative_event hW huW he
      let C := S ∩ Metric.closedBall u ρ
      let D := {w : N × Time | w.1 ∈ a.chart.source ∧ isotopyCoordinates a w ∈ Metric.ball u ρ}
      let good := chartRegularOn a b C
      have hstable : ParameterStable (d := d) good := by
        intro V G p hV hp hG h
        exact chartRegularOn_parameterStable a b (timeSlab_closedBall_compact u ρ)
          (hsub.trans hWa) hV hp hG h
      let R := unchangedLocalRequirement (K := K) D (chartNeighborhood_open a Metric.isOpen_ball)
        good (by exact @hstable) (by
          intro G hG hg w hw hwT
          have hwC : isotopyCoordinates a w ∈ C :=
            ⟨⟨mem_univ _, w.2.2⟩, Metric.ball_subset_closedBall hw.2⟩
          exact chartRegularOn_isRegularTangency hG a b hfb hg hw.1 hwC hwT)
      refine ⟨R, ⟨ha, Metric.mem_ball_self hρ⟩, fun x hx => hWb x (hsub hx), ?_⟩
      dsimp only
      intro x hx hxJ
      exact False.elim (hs x hx ((affineJet_open_restriction f S hW (hsub hx).2).trans hxJ))
  · let W : Set (AmbientCoordinates d) := a.chart.target ×ˢ univ
    have hW : IsOpen W := a.chart.open_target.prod isOpen_univ
    have huW : u ∈ W := ⟨a.chart.map_source ha, mem_univ _⟩
    have hWa : S ∩ W ⊆ a.chart.target ×ˢ Icc 0 1 := fun _ h => ⟨h.2.1, h.1.2⟩
    have hQ := (chartIsotopy_contMDiffOn hH a hWa).continuousOn
    have hnot : Q H u ∉ K := by rwa [hQu]
    have he : ∀ᶠ x in nhdsWithin u (S ∩ W), Q H x ∉ K :=
      hQ u ⟨hu, huW⟩ (hK.1.isOpen_compl.mem_nhds hnot)
    obtain ⟨ρ, hρ, hsub, hs⟩ := closedBall_in_relative_event hW huW he
    let C := S ∩ Metric.closedBall u ρ
    let D := {w : N × Time | w.1 ∈ a.chart.source ∧ isotopyCoordinates a w ∈ Metric.ball u ρ}
    let good := fun G => ∀ x ∈ C, Q G x ∉ K
    have hstable : ParameterStable (d := d) good := by
      intro V G p hV hp hG h
      exact chartAvoids_parameterStable a hK.1 (timeSlab_closedBall_compact u ρ)
        (hsub.trans hWa) hV hp hG h
    let R := unchangedLocalRequirement (K := K) D (chartNeighborhood_open a Metric.isOpen_ball)
      good (by exact @hstable) (by
        intro G _ hg w hw hwT
        have hwC : isotopyCoordinates a w ∈ C :=
          ⟨⟨mem_univ _, w.2.2⟩, Metric.ball_subset_closedBall hw.2⟩
        have hn := hg (isotopyCoordinates a w) hwC
        exact False.elim (hn ((hQe G w hw.1).symm ▸ hwT.1)))
    exact ⟨R, ⟨ha, Metric.mem_ball_self hρ⟩, hs⟩

private theorem regularize_isotopy {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [CompactSpace N] [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {K : Set M} (hK : ClosedHypersurface (d := d) K)
    {H : N × Time → M} (hH : SmoothIsotopy (d := d) H)
    (keep : (N × Time → M) → Prop) (hkeep : ParameterStable (d := d) keep)
    (hkeepH : keep H) :
    ∃ G, SmoothIsotopy (d := d) G ∧ keep G ∧
      ∀ z, Tangency (d := d) K G z → IsRegularTangency (d := d) K G z := by
  classical
  choose cover hcover hready using localRegularizationRequirement_exists hK hH
  exact regularize_from_local_requirements hH cover hcover hready keep (@hkeep) hkeepH


private theorem parameterized_local_injOn {A E : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J : A × E → E} {p : A} {x : E}
    (hJ : ContDiffAt ℝ 1 J (p, x))
    (hI : Function.Injective (fun v : E => fderiv ℝ J (p, x) (0, v))) :
    ∃ V : Set A, ∃ W : Set E, IsOpen V ∧ IsOpen W ∧ p ∈ V ∧ x ∈ W ∧
      ∀ q ∈ V, Set.InjOn (fun y => J (q, y)) W := by
  let B := fderiv ℝ J (p, x)
  let L := (ContinuousLinearMap.fst ℝ A E).prod B
  let P := fun w : A × E => (w.1, J w)
  have hL : Function.Injective L := by
    rintro ⟨a, u⟩ ⟨b, v⟩ heq
    have hab : a = b := congrArg Prod.fst heq
    subst b
    have he : B (a, u) = B (a, v) := congrArg Prod.snd heq
    have hzero : B (0, u - v) = 0 := by
      have hh : ((0, u - v) : A × E) = (a, u) - (a, v) := by ext <;> simp
      rw [hh, map_sub, he, sub_self]
    have hzero' : B (0, u - v) = B (0, 0) := by
      rw [show ((0, 0) : A × E) = 0 from rfl, map_zero]
      exact hzero
    exact Prod.ext rfl (sub_eq_zero.mp (hI hzero'))
  have hdet : L.det ≠ 0 := by
    change L.toLinearMap.det ≠ 0
    rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff]
    exact LinearMap.ker_eq_bot_of_injective hL
  let e := L.toContinuousLinearEquivOfDetNeZero hdet
  have hP : ContDiffAt ℝ 1 P (p, x) := contDiff_fst.contDiffAt.prodMk hJ
  have hDP : HasFDerivAt P L (p, x) := (ContinuousLinearMap.fst ℝ A E).hasFDerivAt.prodMk
    (hJ.differentiableAt (by norm_num)).hasFDerivAt
  have hDs : HasStrictFDerivAt P e.toContinuousLinearMap (p, x) := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero, ← hDP.fderiv]
    exact hP.hasStrictFDerivAt (by norm_num)
  let c := hDs.toOpenPartialHomeomorph P
  have hc : c.source ∈ nhds (p, x) := c.open_source.mem_nhds hDs.mem_toOpenPartialHomeomorph_source
  obtain ⟨V₀, hV₀, W₀, hW₀, hs⟩ := mem_nhds_prod_iff.mp hc
  obtain ⟨V, hVV, hV, hp⟩ := mem_nhds_iff.mp hV₀
  obtain ⟨W, hWW, hW, hx⟩ := mem_nhds_iff.mp hW₀
  refine ⟨V, W, hV, hW, hp, hx, ?_⟩
  intro q hq y hy z hz hyz
  have heq : c (q, y) = c (q, z) := Prod.ext rfl hyz
  exact congrArg Prod.snd (c.injOn (hs ⟨hVV hq, hWW hy⟩) (hs ⟨hVV hq, hWW hz⟩) heq)

private theorem affineJet_zero_locally_unique_in_family {d : ℕ}
    {V U : Set (AmbientCoordinates d)} {p x : AmbientCoordinates d}
    (hV : IsOpen V) (hp : p ∈ V) (hU : UniqueDiffOn ℝ U) (hx : U ∈ nhds x)
    {f : AmbientCoordinates d × AmbientCoordinates d → ℝ}
    (hf : ContDiffOn ℝ 2 f (V ×ˢ U))
    (hdet : (fderivWithin ℝ (affineJet (fun y => f (p, y)) U) U x).det ≠ 0) :
    ∃ V' W : Set (AmbientCoordinates d), IsOpen V' ∧ IsOpen W ∧ p ∈ V' ∧ x ∈ W ∧
      ∀ q ∈ V', Set.InjOn (affineJet (fun y => f (q, y)) U) W := by
  let J := fun w : AmbientCoordinates d × AmbientCoordinates d =>
    affineJet (fun y => f (w.1, y)) U w.2
  have hJ := affineJet_family_contDiffOn hV hU hf
  have hpU : (p, x) ∈ V ×ˢ U := ⟨hp, mem_of_mem_nhds hx⟩
  have hmem : V ×ˢ U ∈ nhds (p, x) := prod_mem_nhds (hV.mem_nhds hp) hx
  have hJat : ContDiffAt ℝ 1 J (p, x) := hJ.contDiffAt hmem
  have heq := fderivWithin_family hp (hU x hpU.2)
    ((hJ (p, x) hpU).differentiableWithinAt (by norm_num))
  rw [fderivWithin_of_mem_nhds hmem] at heq
  let L := fderivWithin ℝ (affineJet (fun y => f (p, y)) U) U x
  let e := L.toContinuousLinearEquivOfDetNeZero hdet
  have hI : Function.Injective (fun v : AmbientCoordinates d => fderiv ℝ J (p, x) (0, v)) := by
    intro u v h
    apply e.injective
    change L u = L v
    change fderivWithin ℝ (affineJet (fun y => f (p, y)) U) U x u =
      fderivWithin ℝ (affineJet (fun y => f (p, y)) U) U x v
    rw [heq]
    exact h
  exact parameterized_local_injOn hJat hI

private noncomputable def coordinateGradient {d : ℕ} (f : Coordinates d → ℝ) :
    Coordinates d → Coordinates d :=
  fun x i => fderiv ℝ f x (Pi.single i 1)

private theorem graph_gradient_nonDegenerate {d : ℕ} {f : AmbientCoordinates d → ℝ}
    {τ : Coordinates d → ℝ} {z : AmbientCoordinates d}
    (hf : ContDiffAt ℝ 2 f z) (hτ : ContDiffAt ℝ 2 τ z.1)
    (hfd : ∀ᶠ u in nhds z, DifferentiableAt ℝ f u)
    (hτd : ∀ᶠ p in nhds z.1, DifferentiableAt ℝ τ p)
    (hτz : τ z.1 = z.2) (hτcrit : fderiv ℝ τ z.1 = 0)
    (hlevel : (fun p => f (p, τ p)) =ᶠ[nhds z.1] (fun _ => 0))
    (hinj : Function.Injective (fun v : Coordinates d =>
      fderiv ℝ (spatialGradient f univ) z (v, 0))) :
    Function.Injective (fderiv ℝ (coordinateGradient τ) z.1) := by
  let p := z.1
  let g : Coordinates d → AmbientCoordinates d := fun w => (w, τ w)
  let I : Coordinates d →L[ℝ] AmbientCoordinates d := (ContinuousLinearMap.id ℝ _).prod 0
  have hgz : g p = z := Prod.ext rfl hτz
  have hg : ContDiffAt ℝ 2 g p := contDiff_id.contDiffAt.prodMk hτ
  have hg' : HasFDerivAt g I p := by
    have h := (hasFDerivAt_id p).prodMk (hτ.differentiableAt (by norm_num)).hasFDerivAt
    rw [hτcrit] at h
    exact h
  let D := fun u : AmbientCoordinates d => fderiv ℝ f u
  let c : Coordinates d → ℝ := fun w => -D (g w) (0, 1)
  let S := spatialGradient f univ
  let T := coordinateGradient τ
  have hTzero : T p = 0 := by funext i; simp [T, coordinateGradient, p, hτcrit]
  have heq : S ∘ g =ᶠ[nhds p] fun w => c w • T w := by
    have hgT : Tendsto g (nhds p) (nhds z) := hgz ▸ hg.continuousAt
    filter_upwards [hgT.eventually hfd, hτd, eventually_eventually_nhds.mpr hlevel] with w hw hgτ hh
    have hgD := (hasFDerivAt_id w).prodMk hgτ.hasFDerivAt
    have hleft := hw.hasFDerivAt.comp w hgD
    have hhEq : (fun x => f (x, τ x)) =ᶠ[nhds w] (fun _ => 0) := hh
    have hright : fderiv ℝ (fun x => f (x, τ x)) w = 0 :=
      hhEq.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
    have he := hleft.fderiv.symm.trans hright
    funext i
    let v : Coordinates d := Pi.single i 1
    have hh := DFunLike.congr_fun he v
    change D (g w) (v, fderiv ℝ τ w v) = 0 at hh
    have hvec : ((v, fderiv ℝ τ w v) : AmbientCoordinates d) =
        (v, 0) + (fderiv ℝ τ w v) • (0, 1) := by ext <;> simp
    rw [hvec, map_add, map_smul, smul_eq_mul, add_eq_zero_iff_eq_neg] at hh
    change fderivWithin ℝ f univ (g w) (v, 0) = -D (g w) (0, 1) * fderiv ℝ τ w v
    rw [fderivWithin_univ]
    change D (g w) (v, 0) = _
    rw [hh]
    ring
  have hD : ContDiffAt ℝ 1 D z := hf.fderiv_right (by norm_num)
  have hS : ContDiffAt ℝ 1 S z := by
    apply contDiffAt_pi.mpr
    intro i
    simpa only [S, spatialGradient, fderivWithin_univ] using
      hD.clm_apply (g := fun _ => (Pi.single i 1, 0)) contDiffAt_const
  have hT : ContDiffAt ℝ 1 T p := by
    apply contDiffAt_pi.mpr
    intro i
    exact (hτ.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hc : ContDiffAt ℝ 1 c p := by
    have hg₁ : ContDiffAt ℝ 1 g p := hg.of_le (by norm_num)
    have hD' : ContDiffAt ℝ 1 D (g p) := by rwa [hgz]
    exact ((hD'.comp p hg₁).clm_apply contDiffAt_const).neg
  have hS' : HasFDerivAt S (fderiv ℝ S z) (g p) := by
    rw [hgz]
    exact (hS.differentiableAt (by norm_num)).hasFDerivAt
  have hLeft := (hS'.comp p hg').fderiv
  have hRight := ((hc.differentiableAt (by norm_num)).hasFDerivAt.smul
    (hT.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  rw [hTzero, ContinuousLinearMap.smulRight_zero, add_zero] at hRight
  have hDeriv := hLeft.symm.trans (heq.fderiv_eq.trans hRight)
  intro v w hvw
  apply hinj
  change ((fderiv ℝ S z).comp I) v = ((fderiv ℝ S z).comp I) w
  rw [hDeriv]
  exact congrArg (fun u : Coordinates d => c p • u) hvw


private theorem local_smooth_coordinates {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {U : Set E} {x : E} (hU : IsOpen U) (hx : x ∈ U)
    (hF : ContDiffOn ℝ ∞ F U) (hdet : (fderiv ℝ F x).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph E E,
      x ∈ e.source ∧ e.source ⊆ U ∧ (∀ y, e y = F y) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let L (y : E) := fderiv ℝ F y
  let V := U ∩ L ⁻¹' {A : E →L[ℝ] E | A.det ≠ 0}
  have hL : ContinuousOn L U :=
    hF.continuousOn_fderiv_of_isOpen hU (by simp)
  have hV : IsOpen V :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn hL).isOpen_inter_preimage hU
      isOpen_compl_singleton
  let l := (L x).toContinuousLinearEquivOfDetNeZero hdet
  have hFx := hF.contDiffAt (hU.mem_nhds hx)
  have hD : HasStrictFDerivAt F l.toContinuousLinearMap x := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hFx.hasStrictFDerivAt (by simp)
  let e₀ := hD.toOpenPartialHomeomorph F
  let e := e₀.restrOpen V hV
  have hsource : e.source = e₀.source ∩ V := e₀.restrOpen_source V hV
  have hxs : x ∈ e.source := by
    rw [hsource]
    exact ⟨hD.mem_toOpenPartialHomeomorph_source, hx, hdet⟩
  have hsub : e.source ⊆ U := by
    rw [hsource]
    exact fun _ hy => hy.2.1
  have he : ∀ y, e y = F y := fun _ => rfl
  refine ⟨e, hxs, hsub, he, (hF.mono hsub).congr (fun y _ => he y), ?_⟩
  intro w hw
  let y := e.symm w
  have hy : y ∈ e.source := e.map_target hw
  have hyV : y ∈ V := (show y ∈ e₀.source ∩ V by rwa [← hsource]).2
  let m := (L y).toContinuousLinearEquivOfDetNeZero hyV.2
  have hFy : ContDiffAt ℝ ∞ e y := hF.contDiffAt (hU.mem_nhds hyV.1)
  have hDy : HasFDerivAt e m.toContinuousLinearMap y := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hFy.differentiableAt (by simp)).hasFDerivAt
  exact (e.contDiffAt_symm hw hDy hFy).contDiffWithinAt


private theorem regular_affineJet_smooth_graph {d : ℕ} {f : AmbientCoordinates d → ℝ}
    {U : Set (AmbientCoordinates d)} {z : AmbientCoordinates d}
    (hU : UniqueDiffOn ℝ U) (hz : U ∈ nhds z) (hf : ContDiffOn ℝ ∞ f U)
    (hzero : affineJet f U z = 0) (hdet : (fderivWithin ℝ (affineJet f U) U z).det ≠ 0) :
    ∃ (e : OpenPartialHomeomorph (AmbientCoordinates d) (AmbientCoordinates d))
      (V : Set (Coordinates d)),
      let τ := fun p : Coordinates d => (e.symm (p, 0)).2
      z ∈ e.source ∧ e.source ⊆ U ∧
      (∀ u, e u = (u.1, f u)) ∧ z.1 ∈ V ∧ IsOpen V ∧
      (∀ p ∈ V, (p, 0) ∈ e.target) ∧ ContDiffOn ℝ ∞ τ V ∧
      τ z.1 = z.2 ∧ fderiv ℝ τ z.1 = 0 ∧
      Function.Injective (fderiv ℝ (coordinateGradient τ) z.1) := by
  have hzU : z ∈ U := mem_of_mem_nhds hz
  have hf2 := contDiffOn_infty.mp hf 2
  have hgrad := (spatialGradient_contDiffOn hU hf2).differentiableOn (by simp) z hzU
  have hgzero : spatialGradient f U z = 0 := congrArg Prod.fst hzero
  have h0 : f z = 0 := by
    simpa [affineJet, hgzero, spatialPairing] using congrArg Prod.snd hzero
  obtain ⟨ht, hess⟩ := regular_height_derivatives
    (hf2.differentiableOn (by simp) z hzU) hgrad (hU z hzU) hgzero hdet
  rw [fderivWithin_of_mem_nhds hz] at ht
  have hhor : ∀ x : Coordinates d, fderiv ℝ f z (x, 0) = 0 := by
    rw [← fderivWithin_of_mem_nhds hz]
    intro x
    simpa using height_time_derivative_apply hgzero (x, 0)
  obtain ⟨W, hWU, hW, hzW⟩ := mem_nhds_iff.mp hz
  let F (u : AmbientCoordinates d) := (u.1, f u)
  let A := (ContinuousLinearMap.fst ℝ (Coordinates d) ℝ).prod (fderiv ℝ f z)
  have hA : A.det ≠ 0 := track_det_ne_zero A hhor (by
    intro u v huv
    exact congrArg Prod.fst huv) ht
  have hF : ContDiffOn ℝ ∞ F W := contDiff_fst.contDiffOn.prodMk (hf.mono hWU)
  have hfd : HasFDerivAt F A z :=
    (ContinuousLinearMap.fst ℝ (Coordinates d) ℝ).hasFDerivAt.prodMk
      ((hf.contDiffAt hz).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨e, hze, heW, he, _, hInv⟩ :=
    local_smooth_coordinates hW hzW hF (hfd.fderiv.symm ▸ hA)
  let k (p : Coordinates d) : AmbientCoordinates d := (p, 0)
  let V := k ⁻¹' e.target
  have hk : ContDiff ℝ ∞ k := contDiff_id.prodMk contDiff_const
  have hV : IsOpen V := e.open_target.preimage hk.continuous
  have hez : e z = k z.1 := by rw [he]; exact Prod.ext rfl h0
  have hpV : z.1 ∈ V := by
    change k z.1 ∈ e.target
    rw [← hez]
    exact e.map_source hze
  let τ (p : Coordinates d) := (e.symm (k p)).2
  have hτ : ContDiffOn ℝ ∞ τ V :=
    (hInv.comp hk.contDiffOn (fun _ hp => hp)).snd
  obtain ⟨hτp, hτz, hτcrit⟩ :=
    level_graph_critical (hf.contDiffAt hz) hhor ht h0 e hze he
      (hInv.contDiffAt (e.open_target.mem_nhds hpV))
  have hlevel : (fun p => f (p, τ p)) =ᶠ[nhds z.1] (fun _ => 0) := by
    filter_upwards [hV.mem_nhds hpV] with p hp
    have hr := e.right_inv (show k p ∈ e.target from hp)
    have hval : F (e.symm (k p)) = k p := (he _).symm.trans hr
    have hpair : (p, τ p) = e.symm (k p) :=
      Prod.ext (congrArg Prod.fst hval).symm rfl
    exact (congrArg f hpair).trans (congrArg Prod.snd hval)
  have hs : spatialGradient f U =ᶠ[nhds z] spatialGradient f univ := by
    filter_upwards [eventually_eventually_nhds.mpr hz] with y hy
    have hn : U ∈ nhds y := hy
    funext i
    simp only [spatialGradient, fderivWithin_univ, fderivWithin_of_mem_nhds hn]
  rw [fderivWithin_of_mem_nhds hz, hs.fderiv_eq] at hess
  have hfz : ContDiffAt ℝ 2 f z := hf2.contDiffAt hz
  have hτ2 : ContDiffAt ℝ 2 τ z.1 := contDiffAt_infty.mp hτp 2
  have hfn : ∀ᶠ y in nhds z, DifferentiableAt ℝ f y :=
    (hfz.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
  have hτn : ∀ᶠ p in nhds z.1, DifferentiableAt ℝ τ p :=
    (hτ2.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
  exact ⟨e, V, hze, heW.trans hWU, he, hpV, hV, fun _ hp => hp, hτ, hτz, hτcrit,
    graph_gradient_nonDegenerate hfz hτ2 hfn hτn hτz hτcrit hlevel hess⟩


private theorem regular_chartTrack_local_coordinates {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {G : N × Time → M} (hG : SmoothIsotopy (d := d) G)
    (a : SmoothChart (X := N) (E := Coordinates d))
    (b : SmoothChart (X := M) (E := AmbientCoordinates d))
    {W : Set (AmbientCoordinates d)} (hW : IsOpen W)
    (hUa : timeSlab d ∩ W ⊆ a.chart.target ×ˢ Icc 0 1)
    (hUb : ∀ x ∈ timeSlab d ∩ W, G (a.chart.symm x.1, clampTime x.2) ∈ b.chart.source)
    {z : AmbientCoordinates d} (hzW : z ∈ W) (hz : z.2 ∈ Ioo 0 1)
    (hzero : affineJet
      (fun x : AmbientCoordinates d => (b.chart (G (a.chart.symm x.1, clampTime x.2))).2)
      (timeSlab d ∩ W) z = 0)
    (hdet : (fderivWithin ℝ (affineJet
      (fun x : AmbientCoordinates d => (b.chart (G (a.chart.symm x.1, clampTime x.2))).2)
      (timeSlab d ∩ W)) (timeSlab d ∩ W) z).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph (AmbientCoordinates d) (AmbientCoordinates d),
      z ∈ e.source ∧ e.source ⊆ timeSlab d ∩ W ∧
      (∀ x, e x = b.chart (G (a.chart.symm x.1, clampTime x.2))) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let U := timeSlab d ∩ W
  let V := ((univ : Set (Coordinates d)) ×ˢ Ioo (0 : ℝ) 1) ∩ W
  let P (x : AmbientCoordinates d) := b.chart (G (a.chart.symm x.1, clampTime x.2))
  let f := fun x => (P x).2
  let D := fderivWithin ℝ P U z
  let I : Coordinates d →L[ℝ] AmbientCoordinates d := (ContinuousLinearMap.id ℝ _).prod 0
  have hV : IsOpen V := (isOpen_univ.prod isOpen_Ioo).inter hW
  have hzV : z ∈ V := ⟨⟨mem_univ _, hz⟩, hzW⟩
  have hVU : V ⊆ U := fun _ h => ⟨⟨h.1.1, h.1.2.1.le, h.1.2.2.le⟩, h.2⟩
  have hzU := hVU hzV
  have hzNh := Filter.mem_of_superset (hV.mem_nhds hzV) hVU
  have hU : UniqueDiffOn ℝ U := (uniqueDiffOn_timeSlab d).inter hW
  have hP : ContDiffOn ℝ ∞ P U :=
    (b.smoothToFun.comp (chartIsotopy_contMDiffOn hG a hUa) hUb).contDiffOn
  have hP' := (hP.differentiableOn (by simp) z hzU).hasFDerivWithinAt
  have hs : fderivWithin ℝ f U z =
      (ContinuousLinearMap.snd ℝ (Coordinates d) ℝ).comp D :=
    hP'.snd.fderivWithin (hU z hzU)
  have hgrad := (spatialGradient_contDiffOn hU (contDiffOn_infty.mp hP.snd 2)).differentiableOn
    (by simp) z hzU
  have hzero' : spatialGradient f U z = 0 := congrArg Prod.fst hzero
  obtain ⟨htime, _⟩ := regular_height_derivatives (hP'.snd.differentiableWithinAt)
    hgrad (hU z hzU) hzero' hdet
  rw [hs] at htime
  have hhor (v : Coordinates d) : (D (v, 0)).2 = 0 := by
    have hh := height_time_derivative_apply hzero' (v, 0)
    rw [hs] at hh
    change (D (v, 0)).2 = (0 : ℝ) * (D (0, 1)).2 at hh
    simpa only [zero_mul] using hh
  have hDI : Function.Injective (D.comp I) := by
    obtain ⟨h, hh⟩ := chartTrack_slice_derivative hG a b hW hUa hUb hzU
    rwa [h] at hh
  have hd₀ : D.det ≠ 0 := track_det_ne_zero D hhor hDI htime
  have hd : (fderiv ℝ P z).det ≠ 0 := by
    rwa [← fderivWithin_of_mem_nhds hzNh]
  obtain ⟨e, hze, heV, he, h₁, h₂⟩ := local_smooth_coordinates hV hzV (hP.mono hVU) hd
  exact ⟨e, hze, heV.trans hVU, he, h₁, h₂⟩


private theorem regularTangency_atMostOne_eventually {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {K : Set M} {V : Set (AmbientCoordinates d)} (hV : IsOpen V)
    {G : AmbientCoordinates d → N × Time → M} (hG : SmoothParameterFamily V G)
    {p : AmbientCoordinates d} (hp : p ∈ V)
    (hsmooth : ∀ᶠ q in nhds p, SmoothIsotopy (d := d) (G q))
    {z : N × Time} (hreg : IsRegularTangency (d := d) K (G p) z) :
    ∃ D : Set (N × Time), IsOpen D ∧ z ∈ D ∧
      ∀ᶠ q in nhds p, (D ∩ {w | Tangency (d := d) K (G q) w}).Subsingleton := by
  obtain ⟨ht, a, b, W, ha, hfb, hW, hzW, hWa, hWb, hd⟩ := hreg
  let u := isotopyCoordinates a z
  let S := timeSlab d
  have huS : u ∈ S := ⟨mem_univ _, z.2.2⟩
  obtain ⟨V', W', hV', hp', hW', hCu, htarget, hP⟩ :=
    chartFamily_targets hV hG hp a b (C := {u}) isCompact_singleton
      (fun x hx => by
        obtain rfl : x = u := hx
        exact hWa ⟨huS, hzW⟩)
      (fun x hx => by
        obtain rfl : x = u := hx
        exact hWb u ⟨huS, hzW⟩)
  have huW' : u ∈ W' := (hCu (mem_singleton u)).2
  let B := W ∩ W'
  let U := S ∩ B
  let f (w : AmbientCoordinates d × AmbientCoordinates d) :=
    (b.chart (G w.1 (a.chart.symm w.2.1, clampTime w.2.2))).2
  have hB : IsOpen B := hW.inter hW'
  have huB : u ∈ B := ⟨hzW, huW'⟩
  have hUa : U ⊆ a.chart.target ×ˢ Icc 0 1 := fun _ hx => hWa ⟨hx.1, hx.2.1⟩
  have hf : ContDiffOn ℝ 2 f (V' ×ˢ U) :=
    (contDiffOn_infty.mp hP.snd 2).mono (fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.2⟩)
  have huNh : U ∈ nhds u := by
    have hS : S ∈ nhds u := Filter.mem_of_superset
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds (show u ∈ univ ×ˢ Ioo (0 : ℝ) 1 from
        ⟨mem_univ _, ht⟩)) (fun _ hx => ⟨hx.1, hx.2.1.le, hx.2.2.le⟩)
    exact inter_mem hS (hB.mem_nhds huB)
  have hd' : (fderivWithin ℝ (affineJet (fun y => f (p, y)) U) U u).det ≠ 0 := by
    have he : U = (S ∩ W) ∩ W' := (inter_assoc _ _ _).symm
    have hu' : u ∈ (S ∩ W) ∩ W' := ⟨⟨huS, hzW⟩, huW'⟩
    rw [he, affineJet_derivative_open_restriction _ _ hW' hu']
    exact hd
  obtain ⟨V₁, W₁, hV₁, hW₁, hp₁, hu₁, hi⟩ :=
    affineJet_zero_locally_unique_in_family hV' hp' ((uniqueDiffOn_timeSlab d).inter hB) huNh hf hd'
  let D := {w : N × Time | w.1 ∈ a.chart.source ∧ isotopyCoordinates a w ∈ B ∩ W₁}
  refine ⟨D, chartNeighborhood_open a (hB.inter hW₁), ⟨ha, huB, hu₁⟩, ?_⟩
  filter_upwards [hV'.mem_nhds hp', hV₁.mem_nhds hp₁, hsmooth] with q hq hq₁ hqG
  intro x hx y hy
  have htarget' : ∀ w ∈ U, G q (a.chart.symm w.1, clampTime w.2) ∈ b.chart.source :=
    fun w hw => htarget q hq w ⟨hw.1, hw.2.2⟩
  have hxJ := (tangency_iff_affineJet_zero hqG a b hfb hB hUa htarget'
    x hx.1.1 hx.1.2.1).mp hx.2
  have hyJ := (tangency_iff_affineJet_zero hqG a b hfb hB hUa htarget'
    y hy.1.1 hy.1.2.1).mp hy.2
  have hxy := hi q hq₁ hx.1.2.2 hy.1.2.2 (hxJ.trans hyJ.symm)
  exact Prod.ext (a.chart.injOn hx.1.1 hy.1.1 (congrArg Prod.fst hxy))
    (Subtype.ext (congrArg Prod.snd hxy))

private theorem eventually_parameter_product {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] {V : Set A} {U : Set X}
    {p : A} {x : X} {P : A × X → Prop}
    (h : ∀ᶠ w in nhdsWithin (p, x) (V ×ˢ U), P w) :
    ∃ (V' : Set A) (W : Set X), IsOpen V' ∧ IsOpen W ∧ p ∈ V' ∧ x ∈ W ∧
      ∀ q ∈ V', ∀ y ∈ W, q ∈ V → y ∈ U → P (q, y) := by
  obtain ⟨B, hB, hBP⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  obtain ⟨A₀, hA₀, X₀, hX₀, hbox⟩ := mem_nhds_prod_iff.mp hB
  obtain ⟨A₁, hA₁, hAo, hp⟩ := mem_nhds_iff.mp hA₀
  obtain ⟨X₁, hX₁, hXo, hx⟩ := mem_nhds_iff.mp hX₀
  exact ⟨A₁, X₁, hAo, hXo, hp, hx, fun q hq y hy hqV hyU =>
    hBP ⟨hbox ⟨hA₁ hq, hX₁ hy⟩, hqV, hyU⟩⟩

private theorem tangency_free_locally_eventually {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {K : Set M} (hK : ClosedHypersurface (d := d) K)
    {V : Set (AmbientCoordinates d)} (hV : IsOpen V)
    {G : AmbientCoordinates d → N × Time → M} (hG : SmoothParameterFamily V G)
    {p : AmbientCoordinates d} (hp : p ∈ V) (hpG : SmoothIsotopy (d := d) (G p))
    (hsmooth : ∀ᶠ q in nhds p, SmoothIsotopy (d := d) (G q))
    {z : N × Time} (hz : ¬ Tangency (d := d) K (G p) z) :
    ∃ D : Set (N × Time), IsOpen D ∧ z ∈ D ∧
      ∀ᶠ q in nhds p, ∀ w ∈ D, ¬ Tangency (d := d) K (G q) w := by
  let a : SmoothChart (X := N) (E := Coordinates d) :=
    ⟨chartAt (Coordinates d) z.1, contMDiffOn_chart, contMDiffOn_chart_symm⟩
  have ha : z.1 ∈ a.chart.source := mem_chart_source _ _
  let u := isotopyCoordinates a z
  let S := timeSlab d
  let W₀ : Set (AmbientCoordinates d) := a.chart.target ×ˢ univ
  have hW₀ : IsOpen W₀ := a.chart.open_target.prod isOpen_univ
  let Q (w : AmbientCoordinates d × AmbientCoordinates d) :=
    G w.1 (a.chart.symm w.2.1, clampTime w.2.2)
  have hQu (q : AmbientCoordinates d) (w : N × Time) (hw : w.1 ∈ a.chart.source) :
      Q (q, isotopyCoordinates a w) = G q w := by
    simp [Q, isotopyCoordinates, a.chart.left_inv hw, clampTime_coe]
  have huS : u ∈ S := ⟨mem_univ _, z.2.2⟩
  have huW₀ : u ∈ W₀ := ⟨a.chart.map_source ha, mem_univ _⟩
  by_cases hzK : G p z ∈ K
  · obtain ⟨b, hb, hfb⟩ := hK.2 _ hzK
    obtain ⟨V', W', hV', hp', hW', hCu, htarget, hP⟩ :=
      chartFamily_targets hV hG hp a b (C := {u}) isCompact_singleton
        (fun x hx => by obtain rfl : x = u := hx; exact ⟨huW₀.1, huS.2⟩)
        (fun x hx => by
          obtain rfl : x = u := hx
          change Q (p, u) ∈ b.chart.source
          rwa [hQu p z ha])
    let B := W₀ ∩ W'
    let U := S ∩ B
    let f (w : AmbientCoordinates d × AmbientCoordinates d) := (b.chart (Q w)).2
    have hB : IsOpen B := hW₀.inter hW'
    have huB : u ∈ B := ⟨huW₀, (hCu (mem_singleton u)).2⟩
    have hUa : U ⊆ a.chart.target ×ˢ Icc 0 1 := fun _ hx => ⟨hx.2.1.1, hx.1.2⟩
    have hUb (q : AmbientCoordinates d) (hq : q ∈ V') :
        ∀ y ∈ U, Q (q, y) ∈ b.chart.source :=
      fun y hy => htarget q hq y ⟨hy.1, hy.2.2⟩
    have hf : ContDiffOn ℝ 2 f (V' ×ˢ U) :=
      (contDiffOn_infty.mp hP.snd 2).mono (fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.2⟩)
    let J (w : AmbientCoordinates d × AmbientCoordinates d) :=
      affineJet (fun y => f (w.1, y)) U w.2
    have hJ : ContinuousOn J (V' ×ˢ U) :=
      (affineJet_family_contDiffOn hV' ((uniqueDiffOn_timeSlab d).inter hB) hf).continuousOn
    have hzero : J (p, u) ≠ 0 := fun he =>
      hz ((tangency_iff_affineJet_zero hpG a b hfb hB hUa (hUb p hp') z ha huB).mpr he)
    have hn : ∀ᶠ w in nhdsWithin (p, u) (V' ×ˢ U), J w ≠ 0 :=
      hJ _ ⟨hp', huS, huB⟩ (isOpen_compl_singleton.mem_nhds hzero)
    obtain ⟨V₁, W₁, hV₁, hW₁, hp₁, hu₁, hbox⟩ := eventually_parameter_product hn
    let D := {w : N × Time | w.1 ∈ a.chart.source ∧ isotopyCoordinates a w ∈ B ∩ W₁}
    refine ⟨D, chartNeighborhood_open a (hB.inter hW₁), ⟨ha, huB, hu₁⟩, ?_⟩
    filter_upwards [hV'.mem_nhds hp', hV₁.mem_nhds hp₁, hsmooth] with q hq hq₁ hqG w hw ht
    exact hbox q hq₁ _ hw.2.2 hq ⟨⟨mem_univ _, w.2.2⟩, hw.2.1⟩
      ((tangency_iff_affineJet_zero hqG a b hfb hB hUa (hUb q hq) w hw.1 hw.2.1).mp ht)
  · have hn : ∀ᶠ w in nhdsWithin (p, u) (V ×ˢ (S ∩ W₀)), Q w ∉ K :=
      (chartFamily_source hG a).continuousOn (p, u) ⟨hp, huS, huW₀⟩
        (hK.1.isOpen_compl.mem_nhds (show Q (p, u) ∉ K by rwa [hQu p z ha]))
    obtain ⟨V₁, W₁, hV₁, hW₁, hp₁, hu₁, hbox⟩ := eventually_parameter_product hn
    let D := {w : N × Time | w.1 ∈ a.chart.source ∧ isotopyCoordinates a w ∈ W₁}
    refine ⟨D, chartNeighborhood_open a hW₁, ⟨ha, hu₁⟩, ?_⟩
    filter_upwards [hV.mem_nhds hp, hV₁.mem_nhds hp₁] with q hq hq₁ w hw ht
    have hwU : isotopyCoordinates a w ∈ S ∩ W₀ :=
      ⟨⟨mem_univ _, w.2.2⟩, a.chart.map_source hw.1, mem_univ _⟩
    exact hbox q hq₁ _ hw.2 hq hwU ((hQu q w hw.1).symm ▸ ht.1)


private theorem regularTangency_locally_regular_eventually {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {K : Set M} {V : Set (AmbientCoordinates d)} (hV : IsOpen V)
    {G : AmbientCoordinates d → N × Time → M} (hG : SmoothParameterFamily V G)
    {p : AmbientCoordinates d} (hp : p ∈ V) (hpG : SmoothIsotopy (d := d) (G p))
    (hsmooth : ∀ᶠ q in nhds p, SmoothIsotopy (d := d) (G q))
    {z : N × Time} (hreg : IsRegularTangency (d := d) K (G p) z) :
    ∃ D : Set (N × Time), IsOpen D ∧ z ∈ D ∧
      ∀ᶠ q in nhds p, ∀ w ∈ D, Tangency (d := d) K (G q) w →
        IsRegularTangency (d := d) K (G q) w := by
  obtain ⟨ht, a, b, W, ha, hb, hW, huW, hWa, hWb, hd⟩ := hreg
  let u := isotopyCoordinates a z
  let U := timeSlab d ∩ W
  let f (x : AmbientCoordinates d) := (b.chart (G p (a.chart.symm x.1, clampTime x.2))).2
  have hu : u ∈ U := ⟨⟨mem_univ _, z.2.2⟩, huW⟩
  have hf : ContDiffOn ℝ 2 f U :=
    contDiffOn_infty.mp (chartHeight_contDiffOn hpG a b hWa hWb) 2
  have hU := (uniqueDiffOn_timeSlab d).inter hW
  have hcont : ContinuousOn (fun x => (fderivWithin ℝ (affineJet f U) U x).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((affineJet_contDiffOn hU hf).continuousOn_fderivWithin hU (by norm_num))
  have hdE : ∀ᶠ x in nhdsWithin u U,
      (fderivWithin ℝ (affineJet f U) U x).det ≠ 0 :=
    hcont u hu (isOpen_compl_singleton.mem_nhds hd)
  have htE : ∀ᶠ x : AmbientCoordinates d in nhdsWithin u U, x.2 ∈ Ioo 0 1 :=
    continuousWithinAt_snd (isOpen_Ioo.mem_nhds ht)
  have hE := hdE.and htE
  obtain ⟨ρ, hρ, hsub, hr⟩ := closedBall_in_relative_event hW huW hE
  let C := timeSlab d ∩ Metric.closedBall u ρ
  have hC : chartRegularOn a b C (G p) := by
    refine ⟨fun x hx => hWb x (hsub hx), ?_⟩
    change ∀ x ∈ C, affineJet f (timeSlab d) x = 0 → _
    intro x hx _
    rw [← affineJet_derivative_open_restriction f (timeSlab d) hW (hsub hx)]
    exact hr x hx
  have hnear := chartRegularOn_parameterStable a b (timeSlab_closedBall_compact u ρ)
    (hsub.trans hWa) hV hp hG hC
  let D := {w : N × Time | w.1 ∈ a.chart.source ∧ isotopyCoordinates a w ∈ Metric.ball u ρ}
  refine ⟨D, chartNeighborhood_open a Metric.isOpen_ball, ⟨ha, Metric.mem_ball_self hρ⟩, ?_⟩
  filter_upwards [hnear, hsmooth] with q hq hqG w hw hwT
  have hwC : isotopyCoordinates a w ∈ C :=
    ⟨⟨mem_univ _, w.2.2⟩, Metric.ball_subset_closedBall hw.2⟩
  exact chartRegularOn_isRegularTangency hqG a b hb hq hw.1 hwC hwT

private theorem tangency_congr_eventuallyEq {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    {K : Set M} {H G : N × Time → M} {w : N × Time}
    (he : H =ᶠ[nhds w] G) :
    Tangency (d := d) K H w ↔ Tangency (d := d) K G w := by
  have h0 := he.eq_of_nhds
  have h1 : ∀ b : SmoothChart (X := M) (E := AmbientCoordinates d),
      (fun x : N => (b.chart (H (x, w.2))).2) =ᶠ[nhds w.1]
        (fun x : N => (b.chart (G (x, w.2))).2) := by
    intro b
    have hct : Tendsto (fun x : N => (x, w.2)) (nhds w.1) (nhds w) :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact (hct.eventually he).mono fun x hx => congrArg (fun y => (b.chart y).2) hx
  unfold Tangency
  rw [h0]
  apply and_congr_right
  intro _
  apply exists_congr
  intro b
  rw [(h1 b).mfderiv_eq]

private theorem tangency_free_compact_eventually {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {K : Set M} (hK : ClosedHypersurface (d := d) K)
    {V : Set (AmbientCoordinates d)} (hV : IsOpen V)
    {G : AmbientCoordinates d → N × Time → M} (hG : SmoothParameterFamily V G)
    {p : AmbientCoordinates d} (hp : p ∈ V) (hpG : SmoothIsotopy (d := d) (G p))
    (hsmooth : ∀ᶠ q in nhds p, SmoothIsotopy (d := d) (G q))
    {C : Set (N × Time)} (hC : IsCompact C)
    (hfree : ∀ w ∈ C, ¬ Tangency (d := d) K (G p) w) :
    ∀ᶠ q in nhds p, ∀ w ∈ C, ¬ Tangency (d := d) K (G q) w := by
  apply compact_parameter_eventually hC (subset_univ C) (hV.mem_nhds hp)
    (P := fun z => ¬ Tangency (d := d) K (G z.1) z.2)
  intro w hw
  obtain ⟨D, hD, hwD, hE⟩ :=
    tangency_free_locally_eventually hK hV hG hp hpG hsmooth (hfree w hw)
  apply mem_nhdsWithin_of_mem_nhds
  filter_upwards [prod_mem_nhds hE (hD.mem_nhds hwD)] with z hz
  exact hz.1 z.2 hz.2


private theorem localize_regular_tangencies_eventually {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [CompactSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {K : Set M} (hK : ClosedHypersurface (d := d) K)
    {V : Set (AmbientCoordinates d)} (hV : IsOpen V)
    {G : AmbientCoordinates d → N × Time → M} (hG : SmoothParameterFamily V G)
    {p : AmbientCoordinates d} (hp : p ∈ V) (hpG : SmoothIsotopy (d := d) (G p))
    (hsmooth : ∀ᶠ q in nhds p, SmoothIsotopy (d := d) (G q))
    (hreg : ∀ z, Tangency (d := d) K (G p) z → IsRegularTangency (d := d) K (G p) z)
    (U : (N × Time) → Set (N × Time))
    (hU : ∀ z, Tangency (d := d) K (G p) z → IsOpen (U z) ∧ z ∈ U z) :
    let T := {z | Tangency (d := d) K (G p) z}
    ∃ D : T → Set (N × Time),
      (∀ z, IsOpen (D z) ∧ (z : N × Time) ∈ D z ∧ D z ⊆ U z) ∧
      ∀ᶠ q in nhds p,
        let T' := {w | Tangency (d := d) K (G q) w}
        T' ⊆ (⋃ z, D z) ∧ ∀ z, (D z ∩ T').Subsingleton := by
  let T := {z | Tangency (d := d) K (G p) z}
  letI : CompactSpace Time := isCompact_iff_compactSpace.mp isCompact_Icc
  have hT : T.Finite := tangencies_finite_of_regular hK hpG hreg
  letI : Finite T := hT.to_subtype
  choose E hE hmem huniq using fun z : T =>
    regularTangency_atMostOne_eventually hV hG hp hsmooth (hreg z z.2)
  let D (z : T) := E z ∩ U z
  have hD (z : T) : IsOpen (D z) := (hE z).inter (hU z z.2).1
  have hzD (z : T) : (z : N × Time) ∈ D z := ⟨hmem z, (hU z z.2).2⟩
  let C : Set (N × Time) := (⋃ z, D z)ᶜ
  have hC : IsCompact C := (isOpen_iUnion hD).isClosed_compl.isCompact
  have hfree : ∀ w ∈ C, ¬ Tangency (d := d) K (G p) w := by
    intro w hw ht
    exact hw (mem_iUnion.mpr ⟨⟨w, ht⟩, hzD ⟨w, ht⟩⟩)
  have hcover := tangency_free_compact_eventually hK hV hG hp hpG hsmooth hC hfree
  have hlocal := Filter.eventually_all.mpr huniq
  refine ⟨D, fun z => ⟨hD z, hzD z, inter_subset_right⟩, ?_⟩
  filter_upwards [hcover, hlocal] with q hq hqq
  refine ⟨?_, ?_⟩
  · intro w hw
    by_contra h
    exact hq w h hw
  · intro z x hx y hy
    exact hqq z ⟨hx.1.1, hx.2⟩ ⟨hy.1.1, hy.2⟩


private theorem perturb_avoiding_one_time {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {K : Set M} {H : N × Time → M} (hH : SmoothIsotopy (d := d) H)
    {z w : N × Time} (hz : Tangency (d := d) K H z)
    (hw : Tangency (d := d) K H w) (hreg : IsRegularTangency (d := d) K H z)
    (hzw : z ≠ w) (htime : z.2 = w.2) :
    ∃ D : Set (N × Time), IsOpen D ∧ z ∈ D ∧
      ∀ (keep : (N × Time → M) → Prop),
        (∀ {V : Set (AmbientCoordinates d)} {G : AmbientCoordinates d → N × Time → M}
          {p : AmbientCoordinates d}, IsOpen V → p ∈ V → SmoothParameterFamily V G →
          (∀ q ∈ V, SmoothIsotopy (d := d) (G q)) → G p = H → keep (G p) →
          ∀ᶠ q in nhds p, keep (G q)) →
        keep H →
        ∃ G, SmoothIsotopy (d := d) G ∧ keep G ∧ Tangency (d := d) K G w ∧
          ∀ x ∈ D, Tangency (d := d) K G x → x.2 ≠ w.2 := by
  obtain ⟨_, a, b, W, ha, hfb, hW, huW, hWa, hWb, _⟩ := hreg
  let u := isotopyCoordinates a z
  let S := timeSlab d
  let U := S ∩ W
  let P (x : AmbientCoordinates d) := b.chart (H (a.chart.symm x.1, clampTime x.2))
  let f (x : AmbientCoordinates d) := (P x).2
  let c := P u
  have huU : u ∈ U := ⟨⟨mem_univ _, z.2.2⟩, huW⟩
  have hPz : c = b.chart (H z) := by simp [c, P, u, isotopyCoordinates, a.chart.left_inv ha, clampTime_coe]
  have hbz : H z ∈ b.chart.source := by
    simpa [u, isotopyCoordinates, a.chart.left_inv ha, clampTime_coe] using hWb u huU
  have hc : c ∈ b.chart.target := hPz ▸ b.chart.map_source hbz
  have hne : H z ≠ H w := by
    intro he
    apply hzw
    have hh : H (z.1, w.2) = H (w.1, w.2) := by
      rw [← htime]
      exact he.trans (congrArg H (Prod.ext rfl htime.symm))
    exact Prod.ext ((hH.2 w.2).isEmbedding.injective hh) htime
  let B := b.chart.target ∩ b.chart.symm ⁻¹' {H w}ᶜ
  have hB : IsOpen B := b.chart.continuousOn_symm.isOpen_inter_preimage
    b.chart.open_target isOpen_compl_singleton
  have hcB : c ∈ B := by
    refine ⟨hc, ?_⟩
    change b.chart.symm c ≠ H w
    rwa [hPz, b.chart.left_inv hbz]
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds hcB)
  let φ : ContDiffBump c := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hφB : Metric.closedBall c φ.rOut ⊆ B :=
    fun _ hx => hrB (lt_of_le_of_lt hx (half_lt_self hr))
  have hφ : Metric.closedBall c φ.rOut ⊆ b.chart.target := hφB.trans inter_subset_left
  have hcu : P u ∈ Metric.ball c φ.rIn := Metric.mem_ball_self φ.rIn_pos
  have hU : UniqueDiffOn ℝ U := (uniqueDiffOn_timeSlab d).inter hW
  have hP : ContDiffOn ℝ ∞ P U :=
    (b.smoothToFun.comp (chartIsotopy_contMDiffOn hH a hWa) hWb).contDiffOn
  have hJ : affineJet f U u = 0 :=
    (tangency_iff_affineJet_zero hH a b hfb hW hWa hWb z ha huW).mp hz
  have hsurj := chartTrack_horizontal_surjective hH a b hW hWa hWb huU
    (congrArg Prod.fst hJ)
  have hdet := (horizontalDerivative_det_iff (fun x => (P x).1) U u).mpr hsurj
  have hC : ContinuousOn (fun x => (horizontalDerivative (fun y => (P y).1) U x).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (horizontalDerivative_continuousOn hU (contDiffOn_infty.mp hP.fst 1))
  have hEB : ∀ᶠ x in nhdsWithin u U, P x ∈ Metric.ball c φ.rIn :=
    hP.continuousOn u huU (Metric.isOpen_ball.mem_nhds hcu)
  have hED : ∀ᶠ x in nhdsWithin u U, (horizontalDerivative (fun y => (P y).1) U x).det ≠ 0 :=
    hC u huU (isOpen_compl_singleton.mem_nhds hdet)
  have hE := hEB.and hED
  obtain ⟨ρ, hρ, hsub, hs⟩ := closedBall_in_relative_event hW huW hE
  let W' := Metric.ball u ρ
  let U' := S ∩ W'
  have hU'C : U' ⊆ S ∩ Metric.closedBall u ρ :=
    inter_subset_inter Subset.rfl Metric.ball_subset_closedBall
  have hU'U : U' ⊆ U := hU'C.trans hsub
  have hU'a := hU'U.trans hWa
  have hU'b : ∀ x ∈ U', H (a.chart.symm x.1, clampTime x.2) ∈ b.chart.source :=
    fun x hx => hWb x (hU'U hx)
  have hU'Ball (x : AmbientCoordinates d) (hx : x ∈ U') :
      P x ∈ Metric.closedBall c φ.rIn := Metric.ball_subset_closedBall (hs x (hU'C hx)).1
  have hU'Surj (x : AmbientCoordinates d) (hx : x ∈ U') :
      Function.Surjective (fun v : Coordinates d => fderivWithin ℝ
        (fun y : AmbientCoordinates d => (P y).1) U' x (v, 0)) := by
    apply (horizontalDerivative_det_iff _ U' x).mp
    rw [horizontalDerivative_open_restriction _ S Metric.isOpen_ball hx.2,
      ← horizontalDerivative_open_restriction _ S hW (hU'U hx).2]
    exact (hs x (hU'C hx)).2
  let D := {x : N × Time | x.1 ∈ a.chart.source ∧ isotopyCoordinates a x ∈ W'}
  refine ⟨D, chartNeighborhood_open a Metric.isOpen_ball,
    ⟨ha, Metric.mem_ball_self hρ⟩, ?_⟩
  intro keep hkeep hk
  obtain ⟨G, hG, hkG, hfix, hGb, hGjet⟩ := chartAffineRegularization hH a b φ hφ U'
    ((uniqueDiffOn_timeSlab d).inter Metric.isOpen_ball) hU'a hU'b hU'Ball
    hU'Surj keep (@hkeep) hk {(w.2 : ℝ)}
  have hcompact : IsCompact (b.chart.symm '' Metric.closedBall c φ.rOut) :=
    (isCompact_closedBall c φ.rOut).image_of_continuousOn (b.chart.continuousOn_symm.mono hφ)
  have hwn : H w ∉ b.chart.symm '' Metric.closedBall c φ.rOut := by
    rintro ⟨x, hx, he⟩
    exact (hφB hx).2 he
  have hn : ∀ᶠ x in nhds w, H x ∉ b.chart.symm '' Metric.closedBall c φ.rOut :=
    (smoothIsotopy_continuous hH).continuousAt (hcompact.isClosed.isOpen_compl.mem_nhds hwn)
  have he : G =ᶠ[nhds w] H := hn.mono fun x hx => hfix x hx
  refine ⟨G, hG, hkG, (tangency_congr_eventuallyEq he).mpr hw, ?_⟩
  intro x hx hxT hxt
  have hxU : isotopyCoordinates a x ∈ U' := ⟨⟨mem_univ _, x.2.2⟩, hx.2⟩
  have hj := (tangency_iff_affineJet_zero hG a b hfb Metric.isOpen_ball hU'a hGb x hx.1 hx.2).mp hxT
  exact (hGjet _ hxU hj).2 (by simp [isotopyCoordinates, hxt])

private def coincidentPairs {X Y : Type*} (f : X → Y) (s : Set X) : Set (X × X) :=
  {p | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2}

private theorem regularize_distinct_times {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [CompactSpace N] [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {K : Set M} (hK : ClosedHypersurface (d := d) K)
    {H : N × Time → M} (hH : SmoothIsotopy (d := d) H)
    (keep : (N × Time → M) → Prop) (hkeep : ParameterStable (d := d) keep)
    (hkeepH : keep H)
    (hregH : ∀ z, Tangency (d := d) K H z → IsRegularTangency (d := d) K H z) :
    ∃ G, SmoothIsotopy (d := d) G ∧ keep G ∧
      (∀ z, Tangency (d := d) K G z → IsRegularTangency (d := d) K G z) ∧
      Set.InjOn Prod.snd {z | Tangency (d := d) K G z} := by
  classical
  let X := N × Time
  let tang (G : X → M) : Set X := {z | Tangency (d := d) K G z}
  let reg (G : X → M) : Prop := ∀ z ∈ tang G, IsRegularTangency (d := d) K G z
  let pairs (G : X → M) := coincidentPairs Prod.snd (tang G)
  let good (G : X → M) := SmoothIsotopy (d := d) G ∧ keep G ∧ reg G
  have hex : ∃ n : ℕ, ∃ G, good G ∧ (pairs G).ncard = n :=
    ⟨(pairs H).ncard, H, ⟨hH, hkeepH, hregH⟩, rfl⟩
  obtain ⟨L, ⟨hL, hkL, hrL⟩, hmin⟩ := Nat.find_spec hex
  refine ⟨L, hL, hkL, hrL, ?_⟩
  intro z hz w hw hzw
  by_contra hne
  obtain ⟨D₀, hD₀, hzD₀, hpert⟩ := perturb_avoiding_one_time hL hz hw (hrL z hz) hne hzw
  let T := tang L
  have hT := tangencies_finite_of_regular hK hL hrL
  letI : Finite T := hT.to_subtype
  let iz : T := ⟨z, hz⟩
  let iw : T := ⟨w, hw⟩
  have hnear (i : T) : ∀ᶠ x : X in nhds i.1, ∀ j : T,
      i.1.2 ≠ j.1.2 → dist x.2 i.1.2 < dist i.1.2 j.1.2 / 2 := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases h : i.1.2 = j.1.2
    · exact Filter.Eventually.of_forall (fun _ hn => (hn h).elim)
    · have hp : 0 < dist i.1.2 j.1.2 / 2 := half_pos (dist_pos.mpr h)
      have hBall : ∀ᶠ x : X in nhds i.1, x.2 ∈ Metric.ball i.1.2 (dist i.1.2 j.1.2 / 2) :=
        (continuous_snd.continuousAt (x := i.1)) (Metric.ball_mem_nhds i.1.2 hp)
      exact hBall.mono fun _ hx _ => hx
  choose A hA hAo hiA using fun i : T => mem_nhds_iff.mp (hnear i)
  let U (i : T) : Set X := A i ∩ if i = iz then D₀ else univ
  have hU (i : T) : IsOpen (U i) ∧ i.1 ∈ U i := by
    by_cases he : i = iz
    · subst i
      simpa [U, iz] using And.intro ((hAo iz).inter hD₀) (show iz.1 ∈ A iz ∩ D₀ from ⟨hiA iz, hzD₀⟩)
    · simpa [U, he] using And.intro (hAo i) (hiA i)
  have htimes (i j : T) {x y : X} (hx : x ∈ U i) (hy : y ∈ U j)
      (hxy : x.2 = y.2) : i.1.2 = j.1.2 := by
    by_contra hn
    have h₁ := hA i hx.1 j hn
    have h₂ := hA j hy.1 i (Ne.symm hn)
    have htri := dist_triangle i.1.2 x.2 j.1.2
    rw [dist_comm i.1.2 x.2, hxy] at htri
    rw [hxy] at h₁
    rw [dist_comm j.1.2 i.1.2] at h₂
    linarith
  let P (G : X → M) : Prop := keep G ∧ reg G ∧
    ∃ B : T → Set X, (∀ i, i.1 ∈ B i ∧ B i ⊆ U i) ∧
      tang G ⊆ ⋃ i, B i ∧ ∀ i, (B i ∩ tang G).Subsingleton
  have hPstable : ∀ {V : Set (AmbientCoordinates d)} {G : AmbientCoordinates d → X → M}
      {p : AmbientCoordinates d}, IsOpen V → p ∈ V → SmoothParameterFamily V G →
      (∀ q ∈ V, SmoothIsotopy (d := d) (G q)) → G p = L → P (G p) →
      ∀ᶠ q in nhds p, P (G q) := by
    intro V G p hV hp hFam hIso heq hP
    have hVp : ∀ᶠ q in nhds p, q ∈ V := hV.mem_nhds hp
    have hsmooth := hVp.mono hIso
    have hpG := hIso p hp
    have hr (x : X) (hx : Tangency (d := d) K (G p) x) :
        IsRegularTangency (d := d) K (G p) x := hP.2.1 x hx
    have hb (i : T) : IsRegularTangency (d := d) K (G p) i.1 := by
      rw [heq]
      exact hrL _ i.2
    choose E hE hiE hEr using fun i : T =>
      regularTangency_locally_regular_eventually hV hFam hp hpG hsmooth (hb i)
    let W (x : X) : Set X := if hx : x ∈ T then U ⟨x, hx⟩ ∩ E ⟨x, hx⟩ else univ
    have hW (x : X) (hx : Tangency (d := d) K (G p) x) : IsOpen (W x) ∧ x ∈ W x := by
      have hxt : x ∈ T := by
        change Tangency (d := d) K L x
        rwa [heq] at hx
      simp only [W, dif_pos hxt]
      exact ⟨(hU ⟨x, hxt⟩).1.inter (hE _), (hU ⟨x, hxt⟩).2, hiE _⟩
    have halign : {x | Tangency (d := d) K (G p) x} = T := by
      rw [heq]
    have hloc := localize_regular_tangencies_eventually hK hV hFam hp hpG hsmooth hr W hW
    rw [halign] at hloc
    obtain ⟨B, hB, hlocal⟩ := hloc
    have hBW (i : T) : B i ⊆ U i ∩ E i := by
      simpa [W, i.2] using (hB i).2.2
    filter_upwards [hlocal, Filter.eventually_all.mpr hEr,
      hkeep hV hp hFam hP.1] with q hq hErq hqkeep
    refine ⟨hqkeep, ?_, B, fun i => ⟨(hB i).2.1, (hBW i).trans inter_subset_left⟩, hq⟩
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hq.1 hx)
    exact hErq i x (hBW i hi).2 hx
  have hPL : P L := by
    refine ⟨hkL, hrL, fun i => {i.1}, fun i => ⟨mem_singleton _, singleton_subset_iff.mpr (hU i).2⟩, ?_, ?_⟩
    · exact fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, rfl⟩
    · intro i x hx y hy
      exact hx.1.trans hy.1.symm
  obtain ⟨G, hG, hkG, hwG, havoid⟩ := hpert P (@hPstable) hPL
  obtain ⟨hkeepG, hregG, B, hB, hcov, huniq⟩ := hkG
  let T' := tang G
  have hd (x : T') : ∃ i : T, x.1 ∈ B i := mem_iUnion.mp (hcov x.2)
  choose k hk using hd
  have hkinj : Function.Injective k := by
    intro x y h
    apply Subtype.ext
    exact huniq (k x) ⟨hk x, x.2⟩ ⟨h ▸ hk y, y.2⟩
  let Kmap (p : X × X) : X × X :=
    if hp : p.1 ∈ T' ∧ p.2 ∈ T' then (k ⟨p.1, hp.1⟩, k ⟨p.2, hp.2⟩) else p
  have hmap (p : X × X) (hp : p ∈ pairs G) : Kmap p ∈ pairs L \ {(z,w)} := by
    let x : T' := ⟨p.1, hp.1⟩
    let y : T' := ⟨p.2, hp.2.1⟩
    have he : Kmap p = ((k x).1, (k y).1) := dif_pos ⟨hp.1, hp.2.1⟩
    rw [he]
    refine ⟨⟨(k x).2, (k y).2, ?_, htimes (k x) (k y)
      ((hB _).2 (hk x)) ((hB _).2 (hk y)) hp.2.2.2⟩, ?_⟩
    · exact fun h => hp.2.2.1 (congrArg Subtype.val (hkinj (Subtype.ext h)))
    · intro hab
      have hx : k x = iz := Subtype.ext (congrArg Prod.fst hab)
      have hy : k y = iw := Subtype.ext (congrArg Prod.snd hab)
      have hyw : y.1 = w := huniq iw ⟨hy ▸ hk y, y.2⟩ ⟨(hB iw).1, hwG⟩
      have hxD : x.1 ∈ D₀ := by
        have hh : x.1 ∈ U iz := hx ▸ (hB _).2 (hk x)
        simpa [U] using hh.2
      exact havoid x.1 hxD x.2 (hp.2.2.2.trans (congrArg Prod.snd hyw))
  have hi : Set.InjOn Kmap (pairs G) := by
    intro p hp q hq he
    have hh (v : X × X) (hv : v ∈ pairs G) :
        Kmap v = ((k ⟨v.1, hv.1⟩).1, (k ⟨v.2, hv.2.1⟩).1) :=
      dif_pos ⟨hv.1, hv.2.1⟩
    rw [hh p hp, hh q hq] at he
    exact Prod.ext
      (congrArg Subtype.val (hkinj (Subtype.ext (congrArg Prod.fst he))))
      (congrArg Subtype.val (hkinj (Subtype.ext (congrArg Prod.snd he))))
  have hfin (F : X → M) (hF : SmoothIsotopy (d := d) F) (hr : reg F) :
      (pairs F).Finite := by
    have hft := tangencies_finite_of_regular hK hF hr
    exact (hft.prod hft).subset fun _ hx => ⟨hx.1, hx.2.1⟩
  have hfL := hfin L hL hrL
  have hfG := hfin G hG hregG
  have hfCut := hfL.subset (diff_subset (t := ({(z,w)} : Set (X × X))))
  have hcut : (pairs L \ {(z,w)}) ⊂ pairs L := by
    refine ssubset_iff_subset_ne.mpr ⟨diff_subset, ?_⟩
    intro h
    have hp : (z,w) ∈ pairs L := ⟨hz, hw, hne, hzw⟩
    have hp' : (z,w) ∈ pairs L \ {(z,w)} := by rw [h]; exact hp
    exact hp'.2 rfl
  have hc : (pairs G).ncard ≤ (pairs L \ {(z,w)}).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfG, Set.ncard_eq_toFinset_card _ hfCut]
    apply Finset.card_le_card_of_injOn Kmap
    · intro p hp
      exact hfCut.mem_toFinset.mpr (hmap p (hfG.mem_toFinset.mp hp))
    · intro p hp q hq he
      exact hi (hfG.mem_toFinset.mp hp) (hfG.mem_toFinset.mp hq) he
  have hsmall := hc.trans_lt (Set.ncard_lt_ncard hcut hfL)
  exact (not_lt_of_ge (Nat.find_min' hex ⟨G, ⟨hG, hkeepG, hregG⟩, rfl⟩)) (hmin ▸ hsmall)


private def smoothChartCompose {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (a : SmoothChart (X := X) (E := E)) (e : OpenPartialHomeomorph E E)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target) :
    SmoothChart (X := X) (E := E) where
  chart := a.chart.trans e
  smoothToFun := by
    rw [OpenPartialHomeomorph.trans_source]
    exact he.contMDiffOn.comp (a.smoothToFun.mono inter_subset_left) (fun _ h => h.2)
  smoothInvFun := by
    rw [OpenPartialHomeomorph.trans_target]
    exact a.smoothInvFun.comp (hi.contMDiffOn.mono inter_subset_left) (fun _ h => h.2)

private def smoothChartRestrict {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (a : SmoothChart (X := X) (E := E)) (U : Set X) (hU : IsOpen U) :
    SmoothChart (X := X) (E := E) where
  chart := a.chart.restrOpen U hU
  smoothToFun := a.smoothToFun.mono (by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_subset_left)
  smoothInvFun := a.smoothInvFun.mono (by
    intro x hx
    let e := a.chart.restrOpen U hU
    have hx' : e.symm x ∈ e.source := e.map_target hx
    have hx'' : e.symm x ∈ a.chart.source :=
      (show e.symm x ∈ a.chart.source ∩ U by
        rwa [← a.chart.restrOpen_source U hU]).1
    have h := a.chart.map_source hx''
    change e (e.symm x) ∈ a.chart.target at h
    rwa [e.right_inv hx] at h)

private def coordinateShear {d : ℕ} (τ : Coordinates d → ℝ)
    (m : OpenPartialHomeomorph (Coordinates d) (Coordinates d))
    {V : Set (Coordinates d)} (hm : m.source ⊆ V) (hτ : ContDiffOn ℝ ∞ τ V) :
    OpenPartialHomeomorph (AmbientCoordinates d) (AmbientCoordinates d) where
  toPartialEquiv := {
    toFun := fun w => (m w.1, w.2 - τ w.1)
    invFun := fun w => (m.symm w.1, w.2 + τ (m.symm w.1))
    source := m.source ×ˢ univ
    target := m.target ×ˢ univ
    map_source' := fun w h => ⟨m.map_source h.1, mem_univ _⟩
    map_target' := fun w h => ⟨m.map_target h.1, mem_univ _⟩
    left_inv' := fun w h => by simp [m.left_inv h.1]
    right_inv' := fun w h => by simp [m.right_inv h.1] }
  open_source := m.open_source.prod isOpen_univ
  open_target := m.open_target.prod isOpen_univ
  continuousOn_toFun :=
    (m.continuousOn.comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
      (continuous_snd.continuousOn.sub
        (hτ.continuousOn.comp continuous_fst.continuousOn (fun _ h => hm h.1)))
  continuousOn_invFun :=
    (m.continuousOn_symm.comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
      (continuous_snd.continuousOn.add
        (hτ.continuousOn.comp
          (m.continuousOn_symm.comp continuous_fst.continuousOn (fun _ h => h.1))
            (fun _ h => hm (m.map_target h.1))))

private theorem coordinateShear_smooth {d : ℕ} {τ : Coordinates d → ℝ}
    {m : OpenPartialHomeomorph (Coordinates d) (Coordinates d)}
    {V : Set (Coordinates d)} (hm : m.source ⊆ V) (hτ : ContDiffOn ℝ ∞ τ V)
    (he : ContDiffOn ℝ ∞ m m.source) (hi : ContDiffOn ℝ ∞ m.symm m.target) :
    let e := coordinateShear τ m hm hτ
    ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  exact ⟨(he.comp contDiff_fst.contDiffOn (fun _ h => h.1)).prodMk
    (contDiff_snd.contDiffOn.sub (hτ.comp contDiff_fst.contDiffOn (fun _ h => hm h.1))),
    (hi.comp contDiff_fst.contDiffOn (fun _ h => h.1)).prodMk
      (contDiff_snd.contDiffOn.add
        (hτ.comp (hi.comp contDiff_fst.contDiffOn (fun _ h => h.1))
          (fun _ h => hm (m.map_target h.1))))⟩

private theorem regularTangency_normalForm_of_morse {d : ℕ} {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N]
    [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M]
    {K : Set M} {G : N × Time → M} (hG : SmoothIsotopy (d := d) G)
    {z : N × Time} (hT : Tangency (d := d) K G z)
    (hreg : IsRegularTangency (d := d) K G z)
    (morse : ∀ {V : Set (Coordinates d)} {p : Coordinates d} {τ : Coordinates d → ℝ},
      IsOpen V → p ∈ V → ContDiffOn ℝ ∞ τ V → fderiv ℝ τ p = 0 →
      Function.Injective (fderiv ℝ (coordinateGradient τ) p) →
      ∃ (m : OpenPartialHomeomorph (Coordinates d) (Coordinates d)) (s : Fin d → ℝ),
        p ∈ m.source ∧ m.source ⊆ V ∧ m p = 0 ∧
        ContDiffOn ℝ ∞ m m.source ∧ ContDiffOn ℝ ∞ m.symm m.target ∧
        (∀ i, s i = -1 ∨ s i = 1) ∧ ∀ x ∈ m.source,
          τ p - τ x = ∑ i, s i * (m x i) ^ 2) :
    MorseNormalForm (d := d) K G z := by
  obtain ⟨hz, a, b, W, ha, hfb, hW, huW, hWa, hWb, hd⟩ := hreg
  let u := isotopyCoordinates a z
  let U := timeSlab d ∩ W
  let Q (x : AmbientCoordinates d) := G (a.chart.symm x.1, clampTime x.2)
  let f (x : AmbientCoordinates d) := (b.chart (Q x)).2
  have hQ (w : N × Time) (hw : w.1 ∈ a.chart.source) :
      Q (isotopyCoordinates a w) = G w := by
    simp [Q, isotopyCoordinates, a.chart.left_inv hw, clampTime_coe]
  have huU : u ∈ U := ⟨⟨mem_univ _, z.2.2⟩, huW⟩
  have hnhds : U ∈ nhds u := by
    refine Filter.mem_of_superset
      (((isOpen_univ.prod isOpen_Ioo).inter hW).mem_nhds
        (show u ∈ (univ ×ˢ Ioo 0 1) ∩ W from ⟨⟨mem_univ _, hz⟩, huW⟩)) ?_
    exact fun _ hx => ⟨⟨hx.1.1, hx.1.2.1.le, hx.1.2.2.le⟩, hx.2⟩
  have hf : ContDiffOn ℝ ∞ f U :=
    ((b.smoothToFun.comp (chartIsotopy_contMDiffOn hG a hWa) hWb).contDiffOn).snd
  have hJ : affineJet f U u = 0 :=
    (tangency_iff_affineJet_zero hG a b hfb hW hWa hWb z ha huW).mp hT
  obtain ⟨g, V, hug, hgU, hg, huV, hV, hgV, hτ, hτu, hcrit, hess⟩ :=
    regular_affineJet_smooth_graph ((uniqueDiffOn_timeSlab d).inter hW) hnhds hf hJ hd
  let τ (x : Coordinates d) := (g.symm (x, 0)).2
  obtain ⟨m, s, hum, hmV, hm0, hm, hmi, hs, hquad⟩ := morse hV huV hτ hcrit hess
  obtain ⟨e, hue, heU, he, heF, heI⟩ :=
    regular_chartTrack_local_coordinates hG a b hW hWa hWb huW hz hJ hd
  let P : Set (AmbientCoordinates d) := g.source ∩ (m.source ×ˢ univ)
  have hP : IsOpen P := g.open_source.inter (m.open_source.prod isOpen_univ)
  have huP : u ∈ P := ⟨hug, hum, mem_univ _⟩
  let E := e.restrOpen P hP
  have hEs : E.source = e.source ∩ P := e.restrOpen_source P hP
  have huE : u ∈ E.source := by rw [hEs]; exact ⟨hue, huP⟩
  have hEsub : E.source ⊆ e.source := by rw [hEs]; exact inter_subset_left
  have hEP : E.source ⊆ P := by rw [hEs]; exact inter_subset_right
  have hEt : E.target ⊆ e.target := by
    intro x hx
    have h := e.map_source (hEsub (E.map_target hx))
    change E (E.symm x) ∈ e.target at h
    rwa [E.right_inv hx] at h
  have hE (x : AmbientCoordinates d) : E x = b.chart (Q x) := he x
  let c := coordinateShear τ m hmV hτ
  obtain ⟨hc, hci⟩ := coordinateShear_smooth hmV hτ hm hmi
  let b' := smoothChartCompose
    (smoothChartCompose b E.symm (heI.mono hEt) (heF.mono hEsub)) c hc hci
  have hbs (q : M) : q ∈ b'.chart.source ↔
      q ∈ b.chart.source ∧ b.chart q ∈ E.target ∧ E.symm (b.chart q) ∈ c.source := by
    simp only [b', smoothChartCompose, OpenPartialHomeomorph.trans_source,
      mem_inter_iff, mem_preimage, OpenPartialHomeomorph.trans_apply, and_assoc]
    rfl
  have hbval (q : M) : b'.chart q = c (E.symm (b.chart q)) := rfl
  have hflat (x : AmbientCoordinates d) (hx : x ∈ E.source) : f x = 0 ↔ x.2 = τ x.1 := by
    have hxP := hEP hx
    constructor
    · intro hfx
      have hh : g x = (x.1, 0) := by rw [hg, hfx]
      exact congrArg Prod.snd (hh ▸ g.left_inv hxP.1).symm
    · intro hxt
      have htar := hgV x.1 (hmV hxP.2.1)
      have hh : g (g.symm (x.1, 0)) = (x.1, 0) := g.right_inv htar
      have hh' : (g.symm (x.1, 0)).1 = x.1 := by
        rw [hg] at hh
        have hh₁ := congrArg (Prod.fst : AmbientCoordinates d → Coordinates d) hh
        exact hh₁
      have heq : x = g.symm (x.1, 0) := Prod.ext hh'.symm hxt
      have hh'' := congrArg Prod.snd ((congrArg g heq).trans hh)
      rwa [hg] at hh''
  have hbflat : Flattens K b' := by
    intro q hq
    obtain ⟨hbq, hqE, _⟩ := (hbs q).mp hq
    let x := E.symm (b.chart q)
    have hx : x ∈ E.source := E.map_target hqE
    have hfx : f x = (b.chart q).2 := by
      exact congrArg Prod.snd ((hE x).symm.trans (E.right_inv hqE))
    rw [hfb q hbq, hbval, ← hfx, hflat x hx]
    change x.2 = τ x.1 ↔ x.2 - τ x.1 = 0
    exact sub_eq_zero.symm
  have hbQ (x : AmbientCoordinates d) (hx : x ∈ E.source) :
      Q x ∈ b'.chart.source ∧ b'.chart (Q x) = (m x.1, x.2 - τ x.1) := by
    have hbx : Q x ∈ b.chart.source := hWb x (heU (hEsub hx))
    have hleft : E.symm (b.chart (Q x)) = x := by rw [← hE, E.left_inv hx]
    refine ⟨(hbs _).mpr ⟨hbx, ?_, ?_⟩, ?_⟩
    · rw [← hE]
      exact E.map_source hx
    · rw [hleft]
      exact (hEP hx).2
    · rw [hbval, hleft]
      rfl
  obtain ⟨A, hA, J, hJ', hAJ⟩ := mem_nhds_prod_iff.mp (E.open_source.mem_nhds huE)
  obtain ⟨δ, hδ, hδJ⟩ := Metric.mem_nhds_iff.mp hJ'
  obtain ⟨B, hBA, hB, huB⟩ := mem_nhds_iff.mp hA
  let a₀ := smoothChartCompose a m hm hmi
  let D := a.chart.source ∩ a.chart ⁻¹' B
  have hD : IsOpen D := a.chart.continuousOn.isOpen_inter_preimage a.chart.open_source hB
  let a' := smoothChartRestrict a₀ D hD
  have has (q : N) : q ∈ a'.chart.source ↔
      (q ∈ a.chart.source ∧ a.chart q ∈ m.source) ∧ q ∈ D := by
    simp only [a', a₀, smoothChartRestrict, smoothChartCompose,
      OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.trans_source,
      mem_inter_iff, mem_preimage]
  have hav (q : N) : a'.chart q = m (a.chart q) := rfl
  obtain ⟨hbz, hvz⟩ := hbQ u huE
  rw [hQ z ha] at hbz hvz
  refine ⟨a', b', s, δ, (has _).mpr ⟨⟨ha, hum⟩, ha, huB⟩, hm0, hbz,
    ?_, hbflat, hs, hδ, ?_⟩
  · rw [hvz, hm0]
    change ((0 : Coordinates d), (z.2 : ℝ) - τ u.1) = 0
    rw [show τ u.1 = (z.2 : ℝ) from hτu, sub_self]
    rfl
  · intro q hq t ht
    obtain ⟨⟨hqa, hqm⟩, _, hqB⟩ := (has q).mp hq
    let x := isotopyCoordinates a (q, t)
    have hx : x ∈ E.source := hAJ ⟨hBA hqB, hδJ (by
      change dist (t : ℝ) (z.2 : ℝ) < δ
      rwa [Real.dist_eq])⟩
    obtain ⟨htb, htv⟩ := hbQ x hx
    rw [hQ (q, t) hqa] at htb htv
    refine ⟨htb, ?_⟩
    rw [htv, hav]
    refine Prod.ext ?_ ?_
    · rfl
    change (t : ℝ) - τ (a.chart q) =
      (t : ℝ) - (z.2 : ℝ) + ∑ i, s i * (m (a.chart q) i) ^ 2
    have hh : τ u.1 - τ (a.chart q) = ∑ i, s i * (m (a.chart q) i) ^ 2 :=
      hquad _ hqm
    rw [← hh, show τ u.1 = (z.2 : ℝ) from hτu]
    ring



open scoped Interval in
private theorem interval_integral_partial_deriv {E B : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {V : Set E} (hV : IsOpen V) {F : E × ℝ → B}
    (hF : ContDiffOn ℝ ∞ F (V ×ˢ Icc 0 1)) :
    let L : E →L[ℝ] E × ℝ := (ContinuousLinearMap.id ℝ E).prod 0
    let D (w : E × ℝ) := (fderivWithin ℝ F (V ×ˢ Icc 0 1) w).comp L
    ContDiffOn ℝ ∞ D (V ×ˢ Icc 0 1) ∧
    ∀ x ∈ V, HasFDerivAt (fun x => ∫ t in (0 : ℝ)..1, F (x,t))
      (∫ t in (0 : ℝ)..1, D (x,t)) x := by
  let I := Icc (0 : ℝ) 1
  let L : E →L[ℝ] E × ℝ := (ContinuousLinearMap.id ℝ E).prod 0
  let D (w : E × ℝ) := (fderivWithin ℝ F (V ×ˢ I) w).comp L
  have hUD : UniqueDiffOn ℝ (V ×ˢ I) :=
    hV.uniqueDiffOn.prod (uniqueDiffOn_Icc (by norm_num))
  have hD : ContDiffOn ℝ ∞ D (V ×ˢ I) :=
    (hF.fderivWithin (m := ∞) hUD (by simp)).clm_comp contDiffOn_const
  refine ⟨hD, ?_⟩
  intro x hx
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hx)
  let A := Metric.closedBall x (r / 2)
  have hAV : A ⊆ V := fun _ h => hrV (lt_of_le_of_lt h (half_lt_self hr))
  have hAx : A ∈ nhds x := Metric.closedBall_mem_nhds _ (half_pos hr)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x (r / 2)).prod isCompact_Icc)
    |>.exists_bound_of_continuousOn (hD.continuousOn.mono (prod_mono hAV Subset.rfl))
  have hf (y : E) (hy : y ∈ V) : ContinuousOn (fun t : ℝ => F (y,t)) I :=
    hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hy, ht⟩)
  have hd (y : E) (hy : y ∈ V) : ContinuousOn (fun t : ℝ => D (y,t)) I :=
    hD.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hy, ht⟩)
  have hInterval : uIcc (0 : ℝ) 1 = I := uIcc_of_le zero_le_one
  have hIoc : uIoc (0 : ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (μ := volume) (s := A) (F := fun x t => F (x,t)) (F' := fun x t => D (x,t)) (bound := fun _ => C) hAx ?_ ?_ ?_
    (Filter.Eventually.of_forall ?_) intervalIntegrable_const (Filter.Eventually.of_forall ?_)
  · filter_upwards [hV.mem_nhds hx] with y hy
    rw [hIoc]
    exact ((hf y hy).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · exact (hInterval.symm ▸ hf x hx).intervalIntegrable
  · rw [hIoc]
    exact ((hd x hx).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro t ht y hy
    exact hC (y,t) ⟨hy, Ioc_subset_Icc_self (hIoc ▸ ht)⟩
  · intro t ht y hy
    have htI : t ∈ I := Ioc_subset_Icc_self (hIoc ▸ ht)
    have hyV := hAV hy
    have hι : HasFDerivWithinAt (fun a : E => (a,t)) L V y :=
      ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)).hasFDerivWithinAt
    have hFD := ((hF.differentiableOn (by simp)) (y,t) ⟨hyV, htI⟩).hasFDerivWithinAt
    have hmaps : MapsTo (fun a : E => (a,t)) V (V ×ˢ I) := fun _ ha => ⟨ha, htI⟩
    exact (hFD.comp y hι hmaps).hasFDerivAt (hV.mem_nhds hyV)

open scoped Interval in
private theorem smooth_interval_integral {E B : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {V : Set E} (hV : IsOpen V) {F : E × ℝ → B}
    (hF : ContDiffOn ℝ ∞ F (V ×ˢ Icc 0 1)) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, F (x,t)) V := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing B F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => ((interval_integral_partial_deriv hV hF).2 x hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hV]
    let L : E →L[ℝ] E × ℝ := (ContinuousLinearMap.id ℝ E).prod 0
    let D (w : E × ℝ) := (fderivWithin ℝ F (V ×ˢ Icc 0 1) w).comp L
    obtain ⟨hD, hderiv⟩ := interval_integral_partial_deriv hV hF
    refine ⟨fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    exact (ih hD).congr (fun x hx => (hderiv x hx).fderiv)

open Matrix in
open scoped Matrix.Norms.Operator in
private theorem smooth_matrix_congruence_near {d : ℕ}
    (J : Matrix (Fin d) (Fin d) ℝ) (hJ : J.transpose = J) (hd : J.det ≠ 0) :
    ∃ (V : Set (Matrix (Fin d) (Fin d) ℝ)) (A : Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin d) ℝ),
      IsOpen V ∧ 0 ∈ V ∧ ContDiffOn ℝ ∞ A V ∧ A 0 = 1 ∧
      ∀ Y ∈ V, Y.transpose = Y → (A Y).transpose * J * A Y = J + Y := by
  let E := Matrix (Fin d) (Fin d) ℝ
  let K : E := J⁻¹
  have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr hd
  have hJK : J * K = 1 := Matrix.mul_nonsing_inv J hu
  have hKJ : K * J = 1 := Matrix.nonsing_inv_mul J hu
  have hK : K.transpose = K := by
    change (J⁻¹).transpose = J⁻¹
    rw [Matrix.transpose_nonsing_inv, hJ]
  let Q (X : E) := X + (1 / 4 : ℝ) • (X * K * X)
  let G (X : E) := (1 : E) + (1 / 2 : ℝ) • (K * X)
  have hQ : ContDiff ℝ ∞ Q := contDiff_id.add
    ((contDiff_const (c := (1 / 4 : ℝ))).smul
      ((contDiff_id.mul (contDiff_const (c := K))).mul contDiff_id))
  have hQ0 : Q 0 = 0 := by simp [Q]
  have hQderiv : HasFDerivAt Q (ContinuousLinearMap.id ℝ E) 0 := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).add
      ((((hasFDerivAt_id (𝕜 := ℝ) (0 : E)).mul_const' K).mul'
        (hasFDerivAt_id (𝕜 := ℝ) (0 : E))).const_smul (1 / 4 : ℝ))
    simp only [id_eq, zero_mul, MulOpposite.op_zero, zero_smul, add_zero] at h
    have heq : ContinuousLinearMap.id ℝ E + (1 / 4 : ℝ) •
        ((0 : E) • ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ E := by
      apply ContinuousLinearMap.ext
      intro v
      change v + (1 / 4 : ℝ) • ((0 : E) * v) = v
      rw [zero_mul, smul_zero, add_zero]
    change HasFDerivAt Q (ContinuousLinearMap.id ℝ E + (1 / 4 : ℝ) •
      ((0 : E) • ContinuousLinearMap.id ℝ E)) 0 at h
    rwa [heq] at h
  have hdet : (fderiv ℝ Q 0).det ≠ 0 := by
    rw [hQderiv.fderiv]
    change (LinearMap.id : E →ₗ[ℝ] E).det ≠ 0
    simp
  obtain ⟨e, h0, _, he, _, hInv⟩ :=
    local_smooth_coordinates isOpen_univ (mem_univ (0 : E)) hQ.contDiffOn hdet
  have he0 : e 0 = 0 := (he 0).trans hQ0
  have ht0 : (0 : E) ∈ e.target := he0 ▸ e.map_source h0
  have hi0 : e.symm 0 = 0 := (congrArg e.symm he0.symm).trans (e.left_inv h0)
  have htr : Continuous (fun X : E => X.transpose) := continuous_id.matrix_transpose
  let V := e.target ∩ (fun Y : E => (e.symm Y).transpose) ⁻¹' e.source
  have hV : IsOpen V := (htr.comp_continuousOn e.continuousOn_symm).isOpen_inter_preimage
    e.open_target e.open_source
  have hV0 : (0 : E) ∈ V := ⟨ht0, by simpa [hi0] using h0⟩
  have hG : ContDiff ℝ ∞ G := contDiff_const.add
    ((contDiff_const (c := (1 / 2 : ℝ))).smul
      ((contDiff_const (c := K)).mul contDiff_id))
  refine ⟨V, G ∘ e.symm, hV, hV0, hG.comp_contDiffOn (hInv.mono inter_subset_left), ?_, ?_⟩
  · simp [G, hi0]
  · intro Y hY hYtr
    let X := e.symm Y
    have hx : X ∈ e.source := e.map_target hY.1
    have hxt : X.transpose ∈ e.source := hY.2
    have hq : Q X = Y := (he X).symm.trans (e.right_inv hY.1)
    have hQt (Z : E) : Q Z.transpose = (Q Z).transpose := by
      change Z.transpose + (1 / 4 : ℝ) • (Z.transpose * K * Z.transpose) =
        (Z + (1 / 4 : ℝ) • (Z * K * Z)).transpose
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
        hK, Matrix.mul_assoc]
    have hX : X.transpose = X := by
      apply e.injOn hxt hx
      rw [he, he, hQt, hq, hYtr]
    change (G X).transpose * J * G X = J + Y
    rw [← hq]
    have hJK' (Z : E) : J * (K * Z) = Z := by rw [← Matrix.mul_assoc, hJK, one_mul]
    have hleft : (G X).transpose * J = J + (1 / 2 : ℝ) • X := by
      change ((1 : Matrix (Fin d) (Fin d) ℝ) + (1 / 2 : ℝ) • (K * X)).transpose * J =
        J + (1 / 2 : ℝ) • X
      rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
        Matrix.transpose_mul, hX, hK, add_mul, one_mul, smul_mul_assoc,
        Matrix.mul_assoc, hKJ, mul_one]
    rw [hleft]
    have hquad : X * (K * X) = X * K * X := (Matrix.mul_assoc _ _ _).symm
    simp only [G, Q, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_smul, hJK', hquad]
    module

set_option maxHeartbeats 1000000 in
open Matrix in
open scoped Matrix.Norms.Operator in
open scoped Interval in
private theorem smooth_quadratic_factor {d : ℕ}
    {V : Set (Coordinates d)} {p : Coordinates d} {τ : Coordinates d → ℝ}
    (hV : IsOpen V) (hp : p ∈ V) (hτ : ContDiffOn ℝ ∞ τ V)
    (hcrit : fderiv ℝ τ p = 0)
    (hess : Function.Injective (fderiv ℝ (coordinateGradient τ) p)) :
    ∃ (W : Set (Coordinates d)) (B : Coordinates d → Matrix (Fin d) (Fin d) ℝ),
      IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧ ContDiffOn ℝ ∞ B W ∧
      (∀ x ∈ W, (B x).transpose = B x) ∧ (B p).det ≠ 0 ∧
      ∀ x ∈ W, τ p - τ x = (x - p) ⬝ᵥ (B x *ᵥ (x - p)) := by
  let E := Coordinates d
  let I := Icc (0 : ℝ) 1
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hp)
  let W := Metric.ball p r
  have hpW : p ∈ W := Metric.mem_ball_self hr
  let e (i : Fin d) : E := Pi.single i 1
  let f' (x : E) := fderiv ℝ τ x
  let H (x : E) := fderiv ℝ f' x
  have hF' : ContDiffOn ℝ ∞ f' V := hτ.fderiv_of_isOpen hV (by simp)
  have hH : ContDiffOn ℝ ∞ H V := hF'.fderiv_of_isOpen hV (by simp)
  let P (w : E × ℝ) := p + w.2 • (w.1 - p)
  have hPW : MapsTo P (W ×ˢ I) W := by
    intro w hw
    have hw' : ‖w.1 - p‖ < r := by simpa [W, Metric.mem_ball, dist_eq_norm] using hw.1
    have hn : ‖w.2‖ ≤ 1 := by simpa [Real.norm_of_nonneg hw.2.1] using hw.2.2
    change dist (p + w.2 • (w.1 - p)) p < r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hn).trans_lt hw'
  have hP : ContDiff ℝ ∞ P :=
    contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))
  let F (i j : Fin d) (w : E × ℝ) := (1 - w.2) * (-H (P w) (e i) (e j))
  have hF (i j : Fin d) : ContDiffOn ℝ ∞ (F i j) (W ×ˢ I) :=
    (contDiff_const.sub contDiff_snd).contDiffOn.mul
      (((hH.comp hP.contDiffOn (fun _ hx => hrV (hPW hx))).clm_apply
        contDiffOn_const).clm_apply contDiffOn_const).neg
  let B (x : E) : Matrix (Fin d) (Fin d) ℝ := fun i j => ∫ t in (0 : ℝ)..1, F i j (x,t)
  have hB₁ (i j : Fin d) : ContDiffOn ℝ ∞ (fun x => B x i j) W :=
    smooth_interval_integral Metric.isOpen_ball (hF i j)
  have hExpand (x : E) : B x = ∑ i : Fin d, ∑ j : Fin d, B x i j • Matrix.single i j (1 : ℝ) := by
    ext i j
    simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, ite_and, mul_ite]
  have hB : ContDiffOn ℝ ∞ B W := by
    have hh : ContDiffOn ℝ ∞ (fun x : E => ∑ i : Fin d, ∑ j : Fin d,
        B x i j • Matrix.single i j (1 : ℝ)) W := by
      apply ContDiffOn.sum
      intro i _
      apply ContDiffOn.sum
      intro j _
      exact (hB₁ i j).smul contDiffOn_const
    exact hh.congr (fun x _ => hExpand x)
  have hsym (x : E) (hx : x ∈ V) (v w : E) : H x v w = H x w v :=
    (hτ.contDiffAt (hV.mem_nhds hx)).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top) v w
  have hBs (x : E) (hx : x ∈ W) : (B x).transpose = B x := by
    ext i j
    change (∫ t in (0 : ℝ)..1, F j i (x,t)) = ∫ t in (0 : ℝ)..1, F i j (x,t)
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact congrArg ((1-t) * -·) (hsym _ (hrV (hPW ⟨hx, ht⟩)) (e j) (e i))
  have hBp (i j : Fin d) : B p i j = -(H p (e i) (e j)) / 2 := by
    change (∫ t in (0 : ℝ)..1, (1 - t) * (-H (p + t • (p-p)) (e i) (e j))) = _
    simp only [sub_self, smul_zero, add_zero]
    rw [show (fun t : ℝ => (1-t) * -H p (e i) (e j)) = (fun t => (-H p (e i) (e j)) * (1-t)) by
      funext t; ring]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ))
      (g := fun t : ℝ => t) intervalIntegrable_const (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
    simp
    <;> ring
  have hBasis (v : E) : (∑ j : Fin d, v j • e j) = v := by
    have heq (j : Fin d) : v j • e j = Pi.single j (v j) := by
      funext i
      change v j * (Pi.single j (1 : ℝ) : Coordinates d) i = (Pi.single j (v j) : Coordinates d) i
      by_cases h : i = j
      · subst i
        simp
      · simp [Pi.single_apply, h, Ne.symm h]
    simp_rw [heq]
    exact Finset.univ_sum_single v
  have hH_expand (x v w : E) :
      H x v w = ∑ i : Fin d, ∑ j : Fin d, v i * w j * H x (e i) (e j) := by
    calc
      H x v w = H x (∑ i, v i • e i) (∑ j, w j • e j) := by rw [hBasis, hBasis]
      _ = _ := by
        simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
          smul_eq_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
        simp only [mul_left_comm]
  let Egrad : (E →L[ℝ] ℝ) →L[ℝ] E :=
    ContinuousLinearMap.pi (fun i => ContinuousLinearMap.apply ℝ ℝ (e i))
  have hGrad : ∀ v : E, fderiv ℝ (coordinateGradient τ) p v = Egrad (H p v) := by
    have hd := Egrad.hasFDerivAt.comp p
      (((hF'.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt)
    intro v
    exact congrArg (fun L : E →L[ℝ] E => L v) hd.fderiv
  have hmul (v : E) (i : Fin d) : (B p *ᵥ v) i = -(fderiv ℝ (coordinateGradient τ) p v i) / 2 := by
    rw [hGrad]
    change (∑ j, B p i j * v j) = -(H p v (e i)) / 2
    conv_rhs => rw [← hBasis v]
    simp only [hBp, map_sum, map_smul, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.sum_neg_distrib,
      mul_comm (H p _ _)]
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym p hp (e i) (e j)]
    ring
  have hdet : (B p).det ≠ 0 := by
    apply IsUnit.ne_zero
    apply (Matrix.isUnit_iff_isUnit_det (B p)).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro v w hvw
    apply hess
    ext i
    have heq := congrFun hvw i
    rw [hmul, hmul] at heq
    linarith
  refine ⟨W, B, Metric.isOpen_ball, hpW, hrV, hB, hBs, hdet, ?_⟩
  intro x hx
  let v := x - p
  let C (t : ℝ) := p + t • v
  have hCV (t : ℝ) (ht : t ∈ I) : C t ∈ V :=
    hrV (hPW (show (x,t) ∈ W ×ˢ I from ⟨hx, ht⟩))
  let g (t : ℝ) := τ (C t)
  let g' (t : ℝ) := f' (C t) v
  let g'' (t : ℝ) := H (C t) v v
  have hC (t : ℝ) : HasDerivAt C v t := by
    have h := ((hasDerivAt_id t).smul_const v).const_add p
    rw [one_smul] at h
    exact h
  have hg (t : ℝ) (ht : t ∈ I) : HasDerivAt g (g' t) t := by
    have h := ((hτ.contDiffAt (hV.mem_nhds (hCV t ht))).differentiableAt (by simp)).hasFDerivAt
    exact h.comp_hasDerivAt t (hC t)
  have hg' (t : ℝ) (ht : t ∈ I) : HasDerivAt g' (g'' t) t := by
    have h := ((hF'.contDiffAt (hV.mem_nhds (hCV t ht))).differentiableAt (by simp)).hasFDerivAt
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t
      (h.comp_hasDerivAt t (hC t))
  have hprim (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun t => -((1-t) * g' t + g t)) (-(1-t) * g'' t) t := by
    have h := ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul (hg' t ht)).add
      (hg t ht)).neg
    have he : -((0 - 1) * g' t + (1 - t) * g'' t + g' t) = -(1-t) * g'' t := by ring
    exact he ▸ h
  have hgi : ContinuousOn (fun t => -(1-t) * g'' t) I := by
    have hc : Continuous C := continuous_iff_continuousAt.mpr fun t => (hC t).continuousAt
    exact (continuous_const.sub continuous_id).neg.continuousOn.mul
      (((hH.continuousOn.comp hc.continuousOn hCV).clm_apply continuousOn_const).clm_apply
        continuousOn_const)
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -((1-t)*g' t + g t))
    (a := (0 : ℝ)) (b := 1) (fun t ht => hprim t (by change t ∈ Icc (0 : ℝ) 1; rwa [uIcc_of_le zero_le_one] at ht))
    ((show ContinuousOn (fun t => -(1-t) * g'' t) (uIcc 0 1) by
      rwa [uIcc_of_le zero_le_one]).intervalIntegrable)
  have hInt₀ : (∫ t in (0 : ℝ)..1, -(1-t) * g'' t) = τ p - τ x := by
    rw [hInt]
    simp [g, g', C, v, f', hcrit]
    <;> ring
  have hfi (i j : Fin d) :
      IntervalIntegrable (fun t => v i * v j * F i j (x,t)) volume 0 1 := by
    have ht : ContinuousOn (fun t => F i j (x,t)) I :=
      (hF i j).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht => ⟨hx, ht⟩)
    exact ((continuousOn_const.mul ht).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  calc
    τ p - τ x = ∫ t in (0 : ℝ)..1, -(1-t) * g'' t := hInt₀.symm
    _ = ∫ t in (0 : ℝ)..1, ∑ i : Fin d, ∑ j : Fin d, v i * v j * F i j (x,t) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [show g'' t = H (C t) v v from rfl, hH_expand]
      simp only [Finset.mul_sum]
      congr 1
      ext i
      congr 1
      ext j
      change -(1-t) * (v i * v j * H (C t) (e i) (e j)) =
        v i * v j * ((1-t) * (-H (C t) (e i) (e j)))
      ring
    _ = v ⬝ᵥ (B x *ᵥ v) := by
      have hout (i : Fin d) :
          IntervalIntegrable (fun t => ∑ j : Fin d, v i * v j * F i j (x,t)) volume 0 1 := by
        have heq : (∑ j : Fin d, fun t => v i * v j * F i j (x,t)) =
            (fun t => ∑ j : Fin d, v i * v j * F i j (x,t)) := by
          funext t
          simp only [Finset.sum_apply]
        rw [← heq]
        exact IntervalIntegrable.sum Finset.univ (fun j _ => hfi i j)
      rw [intervalIntegral.integral_finsetSum (fun i _ => hout i)]
      have hinner (i : Fin d) :
          (∫ t in (0 : ℝ)..1, ∑ j : Fin d, v i * v j * F i j (x,t)) =
            ∑ j : Fin d, v i * v j * B x i j := by
        rw [intervalIntegral.integral_finsetSum (fun j _ => hfi i j)]
        apply Finset.sum_congr rfl
        intro j _
        exact intervalIntegral.integral_const_mul _ _
      simp only [hinner, dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

open Matrix in
open scoped Matrix.Norms.Operator in
private theorem signed_matrix_coordinates {d : ℕ}
    (J : Matrix (Fin d) (Fin d) ℝ) (hJ : J.transpose = J) (hdet : J.det ≠ 0) :
    ∃ (L : Coordinates d ≃L[ℝ] Coordinates d) (s : Fin d → ℝ),
      (∀ i, s i = -1 ∨ s i = 1) ∧
      ∀ v, v ⬝ᵥ (J *ᵥ v) = ∑ i, s i * (L v i) ^ 2 := by
  let Q : QuadraticForm ℝ (Coordinates d) := J.toBilin'.toQuadraticMap
  have hsym : J.toBilin'.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hJ
  have hQ : (QuadraticMap.associated (R := ℝ) Q).SeparatingLeft := by
    change (QuadraticMap.associatedHom ℝ Q).SeparatingLeft
    rw [show Q = J.toBilin'.toQuadraticMap from rfl, QuadraticMap.associated_left_inverse ℝ (B₁ := J.toBilin') hsym.eq]
    exact (LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' J hdet).1
  have hn : Module.finrank ℝ (Coordinates d) = d := by simp [Coordinates, Module.finrank_pi]
  have h := Q.equivalent_one_neg_one_weighted_sum_squared hQ
  rw [hn] at h
  obtain ⟨s, hs, ⟨L⟩⟩ := h
  refine ⟨L.toLinearEquiv.toContinuousLinearEquiv, s, hs, ?_⟩
  intro v
  have hv : (QuadraticMap.weightedSumSquares ℝ s) (L v) = J.toBilin' v v := L.map_app v
  rw [Matrix.toBilin'_apply', QuadraticMap.weightedSumSquares_apply] at hv
  change v ⬝ᵥ (J *ᵥ v) = ∑ i, s i * (L v i) ^ 2
  simpa only [smul_eq_mul, pow_two] using hv.symm

open Matrix in
open scoped Matrix.Norms.Operator in
private theorem smooth_euclidean_morse {d : ℕ}
    {V : Set (Coordinates d)} {p : Coordinates d} {τ : Coordinates d → ℝ}
    (hV : IsOpen V) (hp : p ∈ V) (hτ : ContDiffOn ℝ ∞ τ V)
    (hcrit : fderiv ℝ τ p = 0)
    (hess : Function.Injective (fderiv ℝ (coordinateGradient τ) p)) :
    ∃ (m : OpenPartialHomeomorph (Coordinates d) (Coordinates d)) (s : Fin d → ℝ),
      p ∈ m.source ∧ m.source ⊆ V ∧ m p = 0 ∧
      ContDiffOn ℝ ∞ m m.source ∧ ContDiffOn ℝ ∞ m.symm m.target ∧
      (∀ i, s i = -1 ∨ s i = 1) ∧ ∀ x ∈ m.source,
        τ p - τ x = ∑ i, s i * (m x i) ^ 2 := by
  obtain ⟨W, B, hW, hpW, hWV, hB, hBs, hd, hquad⟩ := smooth_quadratic_factor hV hp hτ hcrit hess
  let E := Coordinates d
  let J := B p
  obtain ⟨U, A, hU, h0, hA, hA0, hcong⟩ := smooth_matrix_congruence_near J (hBs p hpW) hd
  obtain ⟨L, s, hs, hL⟩ := signed_matrix_coordinates J (hBs p hpW) hd
  let Y (x : E) := B x - J
  have hY : ContDiffOn ℝ ∞ Y W := hB.sub contDiffOn_const
  let S := W ∩ Y ⁻¹' U
  have hS : IsOpen S := hY.continuousOn.isOpen_inter_preimage hW hU
  have hpS : p ∈ S := ⟨hpW, by show B p - J ∈ U; simpa [J] using h0⟩
  let D : Matrix (Fin d) (Fin d) ℝ →L[ℝ] E →L[ℝ] E :=
    (LinearMap.toContinuousLinearMap.comp (Matrix.mulVecBilin ℝ ℝ)).toContinuousLinearMap
  have hD (A : Matrix (Fin d) (Fin d) ℝ) (v : E) : D A v = A *ᵥ v := rfl
  let C (x : E) := D (A (Y x))
  have hC : ContDiffOn ℝ ∞ C S := D.contDiff.comp_contDiffOn
    (hA.comp (hY.mono inter_subset_left) (fun _ hx => hx.2))
  have hCp : C p = ContinuousLinearMap.id ℝ E := by
    apply ContinuousLinearMap.ext
    intro v
    change D (A (B p - J)) v = v
    rw [show B p - J = 0 from sub_self _, hA0, hD, Matrix.one_mulVec]
  let F (x : E) := L (C x (x - p))
  have hF : ContDiffOn ℝ ∞ F S := L.contDiff.comp_contDiffOn
    (hC.clm_apply (contDiff_id.sub contDiff_const).contDiffOn)
  have hFD : HasFDerivAt F L.toContinuousLinearMap p := by
    have hCD := ((hC.contDiffAt (hS.mem_nhds hpS)).differentiableAt (by simp)).hasFDerivAt
    have hV := (hasFDerivAt_id (𝕜 := ℝ) p).sub_const p
    have h : HasFDerivAt (fun x : E => C x (x-p))
        ((C p).comp (ContinuousLinearMap.id ℝ E) + (fderiv ℝ C p).flip (p-p)) p :=
      hCD.clm_apply hV
    have he : (C p).comp (ContinuousLinearMap.id ℝ E) + (fderiv ℝ C p).flip (p-p) =
        ContinuousLinearMap.id ℝ E := by simp [hCp]
    rw [he] at h
    have h' := L.toContinuousLinearMap.hasFDerivAt.comp p h
    rw [ContinuousLinearMap.comp_id] at h'
    exact h'
  have hdetF : (fderiv ℝ F p).det ≠ 0 := by
    rw [hFD.fderiv]
    change L.toLinearEquiv.toLinearMap.det ≠ 0
    exact fun hd => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hd)
      (LinearMap.ker_eq_bot.mpr L.injective)
  obtain ⟨m, hm, hmS, hmF, hms, hmi⟩ := local_smooth_coordinates hS hpS hF hdetF
  refine ⟨m, s, hm, hmS.trans (inter_subset_left.trans hWV), ?_, hms, hmi, hs, ?_⟩
  · simp [hmF, F]
  intro x hx
  have hxS := hmS hx
  let v := x - p
  let Ax := A (Y x)
  have hAx : Ax.transpose * J * Ax = B x := by
    have h := hcong (Y x) hxS.2 (by simp [Y, Matrix.transpose_sub, hBs _ hxS.1, J, hBs _ hpW])
    change Ax.transpose * J * Ax = B x at ⊢
    simpa [Y, J] using h
  rw [hquad x hxS.1, ← hAx, hmF]
  change v ⬝ᵥ ((Ax.transpose * J * Ax) *ᵥ v) = ∑ i, s i * (L (D Ax v) i)^2
  rw [hD, ← hL, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [← Matrix.mulVec_mulVec]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_439769.main := by
  intro d hd N M _ _ _ _ _ _ _ _ _ _ _ K hK H hH tests r ε hε
  let keep : (N × Time → M) → Prop := fun G =>
    ∃ η < ε, ∀ test ∈ tests, test.close G r η
  have hkeep : OMA.ParameterStable (d := d) keep := by
    intro V G p hV hp hG h
    exact OMA.whitneyTests_slack_parameterStable H tests r ε hV hp hG h
  have h₀ : keep H := by
    refine ⟨ε / 2, half_lt_self hε, ?_⟩
    intro test _ z hz
    exact ⟨test.within_target z hz, fun j _ => by simpa using half_pos hε⟩
  obtain ⟨L, hL, hkL, hrL⟩ := OMA.regularize_isotopy hK hH keep (@hkeep) h₀
  obtain ⟨G, hG, ⟨η, hη, htests⟩, hreg, hinj⟩ :=
    OMA.regularize_distinct_times hK hL keep (@hkeep) hkL hrL
  refine ⟨G, hG, ?_, ?_⟩
  · intro test ht z hz
    exact ⟨(htests test ht z hz).1, fun j hj => ((htests test ht z hz).2 j hj).trans hη⟩
  · have hT := OMA.tangencies_finite_of_regular hK hG hreg
    refine ⟨hT, hinj, ?_⟩
    intro z hz
    have hr := hreg z hz
    exact ⟨hr.1.1, hr.1.2, OMA.regularTangency_normalForm_of_morse hG hz hr OMA.smooth_euclidean_morse⟩
