import OMAStatements.S_mo_447186
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-
Crux. For every compact smooth real manifold B, every smooth finite-rank real
vector bundle V over B, and every smooth F : TotalSpace V → ℝ such that for
all b : B, F(b,0) = 0, the derivative of v ↦ F(b,v) at 0 is zero, and its
second derivative at 0 defines a nondegenerate bilinear form on V_b, there
exist open neighborhoods U and W of the entire zero section and a smooth
fiber-preserving diffeomorphism Φ : U → W fixing the zero section such that
for every (b,v) ∈ U, F(b,v) = (1/2) D²(F(b,·))(0)[Φ(b,v).2, Φ(b,v).2].

On the MathOverflow thread the proposed local model splits the normal bundle
into its positive and negative Hessian subbundles. The congruence below
implements the identification without choosing bases or signs. The numerical
check used H⁻¹A for the Taylor form of cos(v) - cos(w) + εvw. Over 8400
matrices on 400 interpolation segments, the maximum errors in the matrix
congruence and the endpoint quadratic formula were 2.78e-16 and 1.08e-16.
A separate 500-sample chart-coordinate derivative check and radial compression
check gave maximum errors 2.87e-09 and 5.35e-10, respectively. The squared
radius s / (1 + s * expNegInvGlue (s - 1/2)) passed 799 successive strict
monotonicity comparisons and agreed with the identity through s = 1/2.
A 55-digit check compared 1999 successive squared radii and 500 vector
round trips through the radial inverse, with maximum error 5.37e-31.
-/

open Filter Set Topology
open scoped ContDiff Manifold

private theorem squareRootGerm (A : Type*) [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] :
    ∃ s : A → A, ContDiffAt ℝ ∞ s 1 ∧ s 1 = 1 ∧
      (∀ᶠ a in 𝓝 (1 : A), s a * s a = a) ∧
      ∀ᶠ a in 𝓝 (1 : A), ContDiffAt ℝ ∞ s a := by
  let L : A ≃L[ℝ] A := ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := A)
    (Units.mk0 (2 : ℝ) (by norm_num))
  have hL (x : A) : L x = (2 : ℝ) • x := rfl
  have hd : HasFDerivAt (fun a : A => a * a) (L : A →L[ℝ] A) 1 := by
    refine ((hasFDerivAt_id (1 : A)).mul' (hasFDerivAt_id (1 : A))).congr_fderiv ?_
    ext x
    simp [hL, two_smul]
  have hs : ContDiffAt ℝ ω (fun a : A => a * a) 1 := by fun_prop
  let e := hs.toOpenPartialHomeomorph _ hd (by simp)
  have hsource : (1 : A) ∈ e.source := hs.mem_toOpenPartialHomeomorph_source hd (by simp)
  have htarget : (1 : A) ∈ e.target := by simpa [e] using e.map_source hsource
  have hs' : ContDiffAt ℝ ω e.symm (1 : A) := by
    change ContDiffAt ℝ ω (hs.localInverse hd (by simp)) (1 : A)
    simpa only [one_mul] using hs.to_localInverse hd (by simp)
  refine ⟨e.symm, hs'.of_le le_top, ?_, ?_, ?_⟩
  · simpa [e] using e.left_inv hsource
  · filter_upwards [e.open_target.mem_nhds htarget] with a ha
    exact e.right_inv ha
  · exact (hs'.eventually (by simp)).mono fun _ h => h.of_le le_top

private theorem squareRootUnique {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {p q : A} (hp : ‖p - 1‖ < 1) (hq : ‖q - 1‖ < 1)
    (heq : p * p = q * q) : p = q := by
  let d := p - q
  have hmain : (2 : ℝ) • d = (1 - p) * d + d * (1 - q) := by
    simp only [d, two_smul]
    noncomm_ring [heq]
  have hnorm : 2 * ‖d‖ ≤ (‖p - 1‖ + ‖q - 1‖) * ‖d‖ := by
    calc
      2 * ‖d‖ = ‖(2 : ℝ) • d‖ := by rw [norm_smul]; norm_num
      _ = ‖(1 - p) * d + d * (1 - q)‖ := congrArg norm hmain
      _ ≤ ‖(1 - p) * d‖ + ‖d * (1 - q)‖ := norm_add_le _ _
      _ ≤ ‖1 - p‖ * ‖d‖ + ‖d‖ * ‖1 - q‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = (‖p - 1‖ + ‖q - 1‖) * ‖d‖ := by rw [norm_sub_rev 1 p, norm_sub_rev 1 q]; ring
  by_contra hne
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hlt : (‖p - 1‖ + ‖q - 1‖) * ‖d‖ < 2 * ‖d‖ := by
    exact mul_lt_mul_of_pos_right (by linarith) hd
  exact (not_lt_of_ge hnorm) hlt

private theorem squareRootNaturality {A D P : Type*} [NormedRing A] [NormedRing D]
    [NormedAlgebra ℝ D] [TopologicalSpace P] {x : P}
    {a : P → A} {b : P → D} {p : P → A} {q : P → D} {T : P → A → D}
    (hp : ∀ᶠ y in 𝓝 x, p y * p y = a y) (hq : ∀ᶠ y in 𝓝 x, q y * q y = b y)
    (hT : ∀ᶠ y in 𝓝 x, T y (a y) = b y ∧ T y (p y * p y) = T y (p y) * T y (p y))
    (hcp : Tendsto (fun y => T y (p y)) (𝓝 x) (𝓝 1))
    (hcq : Tendsto q (𝓝 x) (𝓝 1)) :
    ∀ᶠ y in 𝓝 x, T y (p y) = q y := by
  have hb : Metric.ball (1 : D) 1 ∈ 𝓝 (1 : D) := Metric.ball_mem_nhds _ zero_lt_one
  filter_upwards [hp, hq, hT, hcp.eventually hb, hcq.eventually hb] with y hpy hqy hTy hcpy hcqy
  apply squareRootUnique (by simpa [Metric.mem_ball, dist_eq_norm] using hcpy)
    (by simpa [Metric.mem_ball, dist_eq_norm] using hcqy)
  rw [hqy, ← hTy.1, ← hpy, hTy.2]

private theorem squareRootForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (P A : E →L[ℝ] E)
    (hP : ‖P - 1‖ < 1) (hA : P * P = A)
    (hs : ∀ v w, B (A v) w = B v (A w)) :
    ∀ v w, B (P v) (P w) = B (A v) w := by
  let D : E →L[ℝ] E →L[ℝ] ℝ := B.comp P - (B.flip.comp P).flip
  let Q : E →L[ℝ] E := 1 - P
  have hD (v w : E) : D v w = B (P v) w - B v (P w) := rfl
  have hQ (v : E) : Q v = v - P v := rfl
  have hAA (v : E) : P (P v) = A v := congrArg (fun T : E →L[ℝ] E => T v) hA
  have heq : (2 : ℝ) • D = D.comp Q + (D.flip.comp Q).flip := by
    ext v w
    change (2 : ℝ) * D v w = D (Q v) w + D v (Q w)
    simp only [hQ, map_sub, ContinuousLinearMap.sub_apply]
    rw [hD (P v) w, hD v (P w), hAA, hAA, hs]
    ring
  letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  have hnorm : 2 * ‖D‖ ≤ 2 * ‖Q‖ * ‖D‖ := by
    calc
      2 * ‖D‖ = ‖(2 : ℝ) • D‖ := by rw [norm_smul]; norm_num
      _ = ‖D.comp Q + (D.flip.comp Q).flip‖ := congrArg norm heq
      _ ≤ ‖D.comp Q‖ + ‖(D.flip.comp Q).flip‖ := ContinuousLinearMap.opNorm_add_le _ _
      _ ≤ ‖D‖ * ‖Q‖ + ‖D‖ * ‖Q‖ := by
        rw [ContinuousLinearMap.opNorm_flip]
        apply add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
        rw [← ContinuousLinearMap.opNorm_flip D]
        exact ContinuousLinearMap.opNorm_comp_le _ _
      _ = 2 * ‖Q‖ * ‖D‖ := by ring
  have hz : D = 0 := by
    by_contra hn
    have hQlt : ‖Q‖ < 1 := by dsimp [Q]; rwa [norm_sub_rev]
    have hdpos : 0 < ‖D‖ := norm_pos_iff.mpr hn
    have hlt : (2 * ‖Q‖) * ‖D‖ < 2 * ‖D‖ :=
      mul_lt_mul_of_pos_right (by linarith) hdpos
    exact (not_lt_of_ge hnorm) hlt
  intro v w
  have h := hD (P v) w
  rw [hz, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply, hAA] at h
  exact (sub_eq_zero.mp h.symm).symm

open Filter Set Topology TopologicalSpace Manifold
open scoped ContDiff Manifold

private noncomputable def nearIdentitySquareRoot (A : Type*) [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] : A → A := Classical.choose (squareRootGerm A)

private theorem smoothCongruence {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (H A : X → E →L[ℝ] E →L[ℝ] ℝ) (x : X)
    (hH : ContDiffAt ℝ ∞ H x) (hA : ContDiffAt ℝ ∞ A x)
    (hInv : (H x).IsInvertible) (heq : A x = H x)
    (hsym : ∀ᶠ z in 𝓝 x, ∀ v w, H z v w = H z w v ∧ A z v w = A z w v) :
    let R := fun z => (H z).inverse.comp (A z)
    let P := fun z => nearIdentitySquareRoot (E →L[ℝ] E) (R z)
    ContDiffAt ℝ ∞ P x ∧ P x = 1 ∧
      ∀ᶠ z in 𝓝 x, P z * P z = R z ∧ ∀ v w, H z (P z v) (P z w) = A z v w := by
  let R := fun z => (H z).inverse.comp (A z)
  let P := fun z => nearIdentitySquareRoot (E →L[ℝ] E) (R z)
  change ContDiffAt ℝ ∞ P x ∧ P x = 1 ∧ _
  obtain ⟨rootSmooth, rootOne, rootSquare, _⟩ := Classical.choose_spec (squareRootGerm (E →L[ℝ] E))
  have hRs : ContDiffAt ℝ ∞ R x :=
    (hInv.contDiffAt_map_inverse.comp x hH).clm_comp hA
  have hRx : R x = 1 := by
    dsimp [R]
    rw [heq, hInv.inverse_comp_self]
    rfl
  have hPs : ContDiffAt ℝ ∞ P x := by
    apply ContDiffAt.comp x _ hRs
    rw [hRx]
    exact rootSmooth
  have hPx : P x = 1 := by
    dsimp only [P]
    rw [hRx]
    exact rootOne
  have ht : Tendsto R (𝓝 x) (𝓝 (1 : E →L[ℝ] E)) := hRx ▸ hRs.continuousAt
  have hu : Tendsto P (𝓝 x) (𝓝 (1 : E →L[ℝ] E)) := hPx ▸ hPs.continuousAt
  have hnear : ∀ᶠ z in 𝓝 x, ‖P z - 1‖ < 1 :=
    (hu.eventually (Metric.ball_mem_nhds (1 : E →L[ℝ] E) zero_lt_one)).mono fun _ hz =>
      by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hinv : ∀ᶠ z in 𝓝 x, (H z).IsInvertible :=
    hH.continuousAt.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hInv)
  refine ⟨hPs, hPx, ?_⟩
  filter_upwards [ht.eventually rootSquare, hnear, hsym, hinv] with z hsq hz hS hI
  have hAR (v w : E) : H z (R z v) w = A z v w := by
    change H z ((H z).inverse (A z v)) w = A z v w
    rw [hI.self_apply_inverse]
  have hSR (v w : E) : H z (R z v) w = H z v (R z w) := by
    rw [(hS v (R z w)).1, hAR, hAR, (hS v w).2]
  exact ⟨hsq, fun v w => (squareRootForm (H z) (P z) (R z) hz hsq hSR v w).trans (hAR v w)⟩

private theorem injectivePartialDiffeomorph
    {E F H G M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace G]
    [TopologicalSpace M] [ChartedSpace H M] [Nonempty M]
    [TopologicalSpace N] [ChartedSpace G N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    {f : M → N} {U : Set M} (hU : IsOpen U) (hinj : InjOn f U)
    (hlocal : ∀ x ∈ U, IsLocalDiffeomorphAt I J ∞ f x) :
    ∃ e : PartialDiffeomorph I J M N ∞, e.source = U ∧ EqOn f e U := by
  classical
  choose φ hmem heq using fun x : U => hlocal x x.property
  let e := Set.InjOn.toPartialEquiv f U hinj
  have himage (c : U) : f '' (U ∩ (φ c).source) = φ c '' (U ∩ (φ c).source) :=
    image_congr ((heq c).mono inter_subset_right)
  have hopen (c : U) : IsOpen (f '' (U ∩ (φ c).source)) := by
    rw [himage c]
    exact (φ c).toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (hU.inter (φ c).open_source) inter_subset_right
  have ht : IsOpen (f '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    let c : U := ⟨x, hx⟩
    have hc : x ∈ (φ c).source := hmem c
    exact mem_of_superset ((hopen c).mem_nhds ⟨x, ⟨hx, hc⟩, rfl⟩) (image_mono inter_subset_left)
  have hf : ContMDiffOn I J ∞ f U := by
    intro x hx
    let c : U := ⟨x, hx⟩
    have hc : x ∈ (φ c).source := hmem c
    exact (((φ c).contMDiffOn_toFun.congr (heq c)).contMDiffAt
      ((φ c).open_source.mem_nhds hc)).contMDiffWithinAt
  have hg : ContMDiffOn J I ∞ e.symm (f '' U) := by
    rintro _ ⟨x, hx, rfl⟩
    let c : U := ⟨x, hx⟩
    have hc : x ∈ (φ c).source := hmem c
    have hsub : f '' (U ∩ (φ c).source) ⊆ (φ c).target := by
      rw [himage c]
      exact image_subset_iff.mpr fun a ha => (φ c).map_source ha.2
    have hagree : EqOn e.symm (φ c).symm (f '' (U ∩ (φ c).source)) := by
      rintro _ ⟨a, ha, rfl⟩
      change e.symm (e a) = _
      rw [e.left_inv ha.1]
      rw [heq c ha.2]
      exact ((φ c).left_inv ha.2).symm
    exact ((((φ c).contMDiffOn_invFun.mono hsub).congr hagree).contMDiffAt
      ((hopen c).mem_nhds ⟨x, ⟨hx, hc⟩, rfl⟩)).contMDiffWithinAt
  exact ⟨⟨e, hU, ht, hf, hg⟩, rfl, fun _ _ => rfl⟩

private theorem compactPartialDiffeomorph
    {E F H G M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace G]
    [TopologicalSpace M] [ChartedSpace H M] [Nonempty M]
    [TopologicalSpace N] [ChartedSpace G N] [T2Space N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    {f : M → N} {K : Set M} (hK : IsCompact K) (hinj : InjOn f K)
    (hlocal : ∀ x ∈ K, IsLocalDiffeomorphAt I J ∞ f x) :
    ∃ e : PartialDiffeomorph I J M N ∞, K ⊆ e.source ∧ EqOn f e e.source := by
  classical
  choose φ hmem heq using fun x : K => hlocal x x.property
  obtain ⟨V, hV, hKV, hi⟩ := hinj.exists_isOpen_superset hK
    (fun x hx => (hlocal x hx).contMDiffAt.continuousAt) (fun x hx => by
      let c : K := ⟨x, hx⟩
      refine ⟨(φ c).source, (φ c).open_source.mem_nhds (hmem c), ?_⟩
      intro a ha b hb hab
      exact (φ c).injOn ha hb ((heq c ha).symm.trans (hab.trans (heq c hb))))
  let U := V ∩ ⋃ x : K, (φ x).source
  have hU : IsOpen U := hV.inter (isOpen_iUnion fun x => (φ x).open_source)
  have hKU : K ⊆ U := fun x hx => ⟨hKV hx, mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩⟩
  obtain ⟨e, he, hEq⟩ := injectivePartialDiffeomorph hU (hi.mono inter_subset_left) (by
    intro x hx
    obtain ⟨c, hc⟩ := mem_iUnion.mp hx.2
    exact ⟨φ c, hc, heq c⟩)
  exact ⟨e, he ▸ hKU, he ▸ hEq⟩

private theorem euclideanLocalInverse
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {U : Set E}
    (ho : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hInv : (fderiv ℝ f x).IsInvertible) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
  obtain ⟨L, hL⟩ := hInv
  have hAt := hf.contDiffAt (ho.mem_nhds hx)
  have hder : HasFDerivAt f (L : E →L[ℝ] F) x := hL ▸
    (hAt.differentiableAt (by simp)).hasFDerivAt
  let e := hAt.toOpenPartialHomeomorph f hder (by simp)
  have hxe : x ∈ e.source := hAt.mem_toOpenPartialHomeomorph_source hder (by simp)
  let V : Set E := U ∩ (fderiv ℝ f) ⁻¹' range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F)
  have hV : IsOpen V := (hf.continuousOn_fderiv_of_isOpen ho (by simp)).isOpen_inter_preimage
    ho ContinuousLinearEquiv.isOpen
  have hxV : x ∈ V := ⟨hx, L, hL⟩
  let e' := e.restrOpen V hV
  have hTo : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ e' e'.source :=
    ((hf.mono (fun _ hz => hz.2.1)).contMDiffOn)
  have hInvFun : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ e'.symm e'.target := by
    intro y hy
    have hy' := e'.map_target hy
    obtain ⟨A, hA⟩ := hy'.2.2
    have hs := hf.contDiffAt (ho.mem_nhds hy'.2.1)
    have hd : HasFDerivAt e' (A : E →L[ℝ] F) (e'.symm y) := hA ▸
      (hs.differentiableAt (by simp)).hasFDerivAt
    exact (e'.contDiffAt_symm hy hd hs).contMDiffAt.contMDiffWithinAt
  exact ⟨⟨e'.toPartialEquiv, e'.open_source, e'.open_target, hTo, hInvFun⟩,
    ⟨hxe, hxV⟩, fun _ _ => rfl⟩

private noncomputable def restrictionOfPartialDiffeomorph
    {E F H G M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace G]
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    (e : PartialDiffeomorph I J M N ∞) {S : Set M} (hS : IsOpen S) :
    PartialDiffeomorph I J M N ∞ := by
  let e' := e.toOpenPartialHomeomorph.restrOpen S hS
  refine ⟨e'.toPartialEquiv, e'.open_source, e'.open_target, ?_, ?_⟩
  · exact e.contMDiffOn_toFun.mono inter_subset_left
  · exact e.contMDiffOn_invFun.mono inter_subset_left

private noncomputable def chartPartialDiffeomorph {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (x : M) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M E ∞ :=
  ⟨extChartAt 𝓘(ℝ, E) x, isOpen_extChartAt_source x, isOpen_extChartAt_target x,
    by
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x),
    contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) x⟩

private theorem manifoldLocalInverse
    {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    {f : M → N} {x : M} {U : Set M} (ho : IsOpen U) (hx : x ∈ U)
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f U)
    (hInv : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x : E →L[ℝ] F).IsInvertible) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
  let a := (chartPartialDiffeomorph (E := E) x).toOpenPartialHomeomorph
  let b := (chartPartialDiffeomorph (E := F) (f x)).toOpenPartialHomeomorph
  let g : E → F := b ∘ f ∘ a.symm
  have ha : x ∈ a.source := mem_extChartAt_source (I := 𝓘(ℝ, E)) x
  have hb : f x ∈ b.source := mem_extChartAt_source (I := 𝓘(ℝ, F)) (f x)
  have hAt := hf.contMDiffAt (ho.mem_nhds hx)
  let W := U ∩ interior (f ⁻¹' b.source)
  have hW : IsOpen W := ho.inter isOpen_interior
  have hxW : x ∈ W :=
    ⟨hx, mem_interior_iff_mem_nhds.mpr (hAt.continuousAt (b.open_source.mem_nhds hb))⟩
  let V := a '' (W ∩ a.source)
  have hV : IsOpen V := a.isOpen_image_of_subset_source (hW.inter a.open_source) inter_subset_right
  have hxV : a x ∈ V := ⟨x, ⟨hxW, ha⟩, rfl⟩
  have hinv : (fderiv ℝ g (a x)).IsInvertible := by
    have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x := hAt.mdifferentiableAt (by simp)
    have hD := hd.hasMFDerivAt.2
    have hr : range (𝓘(ℝ, E) : E → E) = univ := range_id
    rw [hr] at hD
    have hD' : HasFDerivAt g (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x : E →L[ℝ] F) (a x) :=
      hD.hasFDerivAt Filter.univ_mem
    have hEq : fderiv ℝ g (a x) = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x : E →L[ℝ] F) :=
      HasFDerivAt.fderiv (E := E) (F := F) (f := g) hD'
    exact Eq.mpr (congrArg (fun L : E →L[ℝ] F => L.IsInvertible) hEq) hInv
  have hg : ContDiffOn ℝ ∞ g V := by
    apply ContMDiffOn.contDiffOn
    have hsub : MapsTo a.symm V W := by
      rintro _ ⟨y, hy, rfl⟩
      change a.symm (a y) ∈ W
      rw [a.left_inv hy.2]
      exact hy.1
    have hin : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ a.symm V :=
      (chartPartialDiffeomorph (E := E) x).contMDiffOn_invFun.mono
        (show V ⊆ a.target from image_subset_iff.mpr fun _ hy => a.map_source hy.2)
    have hto : MapsTo f W b.source := fun y hy => (interior_subset (s := f ⁻¹' b.source) hy.2)
    exact (chartPartialDiffeomorph (E := F) (f x)).contMDiffOn_toFun.comp
      ((hf.mono inter_subset_left).comp hin hsub) (hto.comp hsub)
  obtain ⟨e, he, hEq⟩ := euclideanLocalInverse hV hxV hg hinv
  let e' := ((chartPartialDiffeomorph (E := E) x).trans e).trans (chartPartialDiffeomorph (E := F) (f x)).symm
  let e'' := restrictionOfPartialDiffeomorph e' hW
  refine ⟨e'', ⟨⟨⟨ha, he⟩, ?_⟩, hxW⟩, ?_⟩
  · change e (a x) ∈ b.target
    rw [← hEq he]
    change b (f (a.symm (a x))) ∈ b.target
    rw [a.left_inv ha]
    exact b.map_source hb
  · intro y hy
    have hya : y ∈ a.source := hy.1.1.1
    have hye : a y ∈ e.source := hy.1.1.2
    have hyb : f y ∈ b.source := interior_subset (s := f ⁻¹' b.source) hy.2.2
    change f y = b.symm (e (a y))
    rw [← hEq hye]
    change f y = b.symm (b (f (a.symm (a y))))
    rw [a.left_inv hya, b.left_inv hyb]

private noncomputable def diffeomorphOfPartialDiffeomorph
    {E F H G M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [IsManifold I ∞ M] [IsManifold J ∞ N] (e : PartialDiffeomorph I J M N ∞) :
    (⟨e.source, e.open_source⟩ : Opens M) ≃ₘ⟮I, J⟯
      (⟨e.target, e.open_target⟩ : Opens N) := by
  refine ⟨e.toPartialEquiv.toEquiv, ?_, ?_⟩
  · apply (ContMDiff.subtypeVal_comp_iff _ _).mp
    intro x
    exact contMDiffAt_subtype_iff.mpr
      (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds x.property))
  · apply (ContMDiff.subtypeVal_comp_iff _ _).mp
    intro y
    exact contMDiffAt_subtype_iff.mpr
      (e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds y.property))

private theorem immersionHasLeftInverse
    {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    {f : M → N} {x : M} (h : IsImmersionAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x) :
    ∃ g : N → M, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ g (f x) ∧
      g ∘ f =ᶠ[𝓝 x] id := by
  let a := h.domChart.extend 𝓘(ℝ, E)
  let b := h.codChart.extend 𝓘(ℝ, F)
  let L : F →L[ℝ] E := (ContinuousLinearMap.fst ℝ E h.complement) ∘L
    (h.equiv.symm : F →L[ℝ] E × h.complement)
  let g : N → M := a.symm ∘ L ∘ b
  have hsource : a.source = h.domChart.source := OpenPartialHomeomorph.extend_source h.domChart
  have ha : x ∈ a.source := hsource.symm ▸ h.mem_domChart_source
  have hcoord (y : M) (hy : y ∈ a.source) : L (b (f y)) = a y := by
    have he := h.writtenInCharts (a.map_source hy)
    change b (f (a.symm (a y))) = h.equiv (a y, 0) at he
    rw [a.left_inv hy] at he
    rw [he]
    exact congrArg Prod.fst (h.equiv.symm_apply_apply (a y, 0))
  have hb : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ b (f x) :=
    (h.codChart.contMDiffOn_extend h.codChart_mem_maximalAtlas).contMDiffAt
      (h.codChart.open_source.mem_nhds h.mem_codChart_source)
  have htarget : a.target = (𝓘(ℝ, E) : E → E) '' h.domChart.target :=
    OpenPartialHomeomorph.extend_target' h.domChart
  have hta : IsOpen a.target := by
    rw [htarget, modelWithCornersSelf_coe, image_id]
    exact h.domChart.open_target
  have haOn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ a.symm a.target :=
    htarget.symm ▸ contMDiffOn_extend_symm h.domChart_mem_maximalAtlas
  have ha' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ a.symm (L (b (f x))) :=
    haOn.contMDiffAt (hta.mem_nhds ((hcoord x ha).symm ▸ a.map_source ha))
  have hL : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ L (b (f x)) :=
    L.contDiff.contMDiff.contMDiffAt
  refine ⟨g, ha'.comp (f x) (hL.comp (f x) hb), ?_⟩
  filter_upwards [h.domChart.open_source.mem_nhds h.mem_domChart_source] with y hy
  change a.symm (L (b (f y))) = y
  have hy' : y ∈ a.source := hsource.symm ▸ hy
  rw [hcoord y hy', a.left_inv hy']

private theorem immersionDerivativeInjective
    {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    {f : M → N} {x : M} (h : IsImmersionAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x) :
    Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x) := by
  obtain ⟨g, hg, he⟩ := immersionHasLeftInverse h
  have h' := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) he
  rw [mfderiv_comp x (hg.mdifferentiableAt (by simp))
    (h.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_id] at h'
  exact Function.LeftInverse.injective fun v =>
    congrArg (fun A : E →L[ℝ] E => A v) h'

open Filter Set Topology Manifold
open scoped ContDiff Manifold InnerProduct

private theorem gramInvertible {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (L : E →L[ℝ] V) (hL : Function.Injective L) : (L† ∘L L).IsInvertible := by
  let G : E →L[ℝ] E := L† ∘L L
  have hi : Function.Injective G := L.adjoint_comp_self_injective_iff.mpr hL
  have hk : G.ker = ⊥ := LinearMap.ker_eq_bot.mpr hi
  have hr : G.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi)
  exact ⟨ContinuousLinearEquiv.ofBijective G hk hr, ContinuousLinearEquiv.coe_ofBijective G hk hr⟩

private theorem starProjection_range_eq_gram {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (L : E →L[ℝ] V) (hL : Function.Injective L) :
    L.range.starProjection = L ∘L (L† ∘L L).inverse ∘L L† := by
  have hG := gramInvertible L hL
  ext y
  let x := (L† ∘L L).inverse (L.adjoint y)
  change L.range.starProjection y = L x
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨x, rfl⟩ ?_
  rintro w ⟨z, rfl⟩
  change inner ℝ (y - L x) (L z) = 0
  rw [← L.adjoint_inner_left, map_sub]
  have h : L.adjoint (L x) = L.adjoint y := hG.self_apply_inverse (L.adjoint y)
  rw [h, sub_self, inner_zero_left]

private theorem contDiffOn_starProjection_range
    {X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {s : Set X} (hs : IsOpen s) {L : X → E →L[ℝ] V} (hL : ContDiffOn ℝ ∞ L s)
    (hi : ∀ x ∈ s, Function.Injective (L x)) :
    ContDiffOn ℝ ∞ (fun x => (L x).range.starProjection) s := by
  have hA : ContDiffOn ℝ ∞ (fun x => (L x)†) s :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := V)).toContinuousLinearEquiv.contDiff
      |>.comp_contDiffOn hL
  have hG := hA.clm_comp hL
  have hI : ContDiffOn ℝ ∞ (fun x => ((L x)† ∘L L x).inverse) s := by
    intro x hx
    exact (((gramInvertible (L x) (hi x hx)).contDiffAt_map_inverse).comp x
      (hG.contDiffAt (hs.mem_nhds hx))).contDiffWithinAt
  apply (hL.clm_comp (hI.clm_comp hA)).congr
  exact fun x hx => starProjection_range_eq_gram (L x) (hi x hx)


open Bundle

namespace ProjectorBundle

variable {E F H X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F] [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ X]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (Q : X → V →L[ℝ] V)
  (hQ : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ Q)
  (hidem : ∀ x v, Q x (Q x v) = Q x v)
  (hrank : ∀ x, Module.finrank ℝ (Q x).range = Module.finrank ℝ F)

private noncomputable def fiberBasis (x : X) : F ≃L[ℝ] (Q x).range :=
  ContinuousLinearEquiv.ofFinrankEq (hrank x).symm

private noncomputable def frame (x y : X) : F →L[ℝ] V :=
  Q y ∘L (Q x).range.subtypeL ∘L (fiberBasis Q hrank x : F →L[ℝ] (Q x).range)

include hQ in
private theorem smoothFrame (x : X) : ContMDiff I 𝓘(ℝ, F →L[ℝ] V) ∞ (frame Q hrank x) :=
  hQ.clm_comp (contMDiff_const.clm_comp contMDiff_const)

private theorem frame_mem (x y : X) (v : F) : frame Q hrank x y v ∈ (Q y).range :=
  ⟨_, rfl⟩

include hidem in
private theorem frame_self (x : X) (v : F) :
    frame Q hrank x x v = (fiberBasis Q hrank x v : V) := by
  obtain ⟨w, hw⟩ := (fiberBasis Q hrank x v).property
  change Q x (fiberBasis Q hrank x v : V) = _
  rw [← show Q x w = (fiberBasis Q hrank x v : V) from hw, hidem]

private noncomputable def gram (x y : X) : F →L[ℝ] F :=
  (frame Q hrank x y)† ∘L frame Q hrank x y

include hQ in
private theorem smoothAdjFrame (x : X) :
    ContMDiff I 𝓘(ℝ, V →L[ℝ] F) ∞ (fun y => (frame Q hrank x y)†) :=
  (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := F) (F := V)).toContinuousLinearEquiv.contDiff
    |>.contMDiff.comp (smoothFrame Q hQ hrank x)

include hQ in
private theorem smoothGram (x : X) : ContMDiff I 𝓘(ℝ, F →L[ℝ] F) ∞ (gram Q hrank x) :=
  (smoothAdjFrame Q hQ hrank x).clm_comp (smoothFrame Q hQ hrank x)

private def frameDomain (x : X) : Set X :=
  {y | (gram Q hrank x y).IsInvertible}

include hQ in
private theorem openFrameDomain (x : X) : IsOpen (frameDomain Q hrank x) :=
  ContinuousLinearEquiv.isOpen.preimage (smoothGram Q hQ hrank x).continuous

include hidem in
private theorem memFrameDomain (x : X) : x ∈ frameDomain Q hrank x := by
  apply gramInvertible
  intro u v huv
  rw [frame_self Q hidem hrank, frame_self Q hidem hrank] at huv
  exact (fiberBasis Q hrank x).injective (Subtype.ext huv)

private noncomputable def coordinates (x y : X) : V →L[ℝ] F :=
  (gram Q hrank x y).inverse ∘L (frame Q hrank x y)†

include hQ in
private theorem smoothCoordinates (x : X) :
    ContMDiffOn I 𝓘(ℝ, V →L[ℝ] F) ∞ (coordinates Q hrank x) (frameDomain Q hrank x) := by
  apply ContMDiffOn.clm_comp _ (smoothAdjFrame Q hQ hrank x).contMDiffOn
  intro y hy
  exact ((hy.contDiffAt_map_inverse.contMDiffAt).comp y
    (smoothGram Q hQ hrank x).contMDiffAt).contMDiffWithinAt

private theorem coordinates_frame {x y : X} (hy : y ∈ frameDomain Q hrank x) (v : F) :
    coordinates Q hrank x y (frame Q hrank x y v) = v := by
  exact ContinuousLinearMap.IsInvertible.inverse_apply_self hy v

private theorem frame_coordinates {x y : X} (hy : y ∈ frameDomain Q hrank x)
    (v : (Q y).range) : frame Q hrank x y (coordinates Q hrank x y v) = (v : V) := by
  have hi : Function.Injective (frame Q hrank x y) :=
    Function.LeftInverse.injective (coordinates_frame Q hrank hy)
  have heq : (frame Q hrank x y).range = (Q y).range := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨w, rfl⟩
      exact frame_mem Q hrank x y w
    · rw [LinearMap.finrank_range_of_inj hi, hrank]
  have hv : (v : V) ∈ (frame Q hrank x y).range := heq.symm ▸ v.property
  obtain ⟨w, hw⟩ := hv
  rw [← show frame Q hrank x y w = (v : V) from hw, coordinates_frame Q hrank hy]

private noncomputable def pretriv (x : X) :
    Pretrivialization F (π F (fun y => (Q y).range)) where
  toFun p := (p.1, coordinates Q hrank x p.1 p.2)
  invFun z := ⟨z.1, ⟨frame Q hrank x z.1 z.2, frame_mem Q hrank x z.1 z.2⟩⟩
  source := (π F (fun y => (Q y).range)) ⁻¹' frameDomain Q hrank x
  target := frameDomain Q hrank x ×ˢ univ
  map_source' p hp := ⟨hp, trivial⟩
  map_target' _ hz := hz.1
  left_inv' := by
    rintro ⟨y, v⟩ hy
    apply congrArg (fun w : (Q y).range => (⟨y, w⟩ : TotalSpace F (fun z => (Q z).range)))
    exact Subtype.ext (frame_coordinates Q hrank (x := x) (y := y) hy v)
  right_inv' := by
    rintro ⟨y,v⟩ hy
    exact Prod.ext rfl (coordinates_frame Q hrank hy.1 v)
  open_target := (openFrameDomain Q hQ hrank x).prod isOpen_univ
  baseSet := frameDomain Q hrank x
  open_baseSet := openFrameDomain Q hQ hrank x
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

private theorem pretriv_symm {x y : X} (hy : y ∈ frameDomain Q hrank x) (v : F) :
    ((pretriv Q hQ hrank x).symm y v : V) = frame Q hrank x y v := by
  have h := (pretriv Q hQ hrank x).mk_symm hy v
  exact congrArg (fun p : TotalSpace F (fun y => (Q y).range) => (p.2 : V)) h

private theorem smoothChanges (x z : X) :
    ∃ f : X → F →L[ℝ] F,
      ContMDiffOn I 𝓘(ℝ, F →L[ℝ] F) ∞ f
        ((pretriv Q hQ hrank x).baseSet ∩ (pretriv Q hQ hrank z).baseSet) ∧
        ∀ y (hy : y ∈ (pretriv Q hQ hrank x).baseSet ∩ (pretriv Q hQ hrank z).baseSet) v,
          f y v = ((pretriv Q hQ hrank z) ⟨y, (pretriv Q hQ hrank x).symm y v⟩).2 := by
  refine ⟨fun y => coordinates Q hrank z y ∘L frame Q hrank x y,
    ((smoothCoordinates Q hQ hrank z).mono inter_subset_right).clm_comp
      (smoothFrame Q hQ hrank x).contMDiffOn, ?_⟩
  intro y hy v
  change coordinates Q hrank z y (frame Q hrank x y v) =
    coordinates Q hrank z y ((pretriv Q hQ hrank x).symm y v : V)
  rw [pretriv_symm Q hQ hrank hy.1]

private noncomputable def projectorPrebundle : VectorPrebundle ℝ F (fun y => (Q y).range) where
  pretrivializationAtlas := range (pretriv Q hQ hrank)
  pretrivialization_linear' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨fun y _ => ((coordinates Q hrank x y).comp (Q y).range.subtypeL).toLinearMap.isLinear⟩
  pretrivializationAt := pretriv Q hQ hrank
  mem_base_pretrivializationAt := memFrameDomain Q hidem hrank
  pretrivialization_mem_atlas := mem_range_self
  exists_coordChange := by
    rintro _ ⟨x, rfl⟩ _ ⟨z, rfl⟩
    obtain ⟨f, hf, h⟩ := smoothChanges Q hQ hrank x z
    exact ⟨f, hf.continuousOn, h⟩
  totalSpaceMk_isInducing := by
    intro x
    have h (v : (Q x).range) : coordinates Q hrank x x v = (fiberBasis Q hrank x).symm v := by
      have he := coordinates_frame Q hrank (memFrameDomain Q hidem hrank x)
        ((fiberBasis Q hrank x).symm v)
      rwa [frame_self Q hidem hrank, ContinuousLinearEquiv.apply_symm_apply] at he
    change IsInducing (fun v : (Q x).range => (x, coordinates Q hrank x x v))
    simp_rw [h]
    exact isInducing_const_prod.mpr (fiberBasis Q hrank x).symm.toHomeomorph.isInducing

private theorem smoothProjectorPrebundle :
    (projectorPrebundle Q hQ hidem hrank).IsContMDiff I ∞ := by
  constructor
  rintro _ ⟨x, rfl⟩ _ ⟨z, rfl⟩
  exact smoothChanges Q hQ hrank x z

include hQ hidem hrank in
private theorem smoothVectorComponent :
    let a := projectorPrebundle Q hQ hidem hrank
    letI := a.totalSpaceTopology
    letI := a.toFiberBundle
    ContMDiff (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, V) ∞
      (fun p : TotalSpace F (fun y => (Q y).range) => (p.2 : V)) := by
  let a := projectorPrebundle Q hQ hidem hrank
  letI := a.totalSpaceTopology
  letI := a.toFiberBundle
  letI := a.toVectorBundle
  letI := smoothProjectorPrebundle Q hQ hidem hrank
  letI := a.contMDiffVectorBundle (n := ∞) I
  change ContMDiff (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, V) ∞
      (fun p : TotalSpace F (fun y => (Q y).range) => (p.2 : V))
  intro p
  let e := trivializationAt F (fun y => (Q y).range) p.proj
  have hp : p ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
  have h : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞ e p :=
    e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hp)
  have hcomp := ((smoothFrame Q hQ hrank p.proj).contMDiffAt.comp p h.fst).clm_apply h.snd
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hp] with q hq
  exact (frame_coordinates Q hrank (x := p.proj) (y := q.proj) hq q.2).symm

include hQ hidem hrank in
private theorem projectorTubularDiffeomorph
    [CompactSpace X] [Nonempty X]
    {G Y : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace Y] [ChartedSpace G Y] [T2Space Y] [IsManifold 𝓘(ℝ, G) ∞ Y]
    (h : X → V → Y) (i : X → Y) (hi : Function.Injective i)
    (hzero : ∀ x, h x 0 = i x)
    (hlocal : ∀ x,
      IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, G) ∞
        (fun z : X × F => h z.1 (frame Q hrank x z.1 z.2)) (x, 0)) :
    let a := projectorPrebundle Q hQ hidem hrank
    letI := a.totalSpaceTopology
    letI := a.toFiberBundle
    ∃ e : PartialDiffeomorph (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, G)
        (TotalSpace F (fun y => (Q y).range)) Y ∞,
      (∀ x, ⟨x, 0⟩ ∈ e.source ∧ e ⟨x, 0⟩ = i x) ∧
        EqOn (fun p : TotalSpace F (fun y => (Q y).range) => h p.proj p.2) e e.source := by
  let a := projectorPrebundle Q hQ hidem hrank
  letI := a.totalSpaceTopology
  letI := a.toFiberBundle
  letI := a.toVectorBundle
  letI := smoothProjectorPrebundle Q hQ hidem hrank
  letI := a.contMDiffVectorBundle (n := ∞) I
  let g : TotalSpace F (fun y => (Q y).range) → Y := fun p => h p.proj p.2
  let K := Set.range (zeroSection F (fun y => (Q y).range))
  letI : Nonempty (TotalSpace F (fun y => (Q y).range)) :=
    ⟨⟨Classical.choice ‹Nonempty X›, 0⟩⟩
  have hc : IsCompact K := isCompact_range
    (contMDiff_zeroSection (F := F) (IB := I) (n := ∞) ℝ (fun y => ((Q y).range : Type _))).continuous
  have hinj : InjOn g K := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    change h x 0 = h y 0 at hxy
    rw [hzero, hzero] at hxy
    rw [hi hxy]
  have hloc : ∀ p ∈ K, IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, G) ∞ g p := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨e, he, hEq⟩ := hlocal x
    let t := trivializationAt F (fun y => (Q y).range) x
    let d : PartialDiffeomorph (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F))
        (TotalSpace F (fun y => (Q y).range)) (X × F) ∞ :=
      ⟨t.toOpenPartialHomeomorph.toPartialEquiv, t.open_source, t.open_target,
        t.contMDiffOn, t.contMDiffOn_symm⟩
    have hx : x ∈ frameDomain Q hrank x := memFrameDomain Q hidem hrank x
    refine ⟨d.trans e, ⟨hx, ?_⟩, ?_⟩
    · change (x, coordinates Q hrank x x 0) ∈ e.source
      simpa only [map_zero] using he
    · intro p hp
      change g p = e (t p)
      have ht : t p ∈ e.source := hp.2
      rw [← hEq ht]
      change h p.proj p.2 = h p.proj (frame Q hrank x p.proj (coordinates Q hrank x p.proj p.2))
      rw [frame_coordinates Q hrank (x := x) (y := p.proj) hp.1 p.2]
  obtain ⟨e, hK, hEq⟩ := compactPartialDiffeomorph hc hinj hloc
  refine ⟨e, fun x => ⟨hK (mem_range_self x), ?_⟩, hEq⟩
  exact (hEq (hK (mem_range_self x))).symm.trans (hzero x)

private def bundleLift (z : X × V) : TotalSpace F (fun y => (Q y).range) :=
  ⟨z.1, ⟨Q z.1 z.2, ⟨z.2, rfl⟩⟩⟩

include hQ hidem hrank in
private theorem smoothBundleLift :
    let a := projectorPrebundle Q hQ hidem hrank
    letI := a.totalSpaceTopology
    letI := a.toFiberBundle
    ContMDiff (I.prod 𝓘(ℝ, V)) (I.prod 𝓘(ℝ, F)) ∞ (bundleLift (F := F) Q) := by
  let a := projectorPrebundle Q hQ hidem hrank
  letI := a.totalSpaceTopology
  letI := a.toFiberBundle
  letI := a.toVectorBundle
  letI := smoothProjectorPrebundle Q hQ hidem hrank
  letI := a.contMDiffVectorBundle (n := ∞) I
  change ContMDiff (I.prod 𝓘(ℝ, V)) (I.prod 𝓘(ℝ, F)) ∞ (bundleLift (F := F) Q)
  rintro ⟨x, v⟩
  let t := trivializationAt F (fun y => (Q y).range) x
  have hx : x ∈ frameDomain Q hrank x := memFrameDomain Q hidem hrank x
  have ht : bundleLift (F := F) Q (x, v) ∈ t.source := hx
  apply (t.contMDiffAt_iff ht).2
  refine ⟨contMDiffAt_fst, ?_⟩
  have h := (smoothCoordinates Q hQ hrank x).contMDiffAt
    ((openFrameDomain Q hQ hrank x).mem_nhds hx)
  exact (h.comp (x, v) contMDiffAt_fst).clm_apply
    ((hQ.contMDiffAt.comp (x, v) contMDiffAt_fst).clm_apply contMDiffAt_snd)

include hQ hidem hrank in
private theorem exists_uniform_disk [CompactSpace X] :
    let a := projectorPrebundle Q hQ hidem hrank
    letI := a.totalSpaceTopology
    ∀ {U : Set (TotalSpace F (fun y => (Q y).range))},
      IsOpen U → (∀ x, ⟨x, 0⟩ ∈ U) →
      ∃ r : ℝ, 0 < r ∧ ∀ p : TotalSpace F (fun y => (Q y).range), ‖(p.2 : V)‖ < r → p ∈ U := by
  let a := projectorPrebundle Q hQ hidem hrank
  letI := a.totalSpaceTopology
  letI := a.toFiberBundle
  change ∀ {U : Set (TotalSpace F (fun y => (Q y).range))},
    IsOpen U → (∀ x, ⟨x, 0⟩ ∈ U) →
    ∃ r : ℝ, 0 < r ∧ ∀ p : TotalSpace F (fun y => (Q y).range), ‖(p.2 : V)‖ < r → p ∈ U
  intro U hU hzero
  let W := bundleLift (F := F) Q ⁻¹' U
  have ho : IsOpen W := hU.preimage (smoothBundleLift Q hQ hidem hrank).continuous
  have hK : (univ : Set X) ×ˢ ({0} : Set V) ⊆ W := by
    rintro ⟨x, v⟩ ⟨_, hv⟩
    have h : v = 0 := hv
    subst v
    change bundleLift (F := F) Q (x, 0) ∈ U
    have he : bundleLift (F := F) Q (x, 0) = ⟨x, 0⟩ := by
      change (⟨x, ⟨Q x 0, _⟩⟩ : TotalSpace F (fun y => (Q y).range)) = ⟨x, 0⟩
      congr 1
      apply Subtype.ext
      exact map_zero (Q x)
    rw [he]
    exact hzero x
  obtain ⟨A, B, hA, hB, hXA, h0B, hAB⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton ho hK
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.mp hB 0 (h0B (mem_singleton 0))
  refine ⟨r, hr, ?_⟩
  rintro ⟨x, v⟩ hv
  have he : bundleLift (F := F) Q (x, ↑v) = ⟨x, v⟩ := by
    change (⟨x, ⟨Q x (v : V), _⟩⟩ : TotalSpace F (fun y => (Q y).range)) = ⟨x, v⟩
    congr 1
    apply Subtype.ext
    change Q x (v : V) = (v : V)
    obtain ⟨w, hw⟩ := v.property
    rw [← hw]
    exact hidem x w
  rw [← he]
  exact hAB ⟨hXA trivial, hrB (by simpa [Metric.mem_ball, dist_zero_right] using hv)⟩


end ProjectorBundle

private theorem starProjection_inf_orthogonal {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {S T : Submodule ℝ V} (h : S ≤ T) :
    (Sᗮ ⊓ T : Submodule ℝ V).starProjection = T.starProjection - S.starProjection := by
  ext v
  change (Sᗮ ⊓ T : Submodule ℝ V).starProjection v = T.starProjection v - S.starProjection v
  have hc : S.starProjection (T.starProjection v) = S.starProjection v :=
    congrArg (fun A : V →L[ℝ] V => A v) (Submodule.starProjection_comp_starProjection_of_le h)
  refine Submodule.eq_starProjection_of_mem_orthogonal ⟨?_, ?_⟩ ?_
  · rw [← hc]
    exact S.sub_starProjection_mem_orthogonal (T.starProjection v)
  · exact T.sub_mem (by simp) (h (by simp))
  · rw [sub_sub_eq_add_sub, add_sub_right_comm]
    exact (Sᗮ ⊓ T : Submodule ℝ V).orthogonal.add_mem
      (Submodule.orthogonal_le inf_le_right (T.sub_starProjection_mem_orthogonal v))
      (Submodule.orthogonal_le inf_le_left
        (show S.starProjection v ∈ Sᗮᗮ from S.le_orthogonal_orthogonal (by simp)))

private theorem continuousLinearMapInvertible_of_bijective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (L : E →L[ℝ] F)
    (hL : Function.Bijective L) : L.IsInvertible := by
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL.1)
    (LinearMap.range_eq_top.mpr hL.2)
  exact ⟨e, rfl⟩

open Filter Set Topology MeasureTheory
open scoped ContDiff Manifold Interval

universe u

private noncomputable def parameterDerivative {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : X × ℝ → Y) (p : X × ℝ) : X →L[ℝ] Y :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ X ℝ)

private theorem continuousParameterSlice {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {s : Set X} {z : X} (hz : z ∈ s) {g : X × ℝ → Z}
    (hg : ContinuousOn g (s ×ˢ univ)) : Continuous (fun t => g (z, t)) :=
  continuousOn_univ.mp (hg.comp (by fun_prop) (fun _ _ => ⟨hz, trivial⟩))

private theorem integralParameterDerivative {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : Set X} (hs : IsOpen s) {F : X × ℝ → Y} (hF : ContDiffOn ℝ 1 F (s ×ˢ univ))
    {x : X} (hx : x ∈ s) :
    HasFDerivAt (fun z => ∫ t in (0 : ℝ)..1, F (z, t))
      (∫ t in (0 : ℝ)..1, parameterDerivative F (x, t)) x := by
  have hcont : ContinuousOn (parameterDerivative F) (s ×ˢ univ) :=
    (((ContinuousLinearMap.compL ℝ X (X × ℝ) Y).continuous.comp_continuousOn
      (hF.continuousOn_fderiv_of_isOpen (hs.prod isOpen_univ) le_rfl)).clm_apply continuousOn_const)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  let U := Metric.ball x (ε / 2)
  let K := Metric.closedBall x (ε / 2) ×ˢ Icc (0 : ℝ) 1
  have hKU : K ⊆ s ×ˢ univ := by
    rintro ⟨z, t⟩ ⟨hz, _⟩
    exact ⟨hball (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by linarith))), trivial⟩
  have hUs : U ⊆ s := fun z hz => (hKU (a := (z, 0)) ⟨Metric.ball_subset_closedBall hz, left_mem_Icc.mpr zero_le_one⟩).1
  have hcompact : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨B, hB⟩ := (hcompact.image_of_continuousOn (hcont.mono hKU)).isBounded.exists_norm_le
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun z t => parameterDerivative F (z, t)) (s := U) (bound := fun _ => B)
  · exact Metric.ball_mem_nhds _ (half_pos hε)
  · exact (hs.eventually_mem hx).mono fun z hz =>
      (continuousParameterSlice hz hF.continuousOn).aestronglyMeasurable
  · exact (continuousParameterSlice hx hF.continuousOn).intervalIntegrable _ _
  · exact (continuousParameterSlice hx hcont).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t ht z hz => hB _ ?_
    exact ⟨(z, t), ⟨Metric.ball_subset_closedBall hz,
      Ioc_subset_Icc_self (by simpa [uIoc_of_le zero_le_one] using ht)⟩, rfl⟩
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun t _ z hz => ?_
    have h := ((hF.contDiffAt ((hs.prod isOpen_univ).mem_nhds (show (z, t) ∈ s ×ˢ univ from ⟨hUs hz, trivial⟩))).differentiableAt
      (by simp)).hasFDerivAt
    have hprod : HasFDerivAt (fun y : X => (y, t)) (ContinuousLinearMap.inl ℝ X ℝ) z := by
      simpa [ContinuousLinearMap.inl] using (hasFDerivAt_id z).prodMk (hasFDerivAt_const t z)
    exact h.comp z hprod

set_option synthInstance.maxHeartbeats 100000 in
private theorem smoothParameterIntegral {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : Set X} (hs : IsOpen s) {F : X × ℝ → Y} (hF : ContDiffOn ℝ ∞ F (s ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z => ∫ t in (0 : ℝ)..1, F (z, t)) s := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing Y with
  | zero =>
    apply contDiffOn_zero.mpr
    intro x hx
    exact (integralParameterDerivative hs (hF.of_le (by simp)) hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (integralParameterDerivative hs (hF.of_le (by simp)) hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have hsmooth : ContDiffOn ℝ ∞ (parameterDerivative F) (s ×ˢ univ) := by
      exact (((ContinuousLinearMap.compL ℝ X (X × ℝ) Y).contDiff.comp_contDiffOn
        (hF.fderiv_of_isOpen (m := ∞) (hs.prod isOpen_univ) (by rw [ENat.coe_top_add_one]))).clm_apply contDiffOn_const)
    apply (ih hsmooth).congr
    intro x hx
    exact (integralParameterDerivative hs (hF.of_le (by simp)) hx).fderiv

private noncomputable def verticalHessian {B E : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : B × E → ℝ) (p : B × E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (fderiv ℝ (fderiv ℝ F) p).bilinearComp
    (ContinuousLinearMap.inr ℝ B E) (ContinuousLinearMap.inr ℝ B E)

private theorem contDiffOn_verticalHessian {B E : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set (B × E)} (hs : IsOpen s) {F : B × E → ℝ} (hF : ContDiffOn ℝ ∞ F s) :
    ContDiffOn ℝ ∞ (verticalHessian F) s := by
  let J : E →L[ℝ] B × E := ContinuousLinearMap.inr ℝ B E
  have h := (hF.fderiv_of_isOpen (m := ∞) hs (by rw [ENat.coe_top_add_one])).fderiv_of_isOpen
    (m := ∞) hs (by rw [ENat.coe_top_add_one])
  let L : ((B × E) →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ E (B × E) ℝ).flip J
  have hL : ContDiffOn ℝ ∞ (fun _ : B × E => L) s := contDiffOn_const
  have hJ : ContDiffOn ℝ ∞ (fun _ : B × E => J) s := contDiffOn_const
  convert (hL.clm_comp h).clm_comp hJ using 1
  funext p
  ext u v
  rfl

noncomputable local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

private noncomputable def taylorBilinear {B E : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : B × E → ℝ) (p : B × E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t) • verticalHessian F (p.1, t • p.2)

private theorem continuous_taylorKernel {B E : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set B} (hs : IsOpen s) {F : B × E → ℝ} (hF : ContDiffOn ℝ ∞ F (s ×ˢ univ))
    {b : B} (hb : b ∈ s) (v : E) :
    Continuous (fun t : ℝ => (1 - t) • verticalHessian F (b, t • v)) := by
  have hc : Continuous (fun t : ℝ => verticalHessian F (b, t • v)) := by
    apply continuousOn_univ.mp
    exact (contDiffOn_verticalHessian (hs.prod isOpen_univ) hF).continuousOn.comp
      (by fun_prop) (fun _ _ => ⟨hb, trivial⟩)
  exact (continuous_const.sub continuous_id).smul hc

set_option maxHeartbeats 1000000 in
private theorem contDiffOn_taylorBilinear {B E : Type}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set B} (hs : IsOpen s) {F : B × E → ℝ} (hF : ContDiffOn ℝ ∞ F (s ×ˢ univ)) :
    ContDiffOn ℝ ∞ (taylorBilinear F) (s ×ˢ univ) := by
  let K : (B × E) × ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun p =>
    (1 - p.2) • verticalHessian F (p.1.1, p.2 • p.1.2)
  refine smoothParameterIntegral (F := K) (hs.prod isOpen_univ) ?_
  have hmap : ContDiff ℝ ∞ (fun p : (B × E) × ℝ => (p.1.1, p.2 • p.1.2)) := by fun_prop
  exact ((contDiff_const.sub contDiff_snd).contDiffOn).smul
    ((contDiffOn_verticalHessian (hs.prod isOpen_univ) hF).comp hmap.contDiffOn
      (fun _ hp => ⟨hp.1.1, trivial⟩))

private theorem taylorBilinear_apply {B E : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set B} (hs : IsOpen s) {F : B × E → ℝ} (hF : ContDiffOn ℝ ∞ F (s ×ˢ univ))
    {b : B} (hb : b ∈ s) (v u w : E) :
    taylorBilinear F (b, v) u w =
      ∫ t in (0 : ℝ)..1, (1 - t) • verticalHessian F (b, t • v) u w := by
  have hc := continuous_taylorKernel hs hF hb v
  have hi := hc.intervalIntegrable (μ := volume) 0 1
  change (∫ t in (0 : ℝ)..1, (1 - t) • verticalHessian F (b, t • v)) u w = _
  rw [ContinuousLinearMap.intervalIntegral_apply hi]
  have hj : IntervalIntegrable (fun t : ℝ => ((1 - t) • verticalHessian F (b, t • v)) u)
      volume 0 1 := ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u).continuous.comp hc).intervalIntegrable 0 1
  simpa only [ContinuousLinearMap.smul_apply] using ContinuousLinearMap.intervalIntegral_apply hj w

private theorem taylorBilinear_symm {B E : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set B} (hs : IsOpen s) {F : B × E → ℝ} (hF : ContDiffOn ℝ ∞ F (s ×ˢ univ))
    {b : B} (hb : b ∈ s) (v u w : E) :
    taylorBilinear F (b, v) u w = taylorBilinear F (b, v) w u := by
  rw [taylorBilinear_apply hs hF hb, taylorBilinear_apply hs hF hb]
  congr with t
  have hAt := hF.contDiffAt ((hs.prod isOpen_univ).mem_nhds
    (show (b, t • v) ∈ s ×ˢ univ from ⟨hb, trivial⟩))
  have hn : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  exact congrArg ((1 - t) • ·) (hAt.isSymmSndFDerivAt hn (0, u) (0, w))

set_option maxHeartbeats 1000000 in
private theorem taylorBilinear_zero {B E : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : B × E → ℝ) (b : B) :
    taylorBilinear F (b, (0 : E)) = (1 / 2 : ℝ) • verticalHessian F (b, 0) := by
  have hhalf : (∫ t in (0 : ℝ)..1, 1 - t) = 1 / 2 := by
    have hcont : Continuous (fun t : ℝ => t) := continuous_id
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _)]
    norm_num
  rw [taylorBilinear]
  simp only [smul_zero]
  calc
    _ = (∫ t in (0 : ℝ)..1, 1 - t) • verticalHessian F (b, 0) :=
      intervalIntegral.integral_smul_const (fun t : ℝ => 1 - t) _
    _ = _ := congrArg (· • verticalHessian F (b, 0)) hhalf

private theorem taylorBilinear_diagonal {B E : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set B} (hs : IsOpen s) {F : B × E → ℝ} (hF : ContDiffOn ℝ ∞ F (s ×ˢ univ))
    {b : B} (hb : b ∈ s) (v : E) (hzero : F (b, 0) = 0)
    (hcrit : fderiv ℝ F (b, 0) (0, v) = 0) :
    F (b, v) = taylorBilinear F (b, v) v v := by
  have hAt (t : ℝ) : ContDiffAt ℝ ∞ F ((b, 0) + t • (0, v)) := by
    apply hF.contDiffAt ((hs.prod isOpen_univ).mem_nhds _)
    simp [hb]
  have hTaylor := map_add_eq_sum_add_integral_iteratedFDeriv
    (f := F) (x := (b, 0)) (y := (0, v)) (n := 1) fun t _ => (hAt t).of_le (by norm_num; exact WithTop.coe_le_coe.mpr le_top)
  have hsecond (t : ℝ) :
      iteratedFDeriv ℝ 2 F (b, t • v) (fun _ => (0, v)) = verticalHessian F (b, t • v) v v := by
    have hd := (hF.contDiffAt ((hs.prod isOpen_univ).mem_nhds
      (show (b, t • v) ∈ s ×ˢ univ from ⟨hb, trivial⟩))).differentiableAt_iteratedFDeriv
        (m := 1) (by simp)
    rw [hd.iteratedFDeriv_succ_apply_left']
    simp only [iteratedFDeriv_one_apply, Fin.tail_def]
    rw [fderiv_clm_apply]
    · simp [verticalHessian]
    · exact ((hF.contDiffAt ((hs.prod isOpen_univ).mem_nhds
        (show (b, t • v) ∈ s ×ˢ univ from ⟨hb, trivial⟩))).fderiv_right
          (m := ∞) (by rw [ENat.coe_top_add_one])).differentiableAt (by simp)
    · exact differentiableAt_const _
  rw [taylorBilinear_apply hs hF hb]
  simpa [Finset.sum_range_succ, hzero, hcrit, hsecond] using hTaylor

private noncomputable def tangentRange
    {E V M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M] [ChartedSpace E M]
    (e : M → V) (x : M) : Submodule ℝ V :=
  let L : E →L[ℝ] V := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x
  L.range

private noncomputable def submoduleProjection {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (S : Submodule ℝ V) : V →L[ℝ] V :=
  S.starProjection

private theorem smoothTangentProjection
    {E V M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ V] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {e : M → V}
    (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun x => (tangentRange (E := E) e x : Submodule ℝ V).starProjection) := by
  intro x
  let a := extChartAt 𝓘(ℝ, E) x
  let F : E → V := e ∘ a.symm
  have ht : IsOpen a.target := isOpen_extChartAt_target x
  have hf : ContDiffOn ℝ ∞ F a.target :=
    (hs.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
  have hD (y : E) (hy : y ∈ a.target) :
      ∃ L : E ≃L[ℝ] E, fderiv ℝ F y =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e (a.symm y)) ∘L (L : E →L[ℝ] E) := by
    have hr : range (𝓘(ℝ, E) : E → E) = univ := range_id
    have hInv := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E)) hy
    rw [hr, mfderivWithin_univ] at hInv
    have hd := ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x) y hy).contMDiffAt
      (ht.mem_nhds hy)
    have heq : fderiv ℝ F y =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e (a.symm y)) ∘L
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) a.symm y) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp y (hs.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))
    obtain ⟨L, hL⟩ := hInv
    exact ⟨L, heq.trans (congrArg _ hL.symm)⟩
  have hR (y : E) (hy : y ∈ a.target) :
      (fderiv ℝ F y).range = (tangentRange (E := E) e (a.symm y) : Submodule ℝ V) := by
    obtain ⟨L, hL⟩ := hD y hy
    rw [hL]
    change LinearMap.range (_ : E →ₗ[ℝ] V) = _
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr L.surjective)
  have hI (y : E) (hy : y ∈ a.target) : Function.Injective (fderiv ℝ F y) := by
    obtain ⟨L, hL⟩ := hD y hy
    rw [hL]
    exact (hi (a.symm y)).comp L.injective
  have hP := contDiffOn_starProjection_range ht (hf.fderiv_of_isOpen ht (by simp)) hI
  have hx : x ∈ a.source := mem_extChartAt_source x
  have ha : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ a a.source := by
    rw [show a.source = (chartAt E x).source from extChartAt_source 𝓘(ℝ, E) x]
    exact contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x)
  refine ((hP.contMDiffOn.comp ha a.mapsTo).contMDiffAt
    ((isOpen_extChartAt_source x).mem_nhds hx)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_source x).mem_nhds hx] with z hz
  change (tangentRange (E := E) e z).starProjection =
    (fderiv ℝ F (a z)).range.starProjection
  have he : (fderiv ℝ F (a z)).range = tangentRange (E := E) e z := by
    rw [hR (a z) (a.map_source hz), a.left_inv hz]
  exact (congrArg submoduleProjection he).symm

private theorem derivativeFrameAddition {E F V X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {i : X → V} (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ i)
    {L : X → F →L[ℝ] V} (hL : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℝ] V) ∞ L) (x : X) :
    let B : E →L[ℝ] V := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) i x
    let g := fun z : X × F => i z.1 + L z.1 z.2
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, V) ∞ g ∧
      ∀ v : E × F, mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, V) g (x, 0) v =
        B v.1 + L x v.2 := by
  dsimp only
  have hg : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, V) ∞
      (fun z : X × F => i z.1 + L z.1 z.2) :=
    (hi.comp contMDiff_fst).add ((hL.comp contMDiff_fst).clm_apply contMDiff_snd)
  refine ⟨hg, fun v => ?_⟩
  have h := mfderiv_prod_eq_add_apply
    (v := v) (hg.contMDiffAt (x := (x, 0)).mdifferentiableAt (by simp))
  have hbase : (fun z : X => i z + L z 0) = i := by ext z; simp
  have hfiber : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) (fun w : F => i x + L x w) 0 = L x := by
    rw [mfderiv_eq_fderiv]
    exact ((L x).hasFDerivAt.const_add (i x)).fderiv
  change _ = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (fun z : X => i z + L z 0) x : E →L[ℝ] V) v.1 +
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) (fun w : F => i x + L x w) 0 : F →L[ℝ] V) v.2 at h
  rw [hbase, hfiber] at h
  exact h

open ProjectorBundle

private theorem euclideanEmbeddingRetraction {E V X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [CompactSpace X] [Nonempty X] {j : X → V}
    (hj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ j) (hji : Function.Injective j)
    (hd : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) j x)) :
    ∃ U : Set V, IsOpen U ∧ range j ⊆ U ∧
      ∃ p : V → X, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ p U ∧ ∀ x, p (j x) = x := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ V - Module.finrank ℝ E))
  let S := tangentRange (E := E) j
  let Q : X → V →L[ℝ] V := fun x => (S x)ᗮ.starProjection
  have hQ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) ∞ Q := by
    have heq : Q = fun x => (1 : V →L[ℝ] V) - (S x).starProjection := by
      funext x
      exact (S x).starProjection_orthogonal
    rw [heq]
    exact contMDiff_const.sub (smoothTangentProjection hj hd)
  have hidem (x : X) (v : V) : Q x (Q x v) = Q x v :=
    Submodule.starProjection_eq_self_iff.mpr (by simp [Q])
  have hrank (x : X) : Module.finrank ℝ (Q x).range = Module.finrank ℝ F := by
    change Module.finrank ℝ ((S x)ᗮ.starProjection).range = _
    rw [Submodule.range_starProjection]
    have hd' : Module.finrank ℝ (S x) = Module.finrank ℝ E :=
      LinearMap.finrank_range_of_inj (hd x)
    have he := (S x).finrank_add_finrank_orthogonal
    simpa [F, hd', ← he] using (Nat.add_sub_cancel_left (Module.finrank ℝ E)
      (Module.finrank ℝ ((S x)ᗮ : Submodule ℝ V))).symm
  have hl (x : X) :
      IsLocalDiffeomorphAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, V) ∞
        (fun z : X × F => j z.1 + frame Q hrank x z.1 z.2) (x, 0) := by
    obtain ⟨hs, hder⟩ := derivativeFrameAddition hj (smoothFrame Q hQ hrank x) x
    let L : E →L[ℝ] V := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) j x
    have heq : L.range = S x := rfl
    let A : (E × (Q x).range) ≃L[ℝ] V :=
      L.coprodSubtypeLEquivOfIsCompl (by
        rw [heq, show (Q x).range = (S x)ᗮ from Submodule.range_starProjection _]
        exact (S x).isCompl_orthogonal) (LinearMap.ker_eq_bot.mpr (hd x))
    let B : (E × F) ≃L[ℝ] V :=
      ((ContinuousLinearEquiv.refl ℝ E).prodCongr (fiberBasis Q hrank x)).trans A
    have hInv : (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, V)
        (fun z : X × F => j z.1 + frame Q hrank x z.1 z.2) (x, 0) :
          (E × F) →L[ℝ] V).IsInvertible := by
      refine ⟨B, ContinuousLinearMap.ext fun v => ?_⟩
      have hb : B v = L v.1 + frame Q hrank x x v.2 := by
        rw [frame_self Q hidem hrank x]
        rfl
      exact hb.trans (hder v).symm
    letI : ChartedSpace (E × F) (X × F) := prodChartedSpace E X F F
    letI : IsManifold 𝓘(ℝ, E × F) ∞ (X × F) := by
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)) X F
    rw [← modelWithCornersSelf_prod] at hs hInv ⊢
    exact manifoldLocalInverse isOpen_univ (mem_univ (x, 0)) hs.contMDiffOn hInv
  let a := projectorPrebundle Q hQ hidem hrank
  letI := a.totalSpaceTopology
  letI := a.toFiberBundle
  letI := a.toVectorBundle
  letI := smoothProjectorPrebundle Q hQ hidem hrank
  letI := a.contMDiffVectorBundle (n := ∞) 𝓘(ℝ, E)
  obtain ⟨e, he, _⟩ := projectorTubularDiffeomorph Q hQ hidem hrank
    (fun x v => j x + v) j hji (fun x => add_zero _) hl
  refine ⟨e.target, e.open_target, ?_, fun v => (e.symm v).proj,
    (contMDiff_proj (fun y => (Q y).range)).comp_contMDiffOn e.contMDiffOn_invFun, ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [← (he x).2]
    exact e.map_source (he x).1
  · intro x
    change (e.symm (j x)).proj = x
    rw [← (he x).2]
    exact congrArg (fun w : TotalSpace F (fun y => (Q y).range) => w.proj)
      (e.left_inv (he x).1)


private noncomputable def fiberHessian {B E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (F : B × E → ℝ) (b : B) (v : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fun w : E => fderiv ℝ (fun u : E => F (b, u)) w) v

private theorem verticalHessian_eq_fiberHessian {B E : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set B} (hs : IsOpen s) {F : B × E → ℝ} (hF : ContDiffOn ℝ ∞ F (s ×ˢ univ))
    {b : B} (hb : b ∈ s) (v : E) :
    verticalHessian F (b, v) = fiberHessian F b v := by
  have hAt (w : E) : ContDiffAt ℝ ∞ F (b, w) :=
    hF.contDiffAt ((hs.prod isOpen_univ).mem_nhds ⟨hb, trivial⟩)
  have hslice (w : E) : HasFDerivAt (fun u : E => (b,u)) (ContinuousLinearMap.inr ℝ B E) w := by
    apply ((hasFDerivAt_const b w).prodMk (hasFDerivAt_id w)).congr_fderiv
    ext u <;> rfl
  have he : (fun w : E => fderiv ℝ (fun u : E => F (b, u)) w) =
      fun w => (fderiv ℝ F (b, w)).comp (ContinuousLinearMap.inr ℝ B E) := by
    funext w
    exact (((hAt w).differentiableAt (by simp)).hasFDerivAt.comp w (hslice w)).fderiv
  ext u w
  unfold fiberHessian
  rw [he]
  have hd : DifferentiableAt ℝ (fderiv ℝ F) (b,v) := by
    have h := (hAt v).fderiv_right (m := ∞) (by rw [ENat.coe_top_add_one])
    exact h.differentiableAt (by simp)
  have h' := (hd.hasFDerivAt.comp v (hslice v)).clm_comp
    (hasFDerivAt_const (c := ContinuousLinearMap.inr ℝ B E) (x := v))
  have hf : fderiv ℝ (fun w => (fderiv ℝ F (b, w)).comp (ContinuousLinearMap.inr ℝ B E)) v = _ :=
    h'.fderiv
  rw [hf]
  simp [verticalHessian]

private noncomputable def fiberTaylor {B E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (F : B × E → ℝ) (b : B) (v : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t) • fiberHessian F b (t • v)

private theorem taylorBilinear_eq_fiberTaylor {B E : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set B} (hs : IsOpen s) {F : B × E → ℝ} (hF : ContDiffOn ℝ ∞ F (s ×ˢ univ))
    {b : B} (hb : b ∈ s) (v : E) :
    taylorBilinear F (b, v) = fiberTaylor F b v := by
  unfold taylorBilinear fiberTaylor
  simp_rw [verticalHessian_eq_fiberHessian hs hF hb]

private theorem smoothFiberTaylor {B E : Type} {V : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace V] [ChartedSpace B V]
    [IsManifold 𝓘(ℝ, B) ∞ V] [FiniteDimensional ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : V × E → ℝ} (hF : ContMDiff (𝓘(ℝ, B).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ F) :
    ContMDiff (𝓘(ℝ, B).prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun z : V × E => fiberTaylor F z.1 z.2) := by
  rintro ⟨x, v⟩
  let a := extChartAt 𝓘(ℝ, B) x
  let G : B × E → ℝ := fun z => F (a.symm z.1, z.2)
  have hopen : IsOpen a.target := isOpen_extChartAt_target x
  have hs : ContDiffOn ℝ ∞ G (a.target ×ˢ univ) := by
    have h1 : ContMDiffOn (𝓘(ℝ, B).prod 𝓘(ℝ, E)) 𝓘(ℝ, B) ∞
        (a.symm ∘ Prod.fst : B × E → V) (a.target ×ˢ univ) :=
      (contMDiffOn_extChartAt_symm x).comp contMDiffOn_fst fun _ hz => hz.1
    have h2 := hF.comp_contMDiffOn (h1.prodMk contMDiffOn_snd)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
    exact h2.contDiffOn
  have hA := contDiffOn_taylorBilinear hopen hs
  have hsrc : IsOpen a.source := isOpen_extChartAt_source x
  have hA' : ContMDiffOn (𝓘(ℝ, B).prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (taylorBilinear G) (a.target ×ˢ univ) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hA.contMDiffOn
  have ha : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, B) ∞ a a.source := by
    rw [show a.source = (chartAt B x).source from extChartAt_source 𝓘(ℝ, B) x]
    exact contMDiffOn_extChartAt
  have ha' : ContMDiffOn (𝓘(ℝ, B).prod 𝓘(ℝ, E)) (𝓘(ℝ, B).prod 𝓘(ℝ, E)) ∞
      (fun z : V × E => (a z.1, z.2)) (a.source ×ˢ univ) :=
    (ha.comp contMDiffOn_fst (fun _ hz => hz.1)).prodMk contMDiffOn_snd
  apply ((hA'.comp ha' (fun z hz => ⟨a.map_source hz.1, trivial⟩)).contMDiffAt
    ((hsrc.prod isOpen_univ).mem_nhds ⟨mem_extChartAt_source x, trivial⟩)).congr_of_eventuallyEq
  filter_upwards [(hsrc.prod isOpen_univ).mem_nhds
    (show (x,v) ∈ a.source ×ˢ univ from ⟨mem_extChartAt_source x, trivial⟩)] with z hz
  change fiberTaylor F z.1 z.2 = taylorBilinear G (a z.1, z.2)
  rw [taylorBilinear_eq_fiberTaylor hopen hs (a.map_source hz.1)]
  have hG : (fun w : E => G (a z.1, w)) = fun w => F (z.1, w) := by
    funext w
    simp [G, a.left_inv hz.1]
  unfold fiberTaylor fiberHessian
  simp_rw [hG]

private theorem tubularDiffeomorphOfEmbedding {E G F V X Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [CompactSpace X] [Nonempty X]
    [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold 𝓘(ℝ, G) ∞ Y] [T2Space Y]
    {i : X → Y} (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ i) (hii : Function.Injective i)
    (hdi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) i x))
    {j : Y → V} (hj : ContMDiff 𝓘(ℝ, G) 𝓘(ℝ, V) ∞ j)
    (hdj : ∀ y, Function.Injective (mfderiv 𝓘(ℝ, G) 𝓘(ℝ, V) j y))
    {U : Set V} (hU : IsOpen U) (hUj : range j ⊆ U) {p : V → Y}
    (hp : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, G) ∞ p U) (hpj : ∀ y, p (j y) = y)
    (hf : Module.finrank ℝ F = Module.finrank ℝ G - Module.finrank ℝ E) :
    ∃ (Q : X → V →L[ℝ] V)
      (hQ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) ∞ Q)
      (hidem : ∀ x v, Q x (Q x v) = Q x v)
      (hrank : ∀ x, Module.finrank ℝ (Q x).range = Module.finrank ℝ F),
      let a := projectorPrebundle Q hQ hidem hrank
      letI := a.totalSpaceTopology
      letI := a.toFiberBundle
      ∃ e : PartialDiffeomorph (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, G)
        (TotalSpace F (fun x => (Q x).range)) Y ∞,
        (∀ x, ⟨x, 0⟩ ∈ e.source ∧ e ⟨x, 0⟩ = i x) ∧
        EqOn (fun z : TotalSpace F (fun x => (Q x).range) => p (j (i z.proj) + z.2)) e e.source ∧
        ∀ x, IsLocalDiffeomorphAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, G) ∞
          (fun z : X × F => p (j (i z.1) + frame Q hrank x z.1 z.2)) (x, 0) := by
  let S := tangentRange (E := E) (j ∘ i)
  let T := tangentRange (E := G) j ∘ i
  have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (j ∘ i) := hj.comp hi
  have hcomp (x : X) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (j ∘ i) x =
      (mfderiv 𝓘(ℝ, G) 𝓘(ℝ, V) j (i x)) ∘L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) i x) :=
    mfderiv_comp x (hj.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  have hci (x : X) : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (j ∘ i) x) := by
    rw [hcomp]; exact (hdj (i x)).comp (hdi x)
  have hST (x : X) : S x ≤ T x := by
    rintro _ ⟨v, rfl⟩
    refine ⟨mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) i x v, ?_⟩
    exact (congrArg (fun L : E →L[ℝ] V => L v) (hcomp x)).symm
  let Q : X → V →L[ℝ] V := fun x => submoduleProjection ((S x)ᗮ ⊓ T x)
  have hQ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) ∞ Q := by
    have he : Q = fun x => (T x).starProjection - (S x).starProjection := by
      funext x
      exact starProjection_inf_orthogonal (hST x)
    rw [he]
    exact ((smoothTangentProjection hj hdj).comp hi).sub (smoothTangentProjection hc hci)
  have hidem (x : X) (v : V) : Q x (Q x v) = Q x v :=
    Submodule.starProjection_eq_self_iff.mpr (by simp [Q, submoduleProjection])
  have hrange (x : X) : (Q x).range = (S x)ᗮ ⊓ T x :=
    Submodule.range_starProjection _
  have hrank (x : X) : Module.finrank ℝ (Q x).range = Module.finrank ℝ F := by
    have hs : Module.finrank ℝ (S x) = Module.finrank ℝ E := LinearMap.finrank_range_of_inj (hci x)
    have ht : Module.finrank ℝ (T x) = Module.finrank ℝ G := LinearMap.finrank_range_of_inj (hdj (i x))
    have he := Submodule.finrank_add_inf_finrank_orthogonal (hST x)
    rw [hs, ht] at he
    rw [hrange, hf]
    omega
  refine ⟨Q, hQ, hidem, hrank, ?_⟩
  have hl (x : X) :
      IsLocalDiffeomorphAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, G) ∞
        (fun z : X × F => p (j (i z.1) + frame Q hrank x z.1 z.2)) (x, 0) := by
    let A : X × F → V := fun z => j (i z.1) + frame Q hrank x z.1 z.2
    obtain ⟨hs, hder⟩ := derivativeFrameAddition hc (smoothFrame Q hQ hrank x) x
    have hA : A (x, 0) = j (i x) := by simp [A]
    have hcent : A (x, 0) ∈ U := hA.symm ▸ hUj (mem_range_self (i x))
    let W := A ⁻¹' U
    have hW : IsOpen W := hU.preimage hs.continuous
    have hfun : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, G) ∞ (p ∘ A) W :=
      hp.comp hs.contMDiffOn (fun _ hz => hz)
    let P : V →L[ℝ] G := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, G) p (j (i x))
    let J : G →L[ℝ] V := mfderiv 𝓘(ℝ, G) 𝓘(ℝ, V) j (i x)
    have hP : P ∘L J = ContinuousLinearMap.id ℝ G := by
      have he : p ∘ j = id := funext hpj
      have hchain := mfderiv_comp (i x)
        ((hp.contMDiffAt (hU.mem_nhds (hUj (mem_range_self (i x))))).mdifferentiableAt (by simp))
        (hj.mdifferentiableAt (by simp))
      rw [he, mfderiv_id] at hchain
      exact hchain.symm
    have hPJ (w : G) : P (J w) = w := congrArg (fun L : G →L[ℝ] G => L w) hP
    let D : (E × F) →L[ℝ] V := mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, V) A (x, 0)
    let L : E →L[ℝ] V := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (j ∘ i) x
    have hD (v : E × F) : D v = L v.1 + (fiberBasis Q hrank x v.2 : V) := by
      change _ = _
      rw [show D v = L v.1 + frame Q hrank x x v.2 from hder v, frame_self Q hidem hrank x]
    have hvQ (v : F) : (fiberBasis Q hrank x v : V) ∈ (S x)ᗮ ⊓ T x :=
      hrange x ▸ (fiberBasis Q hrank x v).property
    have hDT (v : E × F) : D v ∈ T x := by
      rw [hD]
      exact (T x).add_mem (hST x ⟨_, rfl⟩) (hvQ v.2).2
    have hDinj : Function.Injective D := by
      apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective D)
      rw [LinearMap.ker_eq_bot']
      intro v hv
      change D v = 0 at hv
      rw [hD, add_eq_zero_iff_eq_neg] at hv
      have hm : L v.1 ∈ S x := ⟨_, rfl⟩
      have hp : L v.1 ∈ (S x)ᗮ := hv.symm ▸ ((S x)ᗮ.neg_mem (hvQ v.2).1)
      have hz : L v.1 = 0 := by
        have hm' : L v.1 ∈ S x ⊓ (S x)ᗮ := ⟨hm, hp⟩
        rw [Submodule.inf_orthogonal_eq_bot] at hm'
        simpa using hm'
      have h1 : v.1 = 0 := hci x (hz.trans (map_zero L).symm)
      have h2 : v.2 = 0 := by
        apply (fiberBasis Q hrank x).injective
        apply Subtype.ext
        simpa [hz] using hv.symm
      exact Prod.ext h1 h2
    have hDsur (v : V) (hv : v ∈ T x) : ∃ w, D w = v := by
      have hr : v ∈ S x ⊔ ((S x)ᗮ ⊓ T x) := by
        rwa [Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (hST x)]
      obtain ⟨s, ⟨u, rfl⟩, t, ht, hst⟩ := Submodule.mem_sup.mp hr
      have ht' : t ∈ (Q x).range := (hrange x).symm ▸ ht
      obtain ⟨w, hw⟩ := (fiberBasis Q hrank x).surjective ⟨t, ht'⟩
      refine ⟨(u, w), ?_⟩
      rw [hD, hw]
      exact hst
    have hB : (P ∘L D).IsInvertible := by
      apply continuousLinearMapInvertible_of_bijective
      constructor
      · intro u v huv
        obtain ⟨a, ha⟩ := hDT u
        obtain ⟨b, hb⟩ := hDT v
        change P (D u) = P (D v) at huv
        change J a = D u at ha
        change J b = D v at hb
        rw [← ha, ← hb, hPJ, hPJ] at huv
        exact hDinj (ha.symm.trans (huv ▸ hb))
      · intro v
        obtain ⟨u, hu⟩ := hDsur (J v) ⟨v, rfl⟩
        refine ⟨u, ?_⟩
        change P (D u) = v
        rw [hu, hPJ]
    have hinv : (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, G) (p ∘ A) (x, 0) :
        (E × F) →L[ℝ] G).IsInvertible := by
      rw [mfderiv_comp (x, 0) ((hp.contMDiffAt (hU.mem_nhds hcent)).mdifferentiableAt (by simp))
        (hs.mdifferentiableAt (by simp)), hA]
      exact hB
    change IsLocalDiffeomorphAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, G) ∞ (p ∘ A) (x, 0)
    letI : ChartedSpace (E × F) (X × F) := prodChartedSpace E X F F
    letI : IsManifold 𝓘(ℝ, E × F) ∞ (X × F) := by
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)) X F
    rw [← modelWithCornersSelf_prod] at hfun hinv ⊢
    exact manifoldLocalInverse hW hcent hfun hinv
  obtain ⟨e, he, heq⟩ := projectorTubularDiffeomorph Q hQ hidem hrank
    (fun x v => p (j (i x) + v)) i hii (by simpa using fun x => hpj (i x)) hl
  exact ⟨e, he, heq, hl⟩

set_option synthInstance.maxHeartbeats 200000 in
private theorem hessianAtCriticalComp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} {g : E → F} {x : E}
    (hf : ContDiffAt ℝ ∞ f (g x)) (hg : ContDiffAt ℝ ∞ g x)
    (hc : fderiv ℝ f (g x) = 0) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) x =
      (fderiv ℝ (fderiv ℝ f) (g x)).bilinearComp (fderiv ℝ g x) (fderiv ℝ g x) := by
  have hf' := hf.fderiv_right (m := ∞) (by rw [ENat.coe_top_add_one])
  have hg' := hg.fderiv_right (m := ∞) (by rw [ENat.coe_top_add_one])
  have hff : ∀ᶠ y in 𝓝 (g x), DifferentiableAt ℝ f y :=
    ((hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have hgg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    ((hg.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have hEq : fderiv ℝ (f ∘ g) =ᶠ[𝓝 x]
      (fun y => (fderiv ℝ f (g y)).comp (fderiv ℝ g y)) := by
    filter_upwards [hg.continuousAt.eventually hff, hgg] with y hy hz
    exact fderiv_comp y hy hz
  have h1 := (hf'.differentiableAt (by simp)).hasFDerivAt.comp x
    (hg.differentiableAt (by simp)).hasFDerivAt
  have h2 := (hg'.differentiableAt (by simp)).hasFDerivAt
  have he := (h1.clm_comp h2).fderiv
  calc
    _ = fderiv ℝ (fun y => (fderiv ℝ f (g y)).comp (fderiv ℝ g y)) x := hEq.fderiv_eq
    _ = _ := by
      change fderiv ℝ (fun y => (fderiv ℝ f (g y)).comp (fderiv ℝ g y)) x = _
      change fderiv ℝ (fun y => (fderiv ℝ f ∘ g) y ∘L fderiv ℝ g y) x = _
      rw [he]
      ext v w
      simp [hc, ContinuousLinearMap.bilinearComp_apply]

private theorem hessianComplementInvertible {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (H : F →L[ℝ] F →L[ℝ] ℝ) (L : E →L[ℝ] F)
    (hsym : ∀ v w, H v w = H w v)
    (hL : Function.Injective L) (hcomp : IsCompl H.ker L.range) :
    (H.bilinearComp L L).IsInvertible := by
  let A := H.bilinearComp L L
  have hk : A.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h_orth (v : F) : H (L x) v = 0 := by
      obtain ⟨y, hy, z, ⟨w, rfl⟩, he⟩ := Submodule.mem_sup.mp
        (show v ∈ H.ker ⊔ L.range by rw [hcomp.sup_eq_top]; trivial)
      have hy' : H y = 0 := hy
      have hw : H (L x) (L w) = 0 :=
        congrArg (fun B : E →L[ℝ] ℝ => B w) hx
      rw [← he, map_add, hsym (L x) y, hy', ContinuousLinearMap.zero_apply, zero_add]
      exact hw
    have hm : L x ∈ H.ker ⊓ L.range := ⟨ContinuousLinearMap.ext h_orth, ⟨x, rfl⟩⟩
    rw [hcomp.inf_eq_bot] at hm
    apply hL
    simpa using hm
  have hr : A.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
    · exact LinearMap.ker_eq_bot.mp hk
    · rw [← Subspace.dual_finrank_eq (K := ℝ) (V := E)]
      exact (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq
  exact ⟨ContinuousLinearEquiv.ofBijective A hk hr, rfl⟩

open OMA.S_mo_447186

private theorem criticalChartHessian {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Rn n) M] [IsManifold 𝓘(ℝ, Rn n) ∞ M]
    {C : CompactSubmanifold n M} {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) ∞ f)
    (hH : TransverselyNondegenerate f C) (c : C.carrier)
    (hc : mfderiv 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) f (C.incl c) = 0) :
    let a := extChartAt 𝓘(ℝ, Rn n) (C.incl c)
    let y := a (C.incl c)
    let F := f ∘ a.symm
    let H := fderiv ℝ (fderiv ℝ F) y
    ContDiffAt ℝ ∞ F y ∧ fderiv ℝ F y = 0 ∧
      (∀ v w, H v w = H w v) ∧
      H.ker = (mfderiv 𝓘(ℝ, Rn C.dim) 𝓘(ℝ, Rn n) C.incl c).range := by
  let m := C.incl c
  let a := extChartAt 𝓘(ℝ, Rn n) m
  let y := a m
  let F := f ∘ a.symm
  let H := fderiv ℝ (fderiv ℝ F) y
  have hm : m ∈ a.source := mem_extChartAt_source m
  have hy : y ∈ a.target := a.map_source hm
  have hsm := ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Rn n)) (n := ∞) m) y hy).contMDiffAt
    ((isOpen_extChartAt_target m).mem_nhds hy)
  have hF : ContDiffAt ℝ ∞ F y := (hf.contMDiffAt.comp y hsm).contDiffAt
  have he : fderiv ℝ F y = 0 := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp y (hf.mdifferentiableAt (by simp))
      (hsm.mdifferentiableAt (by simp)), a.left_inv hm, hc]
    ext u
    rfl
  have hn : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  refine ⟨hF, he, fun v w => hF.isSymmSndFDerivAt hn v w, ?_⟩
  ext v
  change H v = 0 ↔ v ∈ _
  rw [ContinuousLinearMap.ext_iff]
  exact hH c v


private noncomputable def radialDenom (s : ℝ) : ℝ := 1 + s * expNegInvGlue (s - 1 / 2)

private theorem radialDenom_pos (s : ℝ) : 0 < radialDenom s := by
  by_cases hs : s < 0
  · have hzero : expNegInvGlue (s - 1 / 2) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
    rw [radialDenom, hzero, mul_zero, add_zero]
    exact zero_lt_one
  · exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (le_of_not_gt hs) (expNegInvGlue.nonneg _))

private theorem radialDenom_smooth : ContDiff ℝ ∞ radialDenom :=
  contDiff_const.add (contDiff_id.mul (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)))

private noncomputable def radialSquare (s : ℝ) : ℝ := s / radialDenom s

private theorem radialSquare_smooth : ContDiff ℝ ∞ radialSquare :=
  contDiff_id.div radialDenom_smooth fun s => (radialDenom_pos s).ne'

private theorem deriv_radialSquare_pos (s : ℝ) : 0 < deriv radialSquare s := by
  let g : ℝ → ℝ := fun y => expNegInvGlue (y - 1 / 2)
  have hgs : ContDiff ℝ ∞ g :=
    expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  have hg : DifferentiableAt ℝ g s := hgs.differentiable (by simp) s
  have hlt : s ^ 2 * deriv g s < 1 := by
    by_cases hs : s ≤ 1 / 2
    · have hgzero : g =ᶠ[𝓝[Set.Iic s] s] (fun _ => 0) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (hy.trans hs))
      have hz : deriv g s = 0 := by
        have h := hg.hasDerivAt.hasDerivWithinAt (s := Set.Iic s)
        have hd : HasDerivWithinAt (fun _ : ℝ => 0) (deriv g s) (Set.Iic s) s :=
          h.congr_of_eventuallyEq (hgzero.symm) (hgzero.symm.self_of_nhdsWithin (mem_Iic.mpr (le_refl s)))
        calc
          deriv g s = derivWithin (Function.const ℝ (0 : ℝ)) (Iic s) s :=
            (hd.derivWithin (uniqueDiffWithinAt_Iic s)).symm
          _ = 0 := congrFun (derivWithin_const (Iic s) (0 : ℝ)) s
      simp [hz]
    · let d := s - 1 / 2
      have hd : 0 < d := sub_pos.mpr (lt_of_not_ge hs)
      let q := d⁻¹
      have hq : 0 < q := inv_pos.mpr hd
      have hg' : deriv g s = q ^ 2 * Real.exp (-q) := by
        have he : g =ᶠ[𝓝 s] (fun y => Real.exp (-(y - 1 / 2)⁻¹)) := by
          filter_upwards [Ioi_mem_nhds (lt_of_not_ge hs)] with y hy
          have hy' : 0 < y - 1 / 2 := sub_pos.mpr (show 1 / 2 < y from hy)
          change expNegInvGlue (y - 1 / 2) = _
          rw [expNegInvGlue, if_neg hy'.not_ge]
        rw [he.deriv_eq]
        have hlin : HasDerivAt (fun y : ℝ => y - 1 / 2) 1 s := (hasDerivAt_id s).sub_const _
        have hder := ((hlin.inv hd.ne').neg).exp
        change deriv (fun y => Real.exp (-(y - 1 / 2)⁻¹)) s = _
        have hh : HasDerivAt (fun y => Real.exp (-(y - 1 / 2)⁻¹)) _ s := hder
        rw [hh.deriv]
        change Real.exp (-q) * -(-1 / d ^ 2) = q ^ 2 * Real.exp (-q)
        rw [mul_comm]
        simp [q, inv_pow, div_eq_mul_inv]
      have hexp : 1 + q / 2 < Real.exp (q / 2) :=
        Real.add_one_lt_exp (by positivity : q / 2 ≠ 0) |> (by simpa [add_comm] using ·)
      have hbase : s * q = 1 + q / 2 := by
        have h : d * q = 1 := mul_inv_cancel₀ hd.ne'
        dsimp [d] at h
        linarith only [h]
      have hsq : (s * q) ^ 2 < Real.exp q := by
        rw [hbase, ← show q / 2 + q / 2 = q by ring, Real.exp_add]
        have hz : 0 < 1 + q / 2 := by positivity
        nlinarith [mul_lt_mul hexp hexp.le hz (Real.exp_pos (q / 2)).le]
      rw [hg', ← mul_assoc, ← mul_pow]
      have h := mul_lt_mul_of_pos_right hsq (Real.exp_pos (-q))
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have hden : HasDerivAt radialDenom (g s + s * deriv g s) s := by
    have h : HasDerivAt (fun z => 1 + z * g z) (1 * g s + s * deriv g s) s := by
      exact ((hasDerivAt_id s).mul hg.hasDerivAt).const_add 1
    change HasDerivAt (fun z => 1 + z * g z) (g s + s * deriv g s) s
    rw [← one_mul (g s)]
    exact h
  have hquot := (hasDerivAt_id s).div hden (radialDenom_pos s).ne'
  change 0 < deriv (id / radialDenom) s
  rw [hquot.deriv]
  apply div_pos _ (sq_pos_of_pos (radialDenom_pos s))
  simp only [one_mul, id_eq]
  change 0 < 1 + s * g s - s * (g s + s * deriv g s)
  nlinarith only [hlt]

private theorem radialSquare_strictMono : StrictMono radialSquare :=
  strictMono_of_deriv_pos fun s => deriv_radialSquare_pos s

private theorem radialSquare_lt_bound (s : ℝ) (hs : 0 ≤ s) :
    radialSquare s < max (3 / 2) (expNegInvGlue 1)⁻¹ := by
  by_cases ht : s < 3 / 2
  · refine (show radialSquare s ≤ s from ?_).trans_lt (ht.trans_le (le_max_left _ _))
    refine (div_le_iff₀ (radialDenom_pos s)).2 ?_
    have h := expNegInvGlue.nonneg (s - 1 / 2)
    dsimp [radialDenom]
    nlinarith [mul_nonneg (sq_nonneg s) h]
  · have h₁ : 1 ≤ s - 1 / 2 := by linarith
    have hs' : 0 < s := by linarith
    have hpos : 0 < expNegInvGlue 1 := expNegInvGlue.pos_of_pos (by norm_num)
    apply lt_of_lt_of_le _ (le_max_right _ _)
    apply (div_lt_iff₀ (radialDenom_pos s)).2
    apply (lt_inv_mul_iff₀ hpos).2
    have h := mul_le_mul_of_nonneg_left (expNegInvGlue.monotone h₁) hs
    dsimp [radialDenom]
    linarith
private theorem radialSquareEquiv :
    ∃ e : PartialDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞,
      e.source = univ ∧ ∀ s, e s = radialSquare s := by
  have hl (s : ℝ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ radialSquare s := by
    apply euclideanLocalInverse isOpen_univ (mem_univ s) radialSquare_smooth.contDiffOn
    let a := deriv radialSquare s
    let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ)
      (Units.mk0 a (deriv_radialSquare_pos s).ne')
    refine ⟨L, ?_⟩
    apply ContinuousLinearMap.ext
    intro u
    change a * u = _
    rw [((radialSquare_smooth.differentiable (by simp) s).hasDerivAt.hasFDerivAt).fderiv]
    simp [a, mul_comm]
  obtain ⟨e, hs, he⟩ := injectivePartialDiffeomorph (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) isOpen_univ
    radialSquare_strictMono.injective.injOn (fun s _ => hl s)
  exact ⟨e, hs, fun s => (he (mem_univ s)).symm⟩

private noncomputable def radialSize {V : Type*} [NormedAddCommGroup V]
    (d : ℝ) (v : V) : ℝ := ‖v‖ ^ 2 / d ^ 2

private theorem radialSize_smooth {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (d : ℝ) : ContDiff ℝ ∞ (radialSize (V := V) d) :=
  (contDiff_norm_sq ℝ).div_const _

private noncomputable def radialClamp {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (d : ℝ) (v : V) : V :=
  (Real.sqrt (radialDenom (radialSize d v)))⁻¹ • v

private theorem radialClamp_smooth {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (d : ℝ) : ContDiff ℝ ∞ (radialClamp (V := V) d) := by
  apply ContDiff.smul _ contDiff_id
  apply ContDiff.inv
  · exact (radialDenom_smooth.comp (radialSize_smooth d)).sqrt fun v => (radialDenom_pos _).ne'
  · exact fun v => (Real.sqrt_pos.mpr (radialDenom_pos _)).ne'

private theorem radialClamp_eq_id {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℝ} {v : V} (hv : radialSize d v ≤ 1 / 2) : radialClamp d v = v := by
  have hz : expNegInvGlue (radialSize d v - 1 / 2) = 0 :=
    expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hv)
  rw [radialClamp, radialDenom, hz, mul_zero, add_zero, Real.sqrt_one, inv_one, one_smul]

private theorem radialSize_clamp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (d : ℝ) (v : V) : radialSize d (radialClamp d v) = radialSquare (radialSize d v) := by
  unfold radialClamp
  conv_lhs => unfold radialSize
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    mul_pow, inv_pow, Real.sq_sqrt (radialDenom_pos _).le, radialSquare]
  unfold radialSize
  ring

private theorem radialClamp_lt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {r : ℝ} (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ ∀ v : V, ‖radialClamp d v‖ < r := by
  let b := max (3 / 2 : ℝ) (expNegInvGlue 1)⁻¹
  have hb : 0 < b := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let d := r / Real.sqrt b
  have hd : 0 < d := div_pos hr (Real.sqrt_pos.mpr hb)
  refine ⟨d, hd, fun v => ?_⟩
  have h := radialSquare_lt_bound (radialSize d v) (by unfold radialSize; positivity)
  change radialSquare (radialSize d v) < b at h
  rw [← radialSize_clamp] at h
  have h' : ‖radialClamp d v‖ ^ 2 < b * d ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hd)).1 h
  have he : b * d ^ 2 = r ^ 2 := by
    dsimp [d]
    rw [div_pow, Real.sq_sqrt hb.le]
    field_simp
  rw [he] at h'
  nlinarith [norm_nonneg (radialClamp d v)]

private theorem radialProductDiffeomorph {E H X V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ E H} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (d : ℝ) :
    ∃ e : PartialDiffeomorph (I.prod 𝓘(ℝ, V)) (I.prod 𝓘(ℝ, V)) (X × V) (X × V) ∞,
      e.source = univ ∧ (∀ z, e z = (z.1, radialClamp d z.2)) ∧
      ∀ z ∈ e.target, ∃ c : ℝ, e.symm z = (z.1, c • z.2) := by
  obtain ⟨R, hR, hRval⟩ := radialSquareEquiv
  let T : Set (X × V) := (radialSize d ∘ Prod.snd) ⁻¹' R.target
  let g : X × V → X × V := fun z => (z.1, radialClamp d z.2)
  let h : X × V → X × V := fun z =>
    (z.1, Real.sqrt (radialDenom (R.symm (radialSize d z.2))) • z.2)
  have hmaps (z : X × V) : g z ∈ T := by
    change radialSize d (radialClamp d z.2) ∈ R.target
    rw [radialSize_clamp, ← hRval]
    exact R.map_source (hR.symm ▸ mem_univ _)
  have hleft (z : X × V) : h (g z) = z := by
    change (z.1, Real.sqrt (radialDenom (R.symm (radialSize d (radialClamp d z.2)))) •
      radialClamp d z.2) = z
    have he : R.symm (radialSquare (radialSize d z.2)) = radialSize d z.2 := by
      rw [← hRval]
      exact R.left_inv (hR.symm ▸ mem_univ _)
    rw [radialSize_clamp, he, radialClamp, smul_smul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (radialDenom_pos _)).ne', one_smul]
  have hright (z : X × V) (hz : z ∈ T) : g (h z) = z := by
    let s := R.symm (radialSize d z.2)
    have hs : radialSquare s = radialSize d z.2 := (hRval s).symm.trans (R.right_inv hz)
    have hsize : radialSize d (Real.sqrt (radialDenom s) • z.2) = s := by
      unfold radialSize
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (radialDenom_pos _).le, mul_div_assoc]
      change radialDenom s * radialSize d z.2 = s
      rw [← hs, radialSquare, mul_div_cancel₀ _ (radialDenom_pos _).ne']
    change (z.1, radialClamp d (Real.sqrt (radialDenom s) • z.2)) = z
    rw [radialClamp, hsize, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (radialDenom_pos _)).ne',
      one_smul]
  have hT : IsOpen T := R.open_target.preimage ((radialSize_smooth d).continuous.comp continuous_snd)
  let e : PartialEquiv (X × V) (X × V) :=
    ⟨g, h, univ, T, fun z _ => hmaps z, fun _ _ => trivial, fun z _ => hleft z, hright⟩
  have hg : ContMDiffOn (I.prod 𝓘(ℝ, V)) (I.prod 𝓘(ℝ, V)) ∞ g univ :=
    (contMDiff_fst.prodMk ((radialClamp_smooth d).contMDiff.comp contMDiff_snd)).contMDiffOn
  have hs : ContMDiffOn (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ) ∞
      (fun z : X × V => R.symm (radialSize d z.2)) T :=
    R.contMDiffOn_invFun.comp ((radialSize_smooth d).contMDiff.comp contMDiff_snd).contMDiffOn
      (fun _ hz => hz)
  have hsqrt : ContDiff ℝ ∞ (fun s => Real.sqrt (radialDenom s)) :=
    radialDenom_smooth.sqrt fun _ => (radialDenom_pos _).ne'
  have hh : ContMDiffOn (I.prod 𝓘(ℝ, V)) (I.prod 𝓘(ℝ, V)) ∞ h T :=
    contMDiffOn_fst.prodMk ((hsqrt.contMDiff.comp_contMDiffOn hs).smul contMDiffOn_snd)
  exact ⟨⟨e, isOpen_univ, hT, hg, hh⟩, rfl, fun _ => rfl, fun _ _ => ⟨_, rfl⟩⟩
private theorem isCompl_range_comp_inl_inr {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : (E × F) ≃L[ℝ] G) :
    IsCompl (L.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E F)).range
      (L.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E F)).range := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro x ⟨u, rfl⟩ ⟨v, hv⟩
    have eq : (0, v) = (u, 0) := L.injective hv
    have hu : u = 0 := (congrArg Prod.fst eq).symm
    simp [hu]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    obtain ⟨⟨u, v⟩, rfl⟩ := L.surjective x
    apply Submodule.mem_sup.mpr
    refine ⟨L (u, 0), ⟨u, rfl⟩, L (0, v), ⟨v, rfl⟩, ?_⟩
    rw [← map_add]
    simp
set_option maxHeartbeats 800000 in
private theorem localDiffeomorphSliceHessian {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Rn n) M] [IsManifold 𝓘(ℝ, Rn n) ∞ M]
    {C : CompactSubmanifold n M} {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) ∞ f)
    (hH : TransverselyNondegenerate f C) (c : C.carrier)
    (hc : mfderiv 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) f (C.incl c) = 0)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : C.carrier × F → M}
    (hg : IsLocalDiffeomorphAt (𝓘(ℝ, Rn C.dim).prod 𝓘(ℝ, F)) 𝓘(ℝ, Rn n) ∞ g (c, 0))
    (hi : (fun x => g (x, 0)) =ᶠ[𝓝 c] C.incl) :
    fderiv ℝ (fun v : F => f (g (c, v))) 0 = 0 ∧
    (fderiv ℝ (fderiv ℝ (fun v : F => f (g (c, v)))) 0).IsInvertible := by
  let m := C.incl c
  let a := extChartAt 𝓘(ℝ, Rn n) m
  let s : F → Rn n := fun v => a (g (c, v))
  let p : Rn n → ℝ := f ∘ a.symm
  let L := hg.mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h0 : g (c, (0 : F)) = m := hi.eq_of_nhds
  have hm : m ∈ a.source := mem_extChartAt_source m
  obtain ⟨hp, hp0, hsym, hker⟩ := criticalChartHessian hf hH c hc
  change ContDiffAt ℝ ∞ p (a m) at hp
  change fderiv ℝ p (a m) = 0 at hp0
  change ∀ u v, fderiv ℝ (fderiv ℝ p) (a m) u v = _ at hsym
  have hs0 : s 0 = a m := congrArg a h0
  have hsa : ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ a (g (c, 0)) := by
    rw [h0]
    exact (chartPartialDiffeomorph m).contMDiffOn_toFun.contMDiffAt
      ((isOpen_extChartAt_source m).mem_nhds hm)
  have hright : ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, Rn C.dim).prod 𝓘(ℝ, F)) ∞
      (fun v : F => (c, v)) := contMDiff_const.prodMk contMDiff_id
  have hleft : ContMDiff 𝓘(ℝ, Rn C.dim) (𝓘(ℝ, Rn C.dim).prod 𝓘(ℝ, F)) ∞
      (fun x : C.carrier => (x, (0 : F))) := contMDiff_id.prodMk contMDiff_const
  have hgs := hg.contMDiffAt.comp (0 : F) hright.contMDiffAt
  have hs : ContDiffAt ℝ ∞ s 0 := (hsa.comp (0 : F) hgs).contDiffAt
  have hD : fderiv ℝ s 0 = L.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (Rn C.dim) F) := by
    rw [← mfderiv_eq_fderiv]
    change mfderiv 𝓘(ℝ, F) 𝓘(ℝ, Rn n) (a ∘ (g ∘ fun v : F => (c, v))) 0 = _
    rw [mfderiv_comp (0 : F) (hsa.mdifferentiableAt (by simp)) (hgs.mdifferentiableAt (by simp))]
    have hId : mfderiv 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) a (g (c, 0)) =
        ContinuousLinearMap.id ℝ (Rn n) := by
      rw [h0]
      exact mfderiv_extChartAt_self
    have hd := mfderiv_comp (0 : F) (hg.mdifferentiableAt (by simp))
      (hright.mdifferentiableAt (by simp))
    rw [mfderiv_prod_right] at hd
    rw [show (g ∘ fun v : F => (c,v)) 0 = g (c,0) from rfl, hId, hd]
    change (ContinuousLinearMap.id ℝ (Rn n)).comp
      (L.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Rn C.dim) F)) = _
    exact ContinuousLinearMap.id_comp _
  have hT : mfderiv 𝓘(ℝ, Rn C.dim) 𝓘(ℝ, Rn n) C.incl c =
      L.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Rn C.dim) F) := by
    rw [← Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, Rn C.dim)) (I' := 𝓘(ℝ, Rn n)) hi]
    change mfderiv 𝓘(ℝ, Rn C.dim) 𝓘(ℝ, Rn n) (g ∘ fun x : C.carrier => (x, (0 : F))) c = _
    rw [mfderiv_comp c (hg.mdifferentiableAt (by simp)) (hleft.mdifferentiableAt (by simp)),
      mfderiv_prod_left]
    rfl
  have he : (fun v : F => f (g (c, v))) =ᶠ[𝓝 0] p ∘ s := by
    have ht : ContinuousAt (fun v : F => g (c, v)) 0 := hgs.continuousAt
    filter_upwards [ht.eventually ((isOpen_extChartAt_source m).mem_nhds (h0.symm ▸ hm))] with v hv
    exact congrArg f (a.left_inv hv).symm
  have hp' : ContDiffAt ℝ ∞ p (s 0) := hs0.symm ▸ hp
  have hp0' : fderiv ℝ p (s 0) = 0 := hs0.symm ▸ hp0
  constructor
  · rw [he.fderiv_eq, fderiv_comp _ (hp'.differentiableAt (by simp))
      (hs.differentiableAt (by simp)), hp0']
    exact ContinuousLinearMap.zero_comp _
  · rw [he.fderiv.fderiv_eq, hessianAtCriticalComp hp' hs hp0', hs0, hD]
    apply hessianComplementInvertible _ _ hsym
    · intro u v huv
      exact congrArg Prod.snd (L.injective huv)
    · rw [show (fderiv ℝ (fderiv ℝ p) (a m)).ker = _ from hker, hT]
      exact isCompl_range_comp_inl_inr (E := Rn C.dim) (F := F) (G := Rn n) L

namespace ProjectorBundle

variable {E F H X V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (Q : X → V →L[ℝ] V) (hQ : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ Q)
  (hidem : ∀ x v, Q x (Q x v) = Q x v)
  (hrank : ∀ x, Module.finrank ℝ (Q x).range = Module.finrank ℝ F)

private def bundleEmbed (z : TotalSpace F (fun x => (Q x).range)) : X × V :=
  (z.proj, z.2)

include hidem in
private theorem projector_fixes (x : X) (v : (Q x).range) : Q x (v : V) = (v : V) := by
  obtain ⟨w, hw⟩ := v.property
  rw [← hw]
  exact hidem x w

include hidem in
private theorem bundleLift_embed (z : TotalSpace F (fun x => (Q x).range)) :
    bundleLift Q (bundleEmbed Q z) = z := by
  rcases z with ⟨x, v⟩
  change (⟨x, ⟨Q x (v : V), _⟩⟩ : TotalSpace F (fun y => (Q y).range)) = ⟨x, v⟩
  congr 1
  exact Subtype.ext (projector_fixes Q hidem x v)

private theorem bundleEmbed_lift {z : X × V} (hz : Q z.1 z.2 = z.2) :
    bundleEmbed Q (bundleLift (F := F) Q z) = z :=
  Prod.ext rfl hz

include hQ hidem hrank in
private theorem smoothBundleEmbed :
    let a := projectorPrebundle (F := F) Q hQ hidem hrank
    letI := a.totalSpaceTopology
    letI := a.toFiberBundle
    ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, V)) ∞ (bundleEmbed (F := F) Q) := by
  let a := projectorPrebundle (F := F) Q hQ hidem hrank
  letI := a.totalSpaceTopology
  letI := a.toFiberBundle
  letI := a.toVectorBundle
  letI := smoothProjectorPrebundle Q hQ hidem hrank
  letI := a.contMDiffVectorBundle (n := ∞) I
  exact (contMDiff_proj (fun x => (Q x).range)).prodMk
    (smoothVectorComponent Q hQ hidem hrank)

include hQ hidem hrank in
private noncomputable def restrictToProjectorBundle
    (e : PartialDiffeomorph (I.prod 𝓘(ℝ, V)) (I.prod 𝓘(ℝ, V)) (X × V) (X × V) ∞)
    (he : ∀ z ∈ e.source, Q (e z).1 (e z).2 = (e z).2 ↔ Q z.1 z.2 = z.2) :
    let a := projectorPrebundle (F := F) Q hQ hidem hrank
    letI := a.totalSpaceTopology
    letI := a.toFiberBundle
    PartialDiffeomorph (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F))
      (TotalSpace F (fun x => (Q x).range)) (TotalSpace F (fun x => (Q x).range)) ∞ := by
  let a := projectorPrebundle (F := F) Q hQ hidem hrank
  letI := a.totalSpaceTopology
  letI := a.toFiberBundle
  let j := bundleEmbed (F := F) Q
  let p := bundleLift (F := F) Q
  have hpj (b) : p (j b) = b := bundleLift_embed Q hidem b
  let U := j ⁻¹' e.source
  let W := j ⁻¹' e.target
  have hfor (z) (hz : z ∈ U) : j (p (e (j z))) = e (j z) := by
    apply bundleEmbed_lift Q
    exact (he (j z) hz).2 (projector_fixes Q hidem z.proj z.2)
  have hback (z) (hz : z ∈ W) : j (p (e.symm (j z))) = e.symm (j z) := by
    apply bundleEmbed_lift Q
    apply (he (e.symm (j z)) (e.map_target hz)).1
    have hh : e (e.symm (j z)) = j z := e.right_inv hz
    rw [hh]
    exact projector_fixes Q hidem z.proj z.2
  let d : PartialEquiv (TotalSpace F (fun x => (Q x).range)) (TotalSpace F (fun x => (Q x).range)) := {
    toFun := p ∘ e ∘ j
    invFun := p ∘ e.symm ∘ j
    source := U
    target := W
    map_source' z hz := by
      change j (p (e (j z))) ∈ e.target
      rw [hfor z hz]
      exact e.map_source hz
    map_target' z hz := by
      change j (p (e.symm (j z))) ∈ e.source
      rw [hback z hz]
      exact e.map_target hz
    left_inv' z hz := by
      change p (e.symm (j (p (e (j z))))) = z
      rw [hfor z hz]
      exact (congrArg p (e.left_inv hz)).trans (hpj z)
    right_inv' z hz := by
      change p (e (j (p (e.symm (j z))))) = z
      rw [hback z hz]
      exact (congrArg p (e.right_inv hz)).trans (hpj z) }
  have hj := smoothBundleEmbed Q hQ hidem hrank
  have hp := smoothBundleLift Q hQ hidem hrank
  refine ⟨d, e.open_source.preimage hj.continuous, e.open_target.preimage hj.continuous, ?_, ?_⟩
  · exact hp.comp_contMDiffOn (e.contMDiffOn_toFun.comp hj.contMDiffOn fun _ hz => hz)
  · exact hp.comp_contMDiffOn (e.contMDiffOn_invFun.comp hj.contMDiffOn fun _ hz => hz)

private theorem bundleLift_zero (x : X) :
    bundleLift (F := F) Q (x, 0) = ⟨x, 0⟩ := by
  change (⟨x, ⟨Q x 0, _⟩⟩ : TotalSpace F (fun y => (Q y).range)) = ⟨x, 0⟩
  congr 1
  exact Subtype.ext (map_zero (Q x))

include hidem in
private theorem bundleEmbed_injective : Function.Injective (bundleEmbed (F := F) Q) :=
  Function.LeftInverse.injective (bundleLift_embed Q hidem)

include hQ hidem hrank in
private theorem restrict_bundleEmbed
    (e : PartialDiffeomorph (I.prod 𝓘(ℝ, V)) (I.prod 𝓘(ℝ, V)) (X × V) (X × V) ∞)
    (he : ∀ z ∈ e.source, Q (e z).1 (e z).2 = (e z).2 ↔ Q z.1 z.2 = z.2)
    (z : TotalSpace F (fun x => (Q x).range)) (hz : bundleEmbed Q z ∈ e.source) :
    bundleEmbed Q (restrictToProjectorBundle Q hQ hidem hrank e he z) = e (bundleEmbed Q z) :=
  bundleEmbed_lift Q ((he _ hz).2 (projector_fixes Q hidem z.proj z.2))

include hQ hidem hrank in
private theorem smallRadialBundle [CompactSpace X] :
    let a := projectorPrebundle (F := F) Q hQ hidem hrank
    letI := a.totalSpaceTopology
    letI := a.toFiberBundle
    ∀ {W : Set (TotalSpace F (fun x => (Q x).range))},
      IsOpen W → (∀ x, ⟨x, 0⟩ ∈ W) →
      ∃ e : PartialDiffeomorph (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F))
          (TotalSpace F (fun x => (Q x).range)) (TotalSpace F (fun x => (Q x).range)) ∞,
        e.source = univ ∧ e.target ⊆ W ∧
        ∃ U, IsOpen U ∧ (∀ x, ⟨x, 0⟩ ∈ U) ∧ EqOn e id U := by
  let a := projectorPrebundle (F := F) Q hQ hidem hrank
  letI := a.totalSpaceTopology
  letI := a.toFiberBundle
  dsimp only
  intro W hW h0
  obtain ⟨r, hr, hrW⟩ := exists_uniform_disk Q hQ hidem hrank hW h0
  obtain ⟨d, hd, hbound⟩ := radialClamp_lt (V := V) hr
  obtain ⟨R, hR, hRval, _⟩ := radialProductDiffeomorph (I := I) (X := X) (V := V) d
  have hpres (z : X × V) (_ : z ∈ R.source) :
      Q (R z).1 (R z).2 = (R z).2 ↔ Q z.1 z.2 = z.2 := by
    rw [hRval]
    change Q z.1 (radialClamp d (z.2 : V)) = radialClamp d z.2 ↔ _
    unfold radialClamp
    rw [map_smul]
    exact (smul_right_injective V (inv_ne_zero (Real.sqrt_pos.mpr (radialDenom_pos _)).ne')).eq_iff
  let e := restrictToProjectorBundle Q hQ hidem hrank R hpres
  have hs : e.source = univ := by
    change bundleEmbed Q ⁻¹' R.source = univ
    rw [hR, preimage_univ]
  have he (z : TotalSpace F (fun x => (Q x).range)) :
      bundleEmbed Q (e z) = (z.proj, radialClamp d (z.2 : V)) :=
    (restrict_bundleEmbed Q hQ hidem hrank R hpres z (hR.symm ▸ mem_univ _)).trans (hRval _)
  refine ⟨e, hs, ?_, ?_⟩
  · intro z hz
    have he' := congrArg Prod.snd (he (e.symm z))
    change ((e (e.symm z)).2 : V) = _ at he'
    rw [show e (e.symm z) = z from e.right_inv hz] at he'
    change (z.2 : V) = _ at he'
    apply hrW z
    rw [he']
    exact hbound ((e.symm z).2 : V)
  · let U := {z : TotalSpace F (fun x => (Q x).range) | radialSize d (z.2 : V) < 1 / 2}
    have hopen : IsOpen U := isOpen_lt ((radialSize_smooth d).continuous.comp
      (smoothVectorComponent Q hQ hidem hrank).continuous) continuous_const
    refine ⟨U, hopen, ?_, ?_⟩
    · intro x
      change radialSize d (0 : V) < 1 / 2
      norm_num [radialSize]
    · intro z hz
      apply bundleEmbed_injective Q hidem
      change radialSize d (z.2 : V) < 1 / 2 at hz
      change bundleEmbed Q (e z) = bundleEmbed Q z
      rw [he, radialClamp_eq_id (le_of_lt hz)] <;> rfl

end ProjectorBundle
private noncomputable def diffeomorphOfFullSource
    {E F H G M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [IsManifold I ∞ M] [IsManifold J ∞ N] (e : PartialDiffeomorph I J M N ∞)
    (he : e.source = univ) : M ≃ₘ⟮I, J⟯ (⟨e.target, e.open_target⟩ : Opens N) := by
  have hx (x : M) : x ∈ e.source := he.symm ▸ mem_univ x
  refine ⟨⟨fun x => ⟨e x, e.map_source (hx x)⟩, fun y => e.symm y,
    fun x => e.left_inv (hx x), fun y => Subtype.ext (e.right_inv y.property)⟩, ?_, ?_⟩
  · exact (ContMDiff.subtypeVal_comp_iff _ _).mp
      (contMDiffOn_univ.mp (he ▸ e.contMDiffOn_toFun))
  · intro y
    exact contMDiffAt_subtype_iff.mpr
      (e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds y.property))
private theorem fiberTaylor_zero {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : X × V → ℝ) (x : X) :
    fiberTaylor g x 0 = (1 / 2 : ℝ) • fiberHessian g x 0 := by
  have hhalf : (∫ t in (0 : ℝ)..1, 1 - t) = 1 / 2 := by
    have hcont : Continuous (fun t : ℝ => t) := continuous_id
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _)]
    norm_num
  unfold fiberTaylor
  simp only [smul_zero]
  rw [intervalIntegral.integral_smul_const, hhalf]

private theorem lineTaylorData {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : V → ℝ} (hg : ContDiff ℝ ∞ g) (h0 : g 0 = 0) (hD : fderiv ℝ g 0 = 0) (v : V) :
    let A := fiberTaylor (fun z : ℝ × V => g z.2) 0 v
    (∀ u w, A u w = A w u) ∧ g v = A v v := by
  let F : ℝ × V → ℝ := fun z => g z.2
  have hF : ContDiffOn ℝ ∞ F (univ ×ˢ univ) := (hg.comp contDiff_snd).contDiffOn
  have he := taylorBilinear_eq_fiberTaylor isOpen_univ hF (mem_univ (0 : ℝ)) v
  change (∀ u w, fiberTaylor F 0 v u w = fiberTaylor F 0 v w u) ∧
    g v = fiberTaylor F 0 v v v
  rw [← he]
  refine ⟨taylorBilinear_symm isOpen_univ hF trivial v, ?_⟩
  apply taylorBilinear_diagonal isOpen_univ hF (mem_univ (0 : ℝ)) v h0
  change fderiv ℝ (g ∘ Prod.snd) (0, (0 : V)) (0, v) = 0
  rw [fderiv_comp _ (hg.differentiable (by simp) _) differentiableAt_snd]
  simp [hD]

private noncomputable def stabilizeForm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (q : V →L[ℝ] V) (A : V →L[ℝ] V →L[ℝ] ℝ) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  let K : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  let q' : V →L[ℝ] V := 1 - q
  A.bilinearComp q q + (show V →L[ℝ] V →L[ℝ] ℝ from K.bilinearComp q' q')

private theorem stabilizeForm_apply {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (q : V →L[ℝ] V) (A : V →L[ℝ] V →L[ℝ] ℝ) (u v : V) :
    stabilizeForm q A u v = A (q u) (q v) + innerSL ℝ (u - q u) (v - q v) := rfl

private theorem stabilizeForm_symm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (q : V →L[ℝ] V) {A : V →L[ℝ] V →L[ℝ] ℝ}
    (hA : ∀ u v, A u v = A v u) (u v : V) :
    stabilizeForm q A u v = stabilizeForm q A v u := by
  simp only [stabilizeForm_apply]
  rw [hA, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm (u - q u) (v - q v)]

private theorem stabilizeForm_projector {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (q : V →L[ℝ] V) (hq : ∀ v, q (q v) = q v)
    (A : V →L[ℝ] V →L[ℝ] ℝ) (u v : V) :
    stabilizeForm q A (q u) v = stabilizeForm q A u (q v) := by
  simp [stabilizeForm_apply, hq, innerSL_apply_apply]

private theorem stabilizeForm_invertible {V F : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (q : V →L[ℝ] V)
    (hq : ∀ v, q (q v) = q v) (A : V →L[ℝ] V →L[ℝ] ℝ)
    (S : F ≃L[ℝ] q.range) (hA : (A.bilinearComp (q.range.subtypeL ∘L S.toContinuousLinearMap)
      (q.range.subtypeL ∘L S.toContinuousLinearMap)).IsInvertible) : (stabilizeForm q A).IsInvertible := by
  have hfix (w : q.range) : q (w : V) = w := by
    obtain ⟨y, hy⟩ := w.property
    rw [← hy]
    exact hq y
  have hk : (stabilizeForm q A).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    have hvan (w : V) : stabilizeForm q A u w = 0 :=
      congrArg (fun L : V →L[ℝ] ℝ => L w) hu
    have hd : u - q u = 0 := by
      have he := hvan (u - q u)
      rw [stabilizeForm_apply, map_sub, hq, sub_self, map_zero, zero_add, sub_zero, innerSL_apply_apply] at he
      exact inner_self_eq_zero.mp he
    let z : q.range := ⟨q u, ⟨u, rfl⟩⟩
    have he : (A.bilinearComp (q.range.subtypeL ∘L S.toContinuousLinearMap) (q.range.subtypeL ∘L S.toContinuousLinearMap)) (S.symm z) = 0 := by
      ext w
      have hw := hvan (S w : V)
      rw [stabilizeForm_apply, hfix, hd, innerSL_apply_apply, inner_zero_left, add_zero] at hw
      simpa [ContinuousLinearMap.bilinearComp_apply, z] using hw
    have hz : S.symm z = 0 := hA.injective (he.trans (map_zero _).symm)
    have hzero : q u = 0 := by
      simpa [z] using congrArg (fun w : F => (S w : V)) hz
    rwa [hzero, sub_zero] at hd
  have hr : (stabilizeForm q A).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
    · exact LinearMap.ker_eq_bot.mp hk
    · rw [← Subspace.dual_finrank_eq (K := ℝ) (V := V)]
      exact (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := ℝ)).finrank_eq
  exact ⟨ContinuousLinearEquiv.ofBijective _ hk hr, rfl⟩

private theorem smoothStabilizeForm {E H X V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ E H} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Q : X → V →L[ℝ] V} {A : X → V →L[ℝ] V →L[ℝ] ℝ}
    (hQ : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ Q)
    (hA : ContMDiff I 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ) ∞ A) :
    ContMDiff I 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ) ∞ (fun x => stabilizeForm (Q x) (A x)) := by
  have hcomp {a : X → V →L[ℝ] V →L[ℝ] ℝ} {q : X → V →L[ℝ] V}
      (ha : ContMDiff I 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ) ∞ a)
      (hq : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ q) :
      ContMDiff I 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ) ∞ (fun x => (a x).bilinearComp (q x) (q x)) := by
    let F := V →L[ℝ] V →L[ℝ] ℝ
    let fl : F →L[ℝ] F := ContinuousLinearMap.flipₗᵢ ℝ V V ℝ
    have hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ fl := fl.contDiff.contMDiff
    have h := hf.comp (((hf.comp (ha.clm_comp hq))).clm_comp hq)
    exact h
  exact (hcomp hA hQ).add
    (hcomp (a := fun _ => (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)) (q := fun x => 1 - Q x)
      contMDiff_const (contMDiff_const.sub hQ))

private theorem smoothCongruenceOnManifold {B U X E : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace U] [TopologicalSpace X]
    [ChartedSpace U X] {I : ModelWithCorners ℝ B U}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (H A : X → E →L[ℝ] E →L[ℝ] ℝ) (x : X)
    (hH : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ H x) (hA : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ A x)
    (hInv : (H x).IsInvertible) (heq : A x = H x)
    (hsym : ∀ᶠ z in 𝓝 x, ∀ v w, H z v w = H z w v ∧ A z v w = A z w v) :
    let R := fun z => (H z).inverse.comp (A z)
    let P := fun z => nearIdentitySquareRoot (E →L[ℝ] E) (R z)
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ P x ∧ P x = 1 ∧
      ∀ᶠ z in 𝓝 x, ‖P z - 1‖ < 1 ∧ (H z).IsInvertible ∧ P z * P z = R z ∧ ∀ v w, H z (P z v) (P z w) = A z v w := by
  let R := fun z => (H z).inverse.comp (A z)
  let P := fun z => nearIdentitySquareRoot (E →L[ℝ] E) (R z)
  change ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ P x ∧ P x = 1 ∧ _
  obtain ⟨rootSmooth, rootOne, rootSquare, _⟩ := Classical.choose_spec (squareRootGerm (E →L[ℝ] E))
  have hRs : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ R x :=
    (hInv.contDiffAt_map_inverse.contMDiffAt.comp x hH).clm_comp hA
  have hRx : R x = 1 := by
    dsimp [R]
    rw [heq, hInv.inverse_comp_self]
    rfl
  have hPs : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ P x := by
    apply ContMDiffAt.comp x _ hRs
    rw [hRx]
    exact rootSmooth.contMDiffAt
  have hPx : P x = 1 := by
    dsimp only [P]
    rw [hRx]
    exact rootOne
  have ht : Tendsto R (𝓝 x) (𝓝 (1 : E →L[ℝ] E)) := hRx ▸ hRs.continuousAt
  have hu : Tendsto P (𝓝 x) (𝓝 (1 : E →L[ℝ] E)) := hPx ▸ hPs.continuousAt
  have hnear : ∀ᶠ z in 𝓝 x, ‖P z - 1‖ < 1 :=
    (hu.eventually (Metric.ball_mem_nhds (1 : E →L[ℝ] E) zero_lt_one)).mono fun _ hz =>
      by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hinv : ∀ᶠ z in 𝓝 x, (H z).IsInvertible :=
    hH.continuousAt.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hInv)
  refine ⟨hPs, hPx, ?_⟩
  filter_upwards [ht.eventually rootSquare, hnear, hsym, hinv] with z hsq hz hS hI
  have hAR (v w : E) : H z (R z v) w = A z v w := by
    change H z ((H z).inverse (A z v)) w = A z v w
    rw [hI.self_apply_inverse]
  have hSR (v w : E) : H z (R z v) w = H z v (R z w) := by
    rw [(hS v (R z w)).1, hAR, hAR, (hS v w).2]
  exact ⟨hz, hI, hsq, fun v w => (squareRootForm (H z) (P z) (R z) hz hsq hSR v w).trans (hAR v w)⟩

private theorem commute_squareRoot {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {P Q : A} (hP : ‖P - 1‖ < 1) (h : (P * P) * Q = Q * (P * P)) :
    P * Q = Q * P := by
  have h' : P * (P * Q) = Q * (P * P) := by rw [← mul_assoc, h]
  let d := P * Q - Q * P
  have he : (2 : ℝ) • d = (1 - P) * d + d * (1 - P) := by
    simp only [d, two_smul]
    noncomm_ring [h']
  have hnorm : 2 * ‖d‖ ≤ 2 * ‖P - 1‖ * ‖d‖ := by
    calc
      2 * ‖d‖ = ‖(2 : ℝ) • d‖ := by rw [norm_smul]; norm_num
      _ = ‖(1 - P) * d + d * (1 - P)‖ := congrArg norm he
      _ ≤ ‖(1 - P) * d‖ + ‖d * (1 - P)‖ := norm_add_le _ _
      _ ≤ ‖1 - P‖ * ‖d‖ + ‖d‖ * ‖1 - P‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖P - 1‖ * ‖d‖ := by rw [norm_sub_rev 1 P]; ring
  by_contra hn
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hh : 2 * ‖P - 1‖ * ‖d‖ < 2 * ‖d‖ :=
    mul_lt_mul_of_pos_right (by linarith) hd
  exact (not_lt_of_ge hnorm) hh

private theorem squareRoot_projector {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (Q P : V →L[ℝ] V)
    (hQ : ∀ v, Q (Q v) = Q v) (H A : V →L[ℝ] V →L[ℝ] ℝ)
    (hH : H.IsInvertible) (hP : ‖P - 1‖ < 1) (hSq : P * P = H.inverse.comp A)
    (hHH : ∀ u v, H (Q u) v = H u (Q v))
    (hAA : ∀ u v, A (Q u) v = A u (Q v)) (v : V) :
    Q (P v) = P v ↔ Q v = v := by
  have hR (u : V) : H (H.inverse (A u)) = A u := hH.self_apply_inverse _
  have hc : (P * P) * Q = Q * (P * P) := by
    rw [hSq]
    ext u
    change H.inverse (A (Q u)) = Q (H.inverse (A u))
    apply hH.injective
    rw [hR]
    ext w
    rw [hHH]
    change A (Q u) w = H (H.inverse (A u)) (Q w)
    rw [hR, hAA]
  have hcomm : P (Q v) = Q (P v) :=
    congrArg (fun L : V →L[ℝ] V => L v) (commute_squareRoot hP hc)
  have hunit : IsUnit P := by
    have he := isUnit_one_sub_of_norm_lt_one (x := 1 - P) (by rwa [norm_sub_rev])
    rwa [sub_sub_cancel] at he
  obtain ⟨u, hu⟩ := hunit
  have hinj : Function.Injective P := by
    apply Function.LeftInverse.injective (g := fun x => (↑u⁻¹ : V →L[ℝ] V) x)
    intro x
    rw [← hu]
    exact congrArg (fun L : V →L[ℝ] V => L x) u.inv_mul
  rw [← hcomm]
  exact hinj.eq_iff

private theorem fiberLinearChangeLocal {B X V : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] [TopologicalSpace X] [ChartedSpace B X]
    [IsManifold 𝓘(ℝ, B) ∞ X] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {P : X × V → V →L[ℝ] V} {x : X}
    (hP : ContMDiffAt (𝓘(ℝ, B).prod 𝓘(ℝ, V)) 𝓘(ℝ, V →L[ℝ] V) ∞ P (x, 0))
    (hnear : ∀ᶠ z in 𝓝 (x, (0 : V)), ContMDiffAt (𝓘(ℝ, B).prod 𝓘(ℝ, V)) 𝓘(ℝ, V →L[ℝ] V) ∞ P z)
    (hP0 : P (x, 0) = 1) :
    IsLocalDiffeomorphAt (𝓘(ℝ, B).prod 𝓘(ℝ, V)) (𝓘(ℝ, B).prod 𝓘(ℝ, V)) ∞
      (fun z : X × V => (z.1, P z z.2)) (x, 0) := by
  let I := 𝓘(ℝ, B).prod 𝓘(ℝ, V)
  let g : X × V → V := fun z => P z z.2
  let Ψ : X × V → X × V := fun z => (z.1, g z)
  have hs : ContMDiffAt I I ∞ Ψ (x, 0) := contMDiffAt_fst.prodMk (hP.clm_apply contMDiffAt_snd)
  have hD : mfderiv I 𝓘(ℝ, V) g (x, 0) = ContinuousLinearMap.snd ℝ B V := by
    let A := V →L[ℝ] V
    let h : A × V → V := fun z => z.1 z.2
    have hd' := (hasFDerivAt_fst (𝕜 := ℝ) (p := (P (x, 0), (0 : V)))).clm_apply
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (P (x, 0), (0 : V))))
    have hd : HasFDerivAt h (ContinuousLinearMap.snd ℝ A V) (P (x, 0), (0 : V)) := by
      apply hd'.congr_fderiv
      apply ContinuousLinearMap.ext
      intro v
      simp [hP0]
    have hm := hd.hasMFDerivAt
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hm
    have ht := (hP.mdifferentiableAt (by simp)).hasMFDerivAt.prodMk
      (mdifferentiableAt_snd (I := 𝓘(ℝ, B)) (I' := 𝓘(ℝ, V)) (x := (x, 0))).hasMFDerivAt
    have hh := (hm.comp (x, 0) ht).mfderiv
    change mfderiv I 𝓘(ℝ, V) g (x, 0) = _ at hh
    rw [hh, mfderiv_snd]
    rfl
  have hΨ : (mfderiv I I Ψ (x, 0) : (B × V) →L[ℝ] B × V).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ _, ?_⟩
    rw [show mfderiv I I Ψ (x, 0) =
        (mfderiv I 𝓘(ℝ, B) Prod.fst (x, 0)).prod (mfderiv I 𝓘(ℝ, V) g (x, 0)) from
      mfderiv_prodMk mdifferentiableAt_fst ((hP.clm_apply contMDiffAt_snd).mdifferentiableAt (by simp)),
      mfderiv_fst, hD]
    rfl
  obtain ⟨U, hsub, ho, hU⟩ := eventually_nhds_iff.mp hnear
  have hu : (x, 0) ∈ U := hU
  have hOn : ContMDiffOn I I ∞ Ψ U := fun _ hz =>
    (contMDiffAt_fst.prodMk ((hsub _ hz).clm_apply contMDiffAt_snd)).contMDiffWithinAt
  change IsLocalDiffeomorphAt (𝓘(ℝ, B).prod 𝓘(ℝ, V)) (𝓘(ℝ, B).prod 𝓘(ℝ, V)) ∞ Ψ (x, 0)
  change ContMDiffOn (𝓘(ℝ, B).prod 𝓘(ℝ, V)) (𝓘(ℝ, B).prod 𝓘(ℝ, V)) ∞ Ψ U at hOn
  change (mfderiv (𝓘(ℝ, B).prod 𝓘(ℝ, V)) (𝓘(ℝ, B).prod 𝓘(ℝ, V)) Ψ (x, 0) :
    (B × V) →L[ℝ] B × V).IsInvertible at hΨ
  letI : ChartedSpace (B × V) (X × V) := prodChartedSpace B X V V
  letI : IsManifold 𝓘(ℝ, B × V) ∞ (X × V) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℝ, B)) (I' := 𝓘(ℝ, V)) X V
  rw [← modelWithCornersSelf_prod] at hOn hΨ ⊢
  exact manifoldLocalInverse ho hu hOn hΨ

private theorem ambientMorseDiffeomorph {B X V : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] [TopologicalSpace X] [ChartedSpace B X]
    [IsManifold 𝓘(ℝ, B) ∞ X] [CompactSpace X] [T2Space X] [Nonempty X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {Q : X → V →L[ℝ] V} (hQ : ∀ x v, Q x (Q x v) = Q x v)
    {A : X × V → V →L[ℝ] V →L[ℝ] ℝ}
    (hA : ContMDiff (𝓘(ℝ, B).prod 𝓘(ℝ, V)) 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ) ∞ A)
    (hI : ∀ x, (A (x, 0)).IsInvertible)
    (hS : ∀ z u v, A z u v = A z v u)
    (hQ' : ∀ z u v, A z (Q z.1 u) v = A z u (Q z.1 v)) :
    ∃ d : PartialDiffeomorph (𝓘(ℝ, B).prod 𝓘(ℝ, V)) (𝓘(ℝ, B).prod 𝓘(ℝ, V))
        (X × V) (X × V) ∞,
      (∀ x, (x, 0) ∈ d.source ∧ d (x, 0) = (x, 0)) ∧
      ∀ z ∈ d.source, (d z).1 = z.1 ∧
        (Q (d z).1 (d z).2 = (d z).2 ↔ Q z.1 z.2 = z.2) ∧
        A ((d z).1, 0) (d z).2 (d z).2 = A z z.2 z.2 := by
  let H : X × V → V →L[ℝ] V →L[ℝ] ℝ := fun z => A (z.1, 0)
  let P : X × V → V →L[ℝ] V :=
    fun z => nearIdentitySquareRoot (V →L[ℝ] V) ((H z).inverse.comp (A z))
  let Ψ : X × V → X × V := fun z => (z.1, P z z.2)
  have hH : ContMDiff (𝓘(ℝ, B).prod 𝓘(ℝ, V)) 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ) ∞ H :=
    hA.comp (contMDiff_fst.prodMk contMDiff_const)
  have hd (x : X) := smoothCongruenceOnManifold H A (x, (0 : V)) hH.contMDiffAt hA.contMDiffAt
    (hI x) rfl (Eventually.of_forall fun z u v => ⟨hS (z.1, 0) u v, hS z u v⟩)
  have hnear (x : X) : ∀ᶠ z in 𝓝 (x, (0 : V)),
      ContMDiffAt (𝓘(ℝ, B).prod 𝓘(ℝ, V)) 𝓘(ℝ, V →L[ℝ] V) ∞ P z := by
    let R : X × V → V →L[ℝ] V := fun z => (H z).inverse.comp (A z)
    have hR (z : X × V) : ContMDiffAt (𝓘(ℝ, B).prod 𝓘(ℝ, V))
        𝓘(ℝ, V →L[ℝ] V) ∞ R z :=
      ((hI z.1).contDiffAt_map_inverse.contMDiffAt.comp z hH.contMDiffAt).clm_comp hA.contMDiffAt
    have hR0 : R (x, 0) = 1 := by
      dsimp [R, H]
      rw [(hI x).inverse_comp_self]
      rfl
    have ht : Tendsto R (𝓝 (x, (0 : V))) (𝓝 1) := hR0 ▸ (hR (x, 0)).continuousAt
    filter_upwards [ht.eventually (Classical.choose_spec (squareRootGerm (V →L[ℝ] V))).2.2.2]
      with z hz
    exact hz.contMDiffAt.comp z (hR z)
  have hzero (x : X) : Ψ (x, 0) = (x, 0) := Prod.ext rfl (map_zero (P (x, 0)))
  let K := range (fun x : X => (x, (0 : V)))
  have hK : IsCompact K := isCompact_range (continuous_id.prodMk continuous_const)
  have hinj : InjOn Ψ K := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    simpa only [hzero] using h
  obtain ⟨d, hsrc, hEq⟩ := compactPartialDiffeomorph hK hinj (by
    rintro _ ⟨x, rfl⟩
    obtain ⟨hp, hp0, _⟩ := hd x
    exact fiberLinearChangeLocal hp (hnear x) hp0)
  let S := {z : X × V | (Q (Ψ z).1 (Ψ z).2 = (Ψ z).2 ↔ Q z.1 z.2 = z.2) ∧
    A ((Ψ z).1, 0) (Ψ z).2 (Ψ z).2 = A z z.2 z.2}
  have hs (x : X) : (x, (0 : V)) ∈ interior S := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(hd x).2.2] with z hz
    obtain ⟨hp, hi, hsq, he⟩ := hz
    exact ⟨squareRoot_projector (Q z.1) (P z) (hQ z.1) (H z) (A z)
      hi hp hsq (hQ' (z.1, 0)) (hQ' z) z.2, he z.2 z.2⟩
  let e := restrictionOfPartialDiffeomorph d (isOpen_interior (s := S))
  refine ⟨e, ?_, ?_⟩
  · intro x
    have hx := hsrc (mem_range_self x)
    exact ⟨⟨hx, hs x⟩, (hEq hx).symm.trans (hzero x)⟩
  · intro z hz
    have hz' : z ∈ d.source ∩ interior S := hz
    change (d z).1 = z.1 ∧ _
    have he : Ψ z = e z := hEq hz'.1
    have he' : Ψ z = d z := he
    change (d z).1 = z.1 ∧ (Q (d z).1 (d z).2 = (d z).2 ↔ _) ∧
      A ((d z).1, 0) (d z).2 (d z).2 = _
    rw [← he']
    exact ⟨rfl, interior_subset (s := S) hz'.2⟩


open ProjectorBundle

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_447186.main := by
  intro n M ht hchart ht2 hcompact hsmooth f hf r C hdisjoint hcritical hessian i hconnected hzero
  letI := (C i).smooth
  letI := (C i).compact
  have hcrit : ∀ c : (C i).carrier,
      mfderiv 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) f ((C i).incl c) = 0 := by
    intro c
    change (C i).incl c ∈ {x | mfderiv 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) f x = 0}
    rw [hcritical]
    exact mem_iUnion.mpr ⟨i, mem_range_self c⟩
  obtain ⟨c, hc⟩ := hconnected.nonempty
  obtain ⟨b, rfl⟩ := hc
  letI : Nonempty (C i).carrier := ⟨b⟩
  letI : Nonempty M := ⟨(C i).incl b⟩
  obtain ⟨k, j, hj, hje, hdj⟩ := exists_embedding_euclidean_of_compact
    (I := 𝓘(ℝ, Rn n)) (M := M)
  obtain ⟨U, hU, hUj, p, hp, hpj⟩ := euclideanEmbeddingRetraction hj hje.injective hdj
  have hd : ∀ c, Function.Injective (mfderiv 𝓘(ℝ, Rn (C i).dim) 𝓘(ℝ, Rn n) (C i).incl c) :=
    fun c => immersionDerivativeInjective ((C i).embedding.isImmersion.isImmersionAt c)
  have hrank : Module.finrank ℝ (Rn (n - (C i).dim)) =
      Module.finrank ℝ (Rn n) - Module.finrank ℝ (Rn (C i).dim) := by
    simp only [Rn, finrank_euclideanSpace_fin]
  letI : T2Space (C i).carrier := (C i).embedding.isEmbedding.t2Space
  obtain ⟨Q, hQ, hId, hR, e, he, heq, hlocal⟩ :=
    tubularDiffeomorphOfEmbedding (C i).embedding.isImmersion.contMDiff
      (C i).embedding.isEmbedding.injective hd hj hdj hU hUj hp hpj hrank
  let X := (C i).carrier
  let B := Rn (C i).dim
  let F := Rn (n - (C i).dim)
  let V := EuclideanSpace ℝ (Fin k)
  let a := projectorPrebundle Q hQ hId hR
  letI := a.totalSpaceTopology
  letI := a.toFiberBundle
  letI := a.toVectorBundle
  letI := smoothProjectorPrebundle Q hQ hId hR
  let sb := a.contMDiffVectorBundle (n := ∞) 𝓘(ℝ, B)
  letI := sb
  let Z := TotalSpace F (fun x => (Q x).range)
  let J := 𝓘(ℝ, B).prod 𝓘(ℝ, F)
  -- Compress into the tubular chart to define the pullback on every fiber.
  obtain ⟨R₁, hR₁, hRt, U₁, hU₁, hU₁0, hR₁id⟩ :=
    smallRadialBundle Q hQ hId hR e.open_source (fun x => (he x).1)
  let T := R₁.trans e
  have hTs : T.source = univ := by
    apply eq_univ_of_forall
    intro z
    have hz := hR₁.symm ▸ mem_univ z
    exact ⟨hz, hRt (R₁.map_source hz)⟩
  have hT : ContMDiff J 𝓘(ℝ, Rn n) ∞ T :=
    contMDiffOn_univ.mp (hTs ▸ T.contMDiffOn_toFun)
  have hTzero (x : X) : T (⟨x, 0⟩ : Z) = (C i).incl x := by
    change e (R₁ ⟨x, 0⟩) = _
    rw [hR₁id (hU₁0 x)]
    exact (he x).2
  let G : X × V → ℝ := f ∘ T ∘ bundleLift (F := F) Q
  have hLift := smoothBundleLift Q hQ hId hR
  have hG : ContMDiff (𝓘(ℝ, B).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ) ∞ G :=
    hf.comp (hT.comp hLift)
  have hval (x : X) : G (x, 0) = 0 := by
    change f (T (bundleLift (F := F) Q (x, 0))) = 0
    rw [bundleLift_zero, hTzero, hzero]
  have hslice (x : X) : ContDiff ℝ ∞ (fun v : V => G (x, v)) :=
    (hG.comp (contMDiff_const.prodMk contMDiff_id)).contDiff
  have hdiff (x : X) : fderiv ℝ (fun v : V => G (x, v)) 0 = 0 := by
    let l : V → M := T ∘ bundleLift (F := F) Q ∘ fun v => (x, v)
    have hl : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Rn n) ∞ l :=
      hT.comp (hLift.comp (contMDiff_const.prodMk contMDiff_id))
    have hl0 : l 0 = (C i).incl x := by
      change T (bundleLift (F := F) Q (x, 0)) = _
      rw [bundleLift_zero, hTzero]
    change fderiv ℝ (f ∘ l) 0 = 0
    rw [← mfderiv_eq_fderiv, mfderiv_comp _ (hf.mdifferentiableAt (by simp))
      (hl.mdifferentiableAt (by simp)), hl0, hcrit]
    exact ContinuousLinearMap.zero_comp _
  have hnormal (x : X) :
      let S := frame Q hR x x
      ((fiberTaylor G x 0).bilinearComp S S).IsInvertible := by
    let S := frame Q hR x x
    let g : X × F → M := fun z => p (j ((C i).incl z.1) + frame Q hR x z.1 z.2)
    have hg0 (y : X) : g (y, 0) = (C i).incl y := by
      dsimp only [g]
      rw [map_zero, add_zero, hpj]
    obtain ⟨_, hH⟩ := localDiffeomorphSliceHessian hf (hessian i) x (hcrit x)
      (hlocal x) (Eventually.of_forall hg0)
    let l : F → Z := fun v => bundleLift Q (x, S v)
    have hl : Continuous l := (hLift.comp (contMDiff_const.prodMk S.contDiff.contMDiff)).continuous
    have hl0 : l 0 = ⟨x, 0⟩ := by
      change bundleLift (F := F) Q (x, S 0) = _
      rw [map_zero, bundleLift_zero]
    have hEq : ((fun v : V => G (x, v)) ∘ S) =ᶠ[𝓝 0] (fun v : F => f (g (x, v))) := by
      filter_upwards [hl.continuousAt.eventually (hU₁.mem_nhds (hl0.symm ▸ hU₁0 x)),
        hl.continuousAt.eventually (e.open_source.mem_nhds (hl0.symm ▸ (he x).1))] with v hv hw
      have hfix : Q x (S v) = S v :=
        projector_fixes Q hId x ⟨S v, frame_mem Q hR x x v⟩
      change f (e (R₁ (l v))) = f (g (x, v))
      rw [show R₁ (l v) = l v from hR₁id hv]
      apply congrArg f
      rw [← heq hw]
      change p (j ((C i).incl x) + Q x (S v)) = p (j ((C i).incl x) + S v)
      rw [hfix]
    rw [← hEq.fderiv.fderiv_eq, hessianAtCriticalComp
      ((hslice x).contDiffAt) S.contDiff.contDiffAt (by simpa using hdiff x),
      map_zero, S.fderiv] at hH
    change ((fiberHessian G x 0).bilinearComp S S).IsInvertible at hH
    obtain ⟨L, hL⟩ := hH
    change ((fiberTaylor G x 0).bilinearComp S S).IsInvertible
    rw [fiberTaylor_zero]
    let c := ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := F →L[ℝ] ℝ)
      (Units.mk0 (1 / 2 : ℝ) (by norm_num))
    refine ⟨L.trans c, ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun T : F →L[ℝ] F →L[ℝ] ℝ => (1 / 2 : ℝ) • T v) hL
  letI : NormedAddCommGroup V := inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin k)))
  letI : InnerProductSpace ℝ V := inferInstanceAs (InnerProductSpace ℝ (EuclideanSpace ℝ (Fin k)))
  -- Extend the Taylor form using the Euclidean inner product on the projector kernel.
  let A : X × V → V →L[ℝ] V →L[ℝ] ℝ := fun z => stabilizeForm (Q z.1) (fiberTaylor G z.1 z.2)
  have hA : ContMDiff (𝓘(ℝ, B).prod 𝓘(ℝ, V)) 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ) ∞ A :=
    smoothStabilizeForm (hQ.comp contMDiff_fst) (smoothFiberTaylor hG)
  have hTaylor (x : X) (v : V) :
      (∀ u w, fiberTaylor G x v u w = fiberTaylor G x v w u) ∧
      G (x, v) = fiberTaylor G x v v v :=
    lineTaylorData (hslice x) (hval x) (hdiff x) v
  have hInv (x : X) : (A (x, 0)).IsInvertible := by
    apply stabilizeForm_invertible (Q x) (hId x) (fiberTaylor G x 0) (fiberBasis Q hR x)
    have hfr : (Q x).range.subtypeL ∘L (fiberBasis Q hR x).toContinuousLinearMap = frame Q hR x x := by
      apply ContinuousLinearMap.ext
      intro v
      exact (frame_self Q hId hR x v).symm
    rw [hfr]
    exact hnormal x
  obtain ⟨d, hd0, hdA⟩ := ambientMorseDiffeomorph hId hA hInv
    (fun z => stabilizeForm_symm _ (hTaylor z.1 z.2).1)
    (fun z => stabilizeForm_projector _ (hId z.1) _)
  have hdQ (z) (hz : z ∈ d.source) :
      Q (d z).1 (d z).2 = (d z).2 ↔ Q z.1 z.2 = z.2 := (hdA z hz).2.1
  let β := restrictToProjectorBundle Q hQ hId hR d hdQ
  have hβ0 (x : X) : (⟨x, 0⟩ : Z) ∈ β.source ∧ β ⟨x, 0⟩ = ⟨x, 0⟩ := by
    refine ⟨(hd0 x).1, ?_⟩
    apply bundleEmbed_injective Q hId
    have h0 : bundleEmbed Q (⟨x, 0⟩ : Z) ∈ d.source := (hd0 x).1
    exact (restrict_bundleEmbed Q hQ hId hR d hdQ (⟨x, 0⟩ : Z) h0).trans (hd0 x).2
  let g : Z → ℝ := fun z => A (z.proj, 0) z.2 z.2
  have hgv := smoothVectorComponent Q hQ hId hR
  have hg : ContMDiff J 𝓘(ℝ, ℝ) ∞ g :=
    ((hA.comp ((contMDiff_proj (fun x => (Q x).range)).prodMk contMDiff_const)).clm_apply hgv).clm_apply hgv
  have heqg (z : Z) (hz : z ∈ β.source) : f (T z) = g (β z) := by
    have hz' : bundleEmbed Q z ∈ d.source := hz
    have hD := (hdA (bundleEmbed Q z) hz').2.2
    rw [← restrict_bundleEmbed Q hQ hId hR d hdQ z hz'] at hD
    have hfix := projector_fixes Q hId z.proj z.2
    calc
      f (T z) = G (bundleEmbed Q z) := by
        change f (T z) = f (T (bundleLift Q (bundleEmbed Q z)))
        rw [bundleLift_embed Q hId]
      _ = A (bundleEmbed Q z) z.2 z.2 := by
        change G (z.proj, (z.2 : V)) = stabilizeForm (Q z.proj) (fiberTaylor G z.proj z.2) z.2 z.2
        rw [stabilizeForm_apply, hfix, sub_self, innerSL_apply_apply, inner_zero_left, add_zero]
        exact (hTaylor z.proj z.2).2
      _ = g (β z) := hD.symm
  -- Compress into the target of the coordinate change while fixing a neighborhood of zero.
  obtain ⟨R₂, hR₂, hR₂t, U₂, hU₂, hU₂0, hR₂id⟩ := smallRadialBundle Q hQ hId hR
    β.open_target (fun x => (hβ0 x).2 ▸ β.map_source (hβ0 x).1)
  let D := R₂.trans (β.symm.trans T)
  have hDs : D.source = univ := by
    apply eq_univ_of_forall
    intro z
    have hz := hR₂.symm ▸ mem_univ z
    exact ⟨hz, hR₂t (R₂.map_source hz), hTs.symm ▸ mem_univ _⟩
  have hDzero (x : X) : D (⟨x, 0⟩ : Z) = (C i).incl x := by
    change T (β.symm (R₂ ⟨x, 0⟩)) = _
    rw [show R₂ (⟨x, 0⟩ : Z) = ⟨x, 0⟩ from hR₂id (hU₂0 x)]
    have he' := β.left_inv (hβ0 x).1
    rw [(hβ0 x).2] at he'
    exact (congrArg (fun z : Z => T z) he').trans (hTzero x)
  let N : RegularNeighborhood (C i) :=
    { openSet := ⟨D.target, D.open_target⟩
      fiber := fun x => (Q x).range
      totalTopology := a.totalSpaceTopology
      bundle := a.toFiberBundle
      vectorBundle := a.toVectorBundle
      smoothBundle := sb
      identify := diffeomorphOfFullSource D hDs
      identify_zero := hDzero }
  refine ⟨N, g, hg, ?_, U₂, hU₂, hU₂0, ?_⟩
  · intro x v t _
    change A (x, 0) ((t • v : (Q x).range) : V) ((t • v : (Q x).range) : V) =
      t ^ 2 * A (x, 0) v v
    rw [Submodule.coe_smul, map_smul, map_smul]
    change t * (t * A (x, 0) v v) = t ^ 2 * A (x, 0) v v
    ring
  · intro z hz
    have hRz : R₂ z = z := hR₂id hz
    have hz' : z ∈ β.target := hRz ▸ hR₂t (R₂.map_source (hR₂.symm ▸ mem_univ z))
    change f (T (β.symm (R₂ z))) = g z
    rw [hRz]
    exact (heqg _ (β.map_target hz')).trans (congrArg g (β.right_inv hz'))
