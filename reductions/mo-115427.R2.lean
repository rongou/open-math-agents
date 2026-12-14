import OMAStatements.S_mo_115427

-- Reduction mo-115427.R2 of PDE with the Jacobian Determinant
-- Credit: @Eloitor
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
We prove an exact finite-sum result in arbitrary dimension and on every
connected open set. In particular dimension one is unconditional.

First represent the datum as the divergence of a compactly supported field.
On a ball this follows by averaging transport along segments, and the quotient
by such divergences lets us glue via connectedness. Each coordinate derivative
is one Jacobian after a cutoff. We prove a separate radial construction for
localizing a global solution if the support is visible from a point.

There are two hypotheses. H1 asks for the sphere theorem on a sum of two
exact top forms, written using the two stereographic charts. We flatten
the output near infinity and prove the resulting map has compact support.
H2 is a finite open cover condition for localization on general domains.

Here are proposed arguments for the two hypotheses, not formalized below.

For H1 extend each unit-ball map by zero to the sphere. Its pullback of
volume is exact, with primitive the first component times the wedge of
the differentials of all remaining components. The sum is exact as well.
If nonzero it has both signs, so apply Gromov and Eliashberg (1973),
Theorem 1.2.2 case 1 with constant initial map from the stably parallelizable
sphere to Euclidean space. Use opposite stereographic charts. The zero sum
has a constant solution.

For H2 enclose a compact connected carrier of K in U (finitely many closed
balls linked by paths) in the interior of a large cube of half-side greater
than R. Triangulate finely and cone the boundary out to infinity to get a
triangulated sphere. Mark the top simplices meeting the carrier black.
Their union B is compact in U, and K lies in its interior. Black simplices
are connected by facet adjacency by connectedness of the carrier and facet
connectivity around each face. Write W for the union of the other closed
top simplices and Y for W with a cone on its (n-2)-skeleton, apex P.

The inclusion of W in Y is nullhomotopic. Delete the open interior of a
black simplex, leaving a contractible complex. Collapse the other black
simplices along a rooted spanning tree in parent-before-child order, using
the facets shared with the removed parents. This fixes W. On the resulting
contractible complex extend the inclusion over the remaining faces outside
W into the cone, in increasing dimension. This works since each such face
has dimension at most n-1 and all of its boundary in W lies in the cone
base. End the homotopy at P.

Evaluate this homotopy on W at a continuous time zero near B and one off
a compact subset of U inside the cube. Use a small open neighborhood I of
B in the time-zero region as the identity label. Take the finite vertices
of W as q i. Each V i is where its barycentric coordinate exceeds a fixed
positive epsilon less than 1/(n+1), omitting a closed neighborhood of B
inside I. Let D be the closure of I together with the locus in W where
both special coordinates (P and infinity) are at most epsilon. The labels
cover D, and vertices active at one point span a face disjoint from K.
Where the identity label occurs this face together with x lies in a single
simplex of W, unless the identity is the only label. Off D the infinity
coordinate forces the regular vertices onto one cube face beyond R, or
the apex coordinate restricts them to at most n-1 vertices, even counting
closures. This gives the two alternatives of H2.
-/

namespace OMA.R_mo_115427_R2
open OMA.S_mo_115427 MeasureTheory Set Filter Metric EuclideanGeometry
open scoped ContDiff Topology Manifold

section Parameters

variable {E Y F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure Y} [IsLocallyFiniteMeasure μ] {K : Set Y}

-- For the related compact-parameter induction see also
-- https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mo-471572.lean#L193-L289
-- Differentiate a smooth family over a compact parameter set. The compact
-- product gives a common local bound on the derivative for every parameter.
private lemma param_step (hK : IsCompact K) {A : E × Y → F}
    (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (fun p : E × Y => fderiv ℝ (fun x => A (x,p.2)) p.1) ∧
    ∀ x : E, HasFDerivAt (fun z => ∫ y in K, A (z,y) ∂μ)
      (∫ y in K, fderiv ℝ (fun z => A (z,y)) x ∂μ) x := by
  let D := fun p : E × Y => fderiv ℝ (fun x => A (x,p.2)) p.1
  have ha := hA.differentiable (by simp)
  have he : D = fun p => (fderiv ℝ A p).comp (ContinuousLinearMap.inl ℝ E Y) := by
    funext p
    exact ((ha p).hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).fderiv
  have hd : ContDiff ℝ ∞ D := by
    rw [he]
    exact (hA.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_comp contDiff_const
  refine ⟨hd, fun x => ?_⟩
  have ca (z : E) : Continuous (fun y => A (z,y)) :=
    hA.continuous.comp (continuous_const.prodMk continuous_id)
  have cd : Continuous (fun y => D (x,y)) :=
    hd.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod hK).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z y => A (z,y)) (F' := fun z y => D (z,y))
    (bound := fun _ => C) (closedBall_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun z => (ca z).aestronglyMeasurable)
    ((ca x).continuousOn.integrableOn_compact hK) cd.aestronglyMeasurable
    ?_ (integrableOn_const hK.measure_lt_top.ne) ?_
  · filter_upwards [ae_restrict_mem hK.measurableSet] with y hy z hz
    exact hC (z,y) ⟨hz,hy⟩
  · exact Eventually.of_forall fun y z _ =>
      ((ha (z,y)).comp z (hasFDerivAt_prodMk_left z y).differentiableAt).hasFDerivAt

lemma param_smooth (hK : IsCompact K) {A : E × Y → F}
    (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (fun x => ∫ y in K, A (x,y) ∂μ) := by
  rw [contDiff_infty]
  intro k
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x =>
      ((param_step (μ := μ) hK hA).2 x).continuousAt
  | succ k ih =>
    obtain ⟨hd,hder⟩ := param_step (μ := μ) hK hA
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hder x).differentiableAt, fun h => by simp at h, ?_⟩
    rw [show fderiv ℝ (fun x => ∫ y in K, A (x,y) ∂μ) =
      fun x => ∫ y in K, fderiv ℝ (fun z => A (z,y)) x ∂μ from
        funext fun x => (hder x).fderiv]
    exact ih hd

lemma param_apply (hK : IsCompact K) {A : E × Y → F}
    (hA : ContDiff ℝ ∞ A) (x v : E) :
    fderiv ℝ (fun z => ∫ y in K, A (z,y) ∂μ) x v =
      ∫ y in K, fderiv ℝ (fun z => A (z,y)) x v ∂μ := by
  obtain ⟨hd,hder⟩ := param_step (μ := μ) hK hA
  rw [(hder x).fderiv]
  exact ContinuousLinearMap.integral_apply
    ((hd.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK) v

lemma param_int (hK : IsCompact K) {A : E × Y → F}
    (hA : ContDiff ℝ ∞ A) (x v : E) :
    IntegrableOn (fun y => fderiv ℝ (fun z => A (z,y)) x v) K μ := by
  have hd := (param_step (μ := μ) hK hA).1
  exact ((hd.continuous.comp (continuous_const.prodMk continuous_id)).clm_apply
    continuous_const).continuousOn.integrableOn_compact hK

end Parameters

section
variable {n : ℕ} {U : Set (Space n)}

lemma smooth_cut {K : Set (Space n)} (hK : IsCompact K)
    (hU : IsOpen U) (hs : K ⊆ U) :
    ∃ c : Space n → ℝ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧ tsupport c ⊆ U ∧
      ∀ x ∈ K, ∀ᶠ z in 𝓝 x, c z = 1 := by
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK hU hs
  obtain ⟨c,hc,hz,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := ⊤) 𝓘(ℝ, Space n) hK.isClosed hKL
  have hcL : Function.support c ⊆ L := fun z h => by
    by_contra hn
    exact h (hz z hn)
  exact ⟨c, contMDiff_iff_contDiff.mp c.contMDiff,
    HasCompactSupport.of_support_subset_isCompact hL hcL,
    (closure_minimal hcL hL.isClosed).trans hLU,
    fun _ hx => hc.filter_mono (nhds_le_nhdsSet hx)⟩

private lemma det_row (i : Fin n) (v : Fin n → ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ).updateRow i v).det = v i := by
  have h : (∑ k, v k • (1 : Matrix (Fin n) (Fin n) ℝ) k) = v := by
    ext j
    simp [Finset.sum_apply, Matrix.one_apply]
  simpa only [h, Matrix.det_one, smul_eq_mul, mul_one] using
    Matrix.det_updateRow_sum (1 : Matrix (Fin n) (Fin n) ℝ) i v

-- Keep one coordinate equal to g everywhere. Where the other coordinates
-- have been cut off the corresponding row of the derivative vanishes.
lemma cutoff_jacobian (hU : IsOpen U) (g : Space n → ℝ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ U) (i : Fin n) :
    ∃ u : Space n → Space n, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ U ∧
      ∀ x, LinearMap.det (fderiv ℝ u x).toLinearMap =
        fderiv ℝ g x (EuclideanSpace.single i 1) := by
  obtain ⟨c,cs,cc,cu,ce⟩ := smooth_cut hc hU hs
  let u : Space n → Space n := fun x => WithLp.toLp 2
    (fun j => if j = i then g x else c x * x j)
  have hu (x : Space n) (j : Fin n) : u x j =
      if j = i then g x else c x * x j := rfl
  have us : ContDiff ℝ ∞ u := by
    apply contDiff_euclidean.mpr
    intro j
    by_cases hj : j = i
    · simp only [hu, if_pos hj]
      exact hg
    · simp only [hu, if_neg hj]
      exact cs.mul (contDiff_euclidean.mp (contDiff_id : ContDiff ℝ ∞ (id : Space n → Space n)) j)
  have hsub : tsupport u ⊆ tsupport g ∪ tsupport c := by
    apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
    intro x hx
    by_contra hn
    simp only [mem_union, not_or] at hn
    apply hx
    ext j
    simp [hu, image_eq_zero_of_notMem_tsupport hn.1, image_eq_zero_of_notMem_tsupport hn.2]
  refine ⟨u, us, (IsCompact.union hc cc).of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans (union_subset hs cu), ?_⟩
  intro x
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let A := LinearMap.toMatrix b b (fderiv ℝ u x).toLinearMap
  have entry (j k : Fin n) : A j k =
      fderiv ℝ (fun z => u z j) x (EuclideanSpace.single k 1) := by
    have hh := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x
      (us.differentiable (by simp) x).hasFDerivAt
    change A j k = fderiv ℝ ((EuclideanSpace.proj j) ∘ u) x _
    rw [hh.fderiv]
    simp [A, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  have hi (k : Fin n) : A i k = fderiv ℝ g x (EuclideanSpace.single k 1) := by
    rw [entry]
    simp only [hu, if_true]
  rw [← LinearMap.det_toMatrix b]
  change A.det = _
  by_cases hx : x ∈ tsupport g
  · have he : A = (1 : Matrix (Fin n) (Fin n) ℝ).updateRow i (A i) := by
      ext j k
      by_cases hj : j = i
      · subst j
        simp
      rw [Matrix.updateRow_ne hj, entry]
      have hnear : (fun z => u z j) =ᶠ[𝓝 x] (EuclideanSpace.proj j : Space n →L[ℝ] ℝ) := by
        filter_upwards [ce x hx] with z hz
        simp [hu, hj, hz]
      rw [hnear.fderiv_eq, ContinuousLinearMap.fderiv]
      simp [Matrix.one_apply]
    exact (congrArg Matrix.det he).trans ((det_row i (A i)).trans (hi i))
  · have hz := fderiv_of_notMem_tsupport (𝕜 := ℝ) hx
    rw [Matrix.det_eq_zero_of_row_eq_zero i (fun j => by rw [hi, hz]; rfl), hz]
    rfl

end

section
variable {n : ℕ} {U : Set (Space n)}

-- Translation of a segment average differentiates to the difference at the endpoints.
private lemma segment_diff (a : Space n → ℝ) (ha : ContDiff ℝ ∞ a)
    (x y : Space n) :
    fderiv ℝ (fun z => ∫ t in Icc (0:ℝ) 1, a (z + t • y)) x y =
      a (x + y) - a x := by
  let A : Space n × ℝ → ℝ := fun p => a (p.1 + p.2 • y)
  have hc : ContDiff ℝ ∞ A := ha.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))
  have hd := ha.differentiable (by simp)
  have e (t : ℝ) :
      fderiv ℝ (fun z => A (z,t)) x y = fderiv ℝ a (x + t • y) y := by
    have h := (hd (x + t • y)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (t • y))
    rw [show fderiv ℝ (fun z => A (z,t)) x = _ from h.fderiv]
    rfl
  change fderiv ℝ (fun z => ∫ t in Icc (0:ℝ) 1, A (z,t)) x y = _
  rw [param_apply isCompact_Icc hc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [e]
  have hpath (t : ℝ) : HasDerivAt (fun s : ℝ => a (x + s • y))
      (fderiv ℝ a (x + t • y) y) t := by
    have hv : HasDerivAt (fun s : ℝ => x + s • y) y t := by
      simpa using (((hasDerivAt_id' t).smul_const y).const_add x)
    exact (hd (x + t • y)).hasFDerivAt.comp_hasDerivAt t hv
  have hc' : Continuous (fun t : ℝ => fderiv ℝ a (x + t • y) y) :=
    ((ha.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hpath t)
    (hc'.intervalIntegrable _ _)]
  simp

-- Reconstruct the derivative along y by adding the coordinate derivatives
-- of the components of the vector-valued function P(x,y) y.
private lemma split_step {P : Space n × Space n → ℝ} (hp : ContDiff ℝ ∞ P)
    (x y : Space n) :
    (∑ i : Fin n, fderiv ℝ (fun z => y i * P (z,y)) x (EuclideanSpace.single i 1)) =
      fderiv ℝ (fun z => P (z,y)) x y := by
  have hd : DifferentiableAt ℝ (fun z => P (z,y)) x :=
    (hp.differentiable (by simp) (x,y)).comp x (hasFDerivAt_prodMk_left x y).differentiableAt
  have h : (∑ i : Fin n, y i • EuclideanSpace.single i (1 : ℝ)) = y := by
    ext j
    simp [Pi.single_apply]
  calc
    _ = ∑ i : Fin n, fderiv ℝ (fun z => P (z,y)) x (y i • EuclideanSpace.single i 1) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [fderiv_const_mul hd, map_smul]
      rfl
    _ = _ := by rw [← map_sum, h]

-- All displacements relevant to either boundary term lie in K-K.
private lemma endpoint_integral {K : Set (Space n)} (hK : IsCompact K)
    {f b : Space n → ℝ} (hf : Continuous f) (hb : Continuous b)
    (sf : tsupport f ⊆ K) (sb : tsupport b ⊆ K) (x : Space n) :
    (∫ y in (fun p : Space n × Space n => p.1 - p.2) '' (K ×ˢ K),
      f x * b (x + y) - f (x-y) * b x) =
    f x * (∫ z, b z) - (∫ z, f z) * b x := by
  let L := (fun p : Space n × Space n => p.1 - p.2) '' (K ×ˢ K)
  have hl : IsCompact L := (hK.prod hK).image (continuous_fst.sub continuous_snd)
  have h₁ (y : Space n) (hy : y ∉ L) : f x * b (x+y) = 0 := by
    by_contra hn
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
    exact hy ⟨(x+y,x), ⟨sb (subset_closure h₂), sf (subset_closure h₁)⟩, by simp⟩
  have h₂ (y : Space n) (hy : y ∉ L) : f (x-y) * b x = 0 := by
    by_contra hn
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
    exact hy ⟨(x,x-y), ⟨sb (subset_closure h₂), sf (subset_closure h₁)⟩, by simp⟩
  have c₁ : Continuous (fun y => f x * b (x+y)) := by fun_prop
  have c₂ : Continuous (fun y => f (x-y) * b x) := by fun_prop
  rw [integral_sub (c₁.continuousOn.integrableOn_compact hl)
    (c₂.continuousOn.integrableOn_compact hl),
    setIntegral_eq_integral_of_forall_compl_eq_zero h₁,
    setIntegral_eq_integral_of_forall_compl_eq_zero h₂,
    integral_const_mul, integral_mul_const, integral_add_left_eq_self b,
    integral_sub_left_eq_self f]

-- A compactly supported version of the straight-line homotopy operator.
-- Its divergence transfers a test function to an arbitrary unit-mass bump.
set_option maxHeartbeats 1200000 in
lemma local_flux {K : Set (Space n)} (hK : IsCompact K) (hconv : Convex ℝ K)
    {f b : Space n → ℝ} (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b)
    (sf : tsupport f ⊆ K) (sb : tsupport b ⊆ K) (ib : ∫ z, b z = 1) :
    ∃ g : Fin n → Space n → ℝ, (∀ i, ContDiff ℝ ∞ (g i) ∧ tsupport (g i) ⊆ K) ∧
      ∀ x, (∑ i, fderiv ℝ (g i) x (EuclideanSpace.single i 1)) =
        f x - (∫ z, f z) * b x := by
  let L := (fun p : Space n × Space n => p.1 - p.2) '' (K ×ˢ K)
  have hl : IsCompact L := (hK.prod hK).image (continuous_fst.sub continuous_snd)
  let a := fun y z : Space n => f (z-y) * b z
  let A := fun p : (Space n × Space n) × ℝ => a p.1.2 (p.1.1 + p.2 • p.1.2)
  let P := fun p : Space n × Space n => ∫ t in Icc (0:ℝ) 1, A (p,t)
  have hA : ContDiff ℝ ∞ A := by unfold A a; fun_prop
  have hp : ContDiff ℝ ∞ P := param_smooth isCompact_Icc hA
  let B := fun (i : Fin n) (p : Space n × Space n) => p.2 i * P p
  have hB (i : Fin n) : ContDiff ℝ ∞ (B i) :=
    ((contDiff_euclidean.mp (contDiff_snd :
      ContDiff ℝ ∞ (@Prod.snd (Space n) (Space n)))) i).mul hp
  let g := fun (i : Fin n) (x : Space n) => ∫ y in L, B i (x,y)
  refine ⟨g, fun i => ⟨param_smooth hl (hB i), ?_⟩, ?_⟩
  · apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    have hz (y : Space n) : P (x,y) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      change f (x + t • y - y) * b (x + t • y) = 0
      by_contra h
      obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
      have hh := hconv (sf (subset_closure h₁)) (sb (subset_closure h₂))
        ht.1 (sub_nonneg.mpr ht.2) (by ring : t + (1 - t) = 1)
      apply hn
      convert hh using 1
      module
    exact hx (by simp [g, B, hz])
  · intro x
    have e (i : Fin n) : fderiv ℝ (g i) x (EuclideanSpace.single i 1) =
        ∫ y in L, fderiv ℝ (fun z => B i (z,y)) x (EuclideanSpace.single i 1) :=
      param_apply hl (hB i) x _
    simp_rw [e]
    rw [← integral_finsetSum _ (fun i _ => param_int hl (hB i) x (EuclideanSpace.single i 1))]
    have he := endpoint_integral hK hf.continuous hb.continuous sf sb x
    rw [ib, mul_one] at he
    refine Eq.trans ?_ he
    apply setIntegral_congr_fun hl.measurableSet
    intro y _
    have ha : ContDiff ℝ ∞ (a y) := by unfold a; fun_prop
    refine (split_step hp x y).trans ?_
    exact (segment_diff (a y) ha x y).trans (by simp [a])

end

section
variable {n : ℕ} {U : Set (Space n)}
variable {T : Type} [AddCommGroup T] [Module ℝ T]

-- A local formula for a linear map on test functions extends across a
-- union. Only a cutoff near the portion missed by the second open set
-- is needed, even if neither open set has compact closure.
private lemma extend_formula (Q : (Space n → ℝ) →ₗ[ℝ] T) (c : T)
    (hloc : ∀ x ∈ U, ∃ V : Set (Space n), IsOpen V ∧ x ∈ V ∧
      ∀ f : Space n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ V →
        Q f = (∫ z, f z) • c)
    {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ U) : Q f = (∫ z, f z) • c := by
  let R := fun V : Set (Space n) => ∀ g : Space n → ℝ,
    ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ V → Q g = (∫ z, g z) • c
  let P := fun s : Set (Space n) => ∃ V, IsOpen V ∧ s ⊆ V ∧ R V
  have hh : P (tsupport f) := by
    refine IsCompact.induction_on (p := P) hc ?_ ?_ ?_ ?_
    · refine ⟨∅, isOpen_empty, Subset.rfl, fun g _ _ hg => ?_⟩
      have h : g = 0 := funext fun x => image_eq_zero_of_notMem_tsupport
        (fun hx => (hg hx).elim)
      simp [h]
    · rintro s t hst ⟨V,hV,ht,h⟩
      exact ⟨V,hV,hst.trans ht,h⟩
    · rintro s t ⟨V,hV,hsv,rv⟩ ⟨W,hW,htw,rw'⟩
      refine ⟨V ∪ W,hV.union hW,union_subset_union hsv htw,fun g hg cg sg => ?_⟩
      obtain ⟨a,ha,_,sa,ea⟩ := smooth_cut (IsCompact.diff cg hW) hV
        (show tsupport g \ W ⊆ V from fun x hx => (sg hx.1).resolve_right hx.2)
      let l := fun x => a x * g x
      let r := fun x => (1 - a x) * g x
      have sl : ContDiff ℝ ∞ l := ha.mul hg
      have sr : ContDiff ℝ ∞ r := (contDiff_const.sub ha).mul hg
      have cl : HasCompactSupport l := IsCompact.of_isClosed_subset cg
        (isClosed_tsupport _) tsupport_mul_subset_right
      have cr : HasCompactSupport r := IsCompact.of_isClosed_subset cg
        (isClosed_tsupport _) tsupport_mul_subset_right
      have rs : tsupport r ⊆ W := by
        intro x hx
        by_contra hn
        have hx' : x ∈ tsupport g := tsupport_mul_subset_right hx
        apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
        filter_upwards [ea x ⟨hx',hn⟩] with z hz
        simp [r, hz]
      have hgr : g = l + r := by ext x; simp [l,r]; ring
      rw [hgr, map_add, rv l sl cl (tsupport_mul_subset_left.trans sa), rw' r sr cr rs,
        ← add_smul]
      exact congrArg (fun t : ℝ => t • c)
        (integral_add (sl.continuous.integrable_of_hasCompactSupport cl)
          (sr.continuous.integrable_of_hasCompactSupport cr)).symm
    · intro x hx
      obtain ⟨V,hV,hxv,h⟩ := hloc x (hs hx)
      exact ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxv), V,hV,Subset.rfl,h⟩
  obtain ⟨V,_,hv,h⟩ := hh
  exact h f hf hc hv

private lemma unit_bump {x : Space n} {V : Set (Space n)} (hv : V ∈ 𝓝 x) :
    ∃ b : Space n → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      tsupport b ⊆ V ∧ (∫ z, b z) = 1 := by
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hv
  let b : ContDiffBump x := ⟨r/2, r, by positivity, by linarith⟩
  refine ⟨b.normed volume, b.contDiff_normed, ?_, ?_, b.integral_normed⟩
  · rw [HasCompactSupport, b.tsupport_normed_eq]
    exact isCompact_closedBall _ _
  · rw [b.tsupport_normed_eq]
    exact h

-- The constants in a local integration formula are unique on any overlap,
-- by testing against a single normalized bump supported in that overlap.
private lemma uniform_formula (hconn : IsConnected U)
    (Q : (Space n → ℝ) →ₗ[ℝ] T)
    (hloc : ∀ x ∈ U, ∃ c : T, ∃ V : Set (Space n), IsOpen V ∧ x ∈ V ∧
      ∀ f : Space n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ V →
        Q f = (∫ z, f z) • c) :
    ∃ c : T, ∀ f : Space n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ U → Q f = (∫ z, f z) • c := by
  choose! c V ho hx he using hloc
  obtain ⟨x₀,h₀⟩ := hconn.nonempty
  have hconst (x : Space n) (hu : x ∈ U) : c x = c x₀ := by
    refine hconn.isPreconnected.induction₂ (fun x y => c x = c y) ?_
      (fun _ _ _ _ _ _ a b => a.trans b) (fun _ _ _ _ h => h.symm) hu h₀
    intro z hz
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((ho z hz).mem_nhds (hx z hz))] with y hy hyz
    obtain ⟨b,hb,cb,sb,ib⟩ := unit_bump (inter_mem ((ho z hz).mem_nhds hyz)
      ((ho y hy).mem_nhds (hx y hy)))
    have hh := (he z hz b hb cb (sb.trans inter_subset_left)).symm.trans
      (he y hy b hb cb (sb.trans inter_subset_right))
    simpa [ib] using hh
  refine ⟨c x₀, fun f hf hc hs => extend_formula Q _ ?_ hf hc hs⟩
  intro x hu
  rw [← hconst x hu]
  exact ⟨V x, ho x hu, hx x hu, he x hu⟩

-- Work in the algebraic quotient by compactly supported divergences.
-- No closure or approximation is involved.
set_option maxHeartbeats 1500000 in
lemma divergence_representation (hu : IsOpen U) (hc : IsConnected U)
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (sf : tsupport f ⊆ U) (hi : ∫ z in U, f z = 0) :
    ∃ g : Fin n → Space n → ℝ,
      (∀ i, ContDiff ℝ ∞ (g i) ∧ HasCompactSupport (g i) ∧ tsupport (g i) ⊆ U) ∧
      ∀ x, (∑ i, fderiv ℝ (g i) x (EuclideanSpace.single i 1)) = f x := by
  let D : Submodule ℝ (Space n → ℝ) := {
    carrier := {a | ∃ g : Fin n → Space n → ℝ,
      (∀ i, ContDiff ℝ ∞ (g i) ∧ HasCompactSupport (g i) ∧ tsupport (g i) ⊆ U) ∧
      ∀ x, (∑ i, fderiv ℝ (g i) x (EuclideanSpace.single i 1)) = a x}
    zero_mem' := by
      exact ⟨fun _ _ => 0, fun _ => ⟨contDiff_const, by simp [HasCompactSupport], by simp⟩, by simp⟩
    add_mem' := by
      rintro a b ⟨g,hg,eg⟩ ⟨k,hk,ek⟩
      refine ⟨fun i => g i + k i, fun i => ⟨(hg i).1.add (hk i).1,
        (hg i).2.1.add (hk i).2.1, (tsupport_add _ _).trans
          (union_subset (hg i).2.2 (hk i).2.2)⟩, fun x => ?_⟩
      rw [Pi.add_apply, ← eg x, ← ek x, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [fderiv_add ((hg i).1.differentiable (by simp) x)
        ((hk i).1.differentiable (by simp) x)]
      rfl
    smul_mem' := by
      rintro r a ⟨g,hg,eg⟩
      refine ⟨fun i => r • g i, fun i => ⟨contDiff_const.smul (hg i).1,
        (hg i).2.1.smul_left, (tsupport_smul_subset_right (fun _ => r) (g i)).trans
          (hg i).2.2⟩, fun x => ?_⟩
      rw [Pi.smul_apply, ← eg x, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [fderiv_const_smul_field]
      rfl }
  suffices f ∈ D from this
  have loc : ∀ x ∈ U, ∃ c : (Space n → ℝ) ⧸ D, ∃ V : Set (Space n), IsOpen V ∧ x ∈ V ∧
      ∀ a : Space n → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ V →
        D.mkQ a = (∫ z, a z) • c := by
    intro x hx
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hx)
    obtain ⟨b,hb,_,sb,ib⟩ := unit_bump (closedBall_mem_nhds x hr)
    refine ⟨D.mkQ b, ball x r, isOpen_ball, mem_ball_self hr, fun a ha _ sa => ?_⟩
    obtain ⟨g,hg,eg⟩ := local_flux (isCompact_closedBall x r) (convex_closedBall x r)
      ha hb (sa.trans ball_subset_closedBall) sb ib
    rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨g, fun i => ⟨(hg i).1, (isCompact_closedBall x r).of_isClosed_subset
      (isClosed_tsupport _) (hg i).2, (hg i).2.trans h⟩, eg⟩
  obtain ⟨c,hc'⟩ := uniform_formula hc D.mkQ loc
  have he := hc' f hf cf sf
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (sf h)))] at hi
  rw [hi, zero_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
  exact he

theorem finite_jacobians (hu : IsOpen U) (hc : IsConnected U)
    (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (sf : tsupport f ⊆ U) (hi : ∫ z in U, f z = 0) :
    ∃ u : Fin n → Space n → Space n,
      (∀ i, ContDiff ℝ ∞ (u i) ∧ HasCompactSupport (u i) ∧ tsupport (u i) ⊆ U) ∧
      ∀ x, (∑ i, LinearMap.det (fderiv ℝ (u i) x).toLinearMap) = f x := by
  obtain ⟨g,hg,eg⟩ := divergence_representation hu hc f hf cf sf hi
  choose u h c s e using fun i => cutoff_jacobian hu (g i) (hg i).1 (hg i).2.1 (hg i).2.2 i
  exact ⟨u, fun i => ⟨h i, c i, s i⟩, fun x =>
    (Finset.sum_congr rfl (fun i _ => e i x)).trans (eg x)⟩

end

section
variable {n : ℕ} {U : Set (Space n)}

-- If one point sees the whole support from inside U, any global solution
-- can be localized. Push radially outwards off the union of the segments.
set_option maxHeartbeats 1000000 in
lemma localize_visible (hu : IsOpen U) (f : Space n → ℝ) (cf : HasCompactSupport f)
    (c : Space n) (hc : c ∈ U)
    (hvis : ∀ y ∈ tsupport f, ∀ t ∈ Icc (0:ℝ) 1, c + t • (y - c) ∈ U)
    (u : Space n → Space n) (du : ContDiff ℝ ∞ u) (cu : HasCompactSupport u)
    (eq : ∀ x, LinearMap.det (fderiv ℝ u x).toLinearMap = f x) :
    ∃ v : Space n → Space n, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U ∧
      ∀ x, LinearMap.det (fderiv ℝ v x).toLinearMap = f x := by
  let S := (fun p : Space n × ℝ => c + p.2 • (p.1 - c)) '' (tsupport f ×ˢ Icc (0:ℝ) 1)
  have hs : IsCompact S := (IsCompact.prod cf isCompact_Icc).image (by fun_prop)
  have hsU : insert c S ⊆ U := by
    rintro z (rfl | ⟨⟨y,t⟩,⟨hy,ht⟩,rfl⟩)
    · exact hc
    · exact hvis y hy t ht
  obtain ⟨b,hb,cb,sb,eb⟩ := smooth_cut (hs.insert c) hu hsU
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp
    (show {z | b z = 1} ∈ 𝓝 c from eb c (mem_insert _ _))
  obtain ⟨R,hR,hr⟩ := (show IsCompact (tsupport u) from cu).isBounded.subset_ball_lt 0 c
  let r := fun x => 1 + R / δ * (1 - b x)^2
  let p := fun x => c + r x • (x - c)
  have pr (x) : 1 ≤ r x := by unfold r; exact le_add_of_nonneg_right (by positivity)
  have pd : ContDiff ℝ ∞ p := by unfold p r; fun_prop
  have supp : tsupport (u ∘ p) ⊆ tsupport b := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x h
    by_contra hx
    have hz := image_eq_zero_of_notMem_tsupport hx
    have hδx : δ ≤ dist x c := by
      by_contra! hlt
      have : b x = 1 := he (mem_ball.mpr hlt)
      exact zero_ne_one (hz.symm.trans this)
    have hpx : R ≤ dist (p x) c := by
      rw [dist_eq_norm, show p x - c = r x • (x-c) by simp [p],
        norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one (pr x)),
        ← dist_eq_norm]
      calc
        R = (R / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
        _ ≤ r x * dist x c := mul_le_mul (by simp [r, hz]) hδx hδ.le
          (zero_le_one.trans (pr x))
    exact h (image_eq_zero_of_notMem_tsupport (f := u) (x := p x) (fun hm => not_lt_of_ge hpx (hr hm)))
  refine ⟨u ∘ p, du.comp pd, IsCompact.of_isClosed_subset cb (isClosed_tsupport _) supp,
    supp.trans sb, fun x => ?_⟩
  by_cases hx : x ∈ S
  · have hn : u ∘ p =ᶠ[𝓝 x] u := by
      filter_upwards [eb x (mem_insert_of_mem _ hx)] with z hz
      simp [p, r, hz]
    rw [hn.fderiv_eq, eq]
  · have hx₀ : x ∉ tsupport f :=
      fun h => hx ⟨(x,1), ⟨h,by simp⟩,by simp⟩
    have hp₀ : p x ∉ tsupport f := by
      intro h
      have hrx := lt_of_lt_of_le zero_lt_one (pr x)
      apply hx
      refine ⟨(p x, (r x)⁻¹), ⟨h, inv_nonneg.mpr hrx.le, inv_le_one_of_one_le₀ (pr x)⟩, ?_⟩
      change c + (r x)⁻¹ • (p x - c) = x
      simp [p, inv_smul_smul₀ hrx.ne']
    rw [fderiv_comp x (du.differentiable (by simp) _) (pd.differentiable (by simp) _)]
    change LinearMap.det ((fderiv ℝ u (p x)).toLinearMap.comp (fderiv ℝ p x).toLinearMap) = _
    rw [LinearMap.det_comp, eq, image_eq_zero_of_notMem_tsupport hp₀, zero_mul,
      image_eq_zero_of_notMem_tsupport hx₀]

end

section
variable {n : ℕ}

-- Two charts for a smooth map on the sphere, with prescribed pullback
-- of Euclidean volume given by the sum of two exact forms. This is the
-- sphere case of Gromov and Eliashberg, Construction of a smooth mapping
-- with prescribed Jacobian I (1973), Sections 1.1.3 and 1.2.2.
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ u v : Space n → Space n,
    ContDiff ℝ ∞ u → tsupport u ⊆ ball 0 1 →
    ContDiff ℝ ∞ v → tsupport v ⊆ ball 0 1 →
    ∃ w g : Space n → Space n, ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ g ∧
      (∀ y ≠ 0, g y = w (inversion 0 1 y)) ∧
      ∀ x, LinearMap.det (fderiv ℝ w x).toLinearMap =
        LinearMap.det (fderiv ℝ u x).toLinearMap + LinearMap.det (fderiv ℝ v x).toLinearMap

lemma chart_zero (hn : 2 ≤ n) {w g : Space n → Space n}
    (dw : ContDiff ℝ ∞ w) (dg : ContDiff ℝ ∞ g)
    (link : ∀ y ≠ 0, g y = w (inversion 0 1 y))
    (hw : ∀ x, 1 < ‖x‖ → LinearMap.det (fderiv ℝ w x).toLinearMap = 0)
    (y : Space n) (hy : ‖y‖ < 1) :
    LinearMap.det (fderiv ℝ g y).toLinearMap = 0 := by
  have hz (z : Space n) (hz₀ : z ≠ 0) (hz₁ : ‖z‖ < 1) :
      LinearMap.det (fderiv ℝ g z).toLinearMap = 0 := by
    have hh : g =ᶠ[𝓝 z] w ∘ inversion 0 1 := by
      filter_upwards [isOpen_ne.mem_nhds hz₀] with p hp
      exact link p hp
    have hi : DifferentiableAt ℝ (inversion 0 1) z :=
      (differentiableAt_const (0 : Space n)).inversion (differentiableAt_const (1:ℝ)) differentiableAt_id hz₀
    have hnorm : 1 < ‖inversion 0 1 z‖ := by
      rw [← dist_zero_right, dist_inversion_center, dist_zero_right, one_pow, one_div]
      exact one_lt_inv₀ (norm_pos_iff.mpr hz₀) |>.mpr hz₁
    rw [hh.fderiv_eq, fderiv_comp _ (dw.differentiable (by simp) _) hi]
    change LinearMap.det ((fderiv ℝ w _).toLinearMap.comp
      (fderiv ℝ (inversion 0 1) z).toLinearMap) = _
    rw [LinearMap.det_comp, hw _ hnorm, zero_mul]
  by_cases h : y = 0
  · subst y
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hj : Continuous (fun z => LinearMap.det (fderiv ℝ g z).toLinearMap) :=
      ContinuousLinearMap.continuous_det.comp (dg.continuous_fderiv (by simp))
    have ev : (fun z => LinearMap.det (fderiv ℝ g z).toLinearMap) =ᶠ[𝓝[≠] (0 : Space n)]
        (fun _ => 0) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (ball_mem_nhds (0 : Space n) zero_lt_one)] with z hz' hzb
      exact hz z hz' (by simpa using mem_ball.mp hzb)
    exact tendsto_nhds_unique (hj.continuousAt.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' ev.symm)
  exact hz y h hy

-- Collapse a neighborhood of infinity inside the chart where the determinant
-- vanishes. Translation then turns the constant value into zero.
set_option maxHeartbeats 1000000 in
lemma cap (hn : 2 ≤ n) {w g : Space n → Space n}
    (dw : ContDiff ℝ ∞ w) (dg : ContDiff ℝ ∞ g)
    (link : ∀ y ≠ 0, g y = w (inversion 0 1 y))
    (hw : ∀ x, 1 < ‖x‖ → LinearMap.det (fderiv ℝ w x).toLinearMap = 0) :
    ∃ h : Space n → Space n, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
      ∀ x, LinearMap.det (fderiv ℝ h x).toLinearMap =
        LinearMap.det (fderiv ℝ w x).toLinearMap := by
  let b : ContDiffBump (0 : Space n) := ⟨3,4,by norm_num,by norm_num⟩
  let q := fun x => b x • inversion 0 1 x
  let h := fun x => if ‖x‖ < 2 then w x else g (q x)
  have he (x : Space n) (hx : ‖x‖ < 3) : h x = w x := by
    unfold h
    split
    · rfl
    · rename_i h₂
      have h₀ : x ≠ 0 := by intro e; simp [e] at h₂
      have hq : q x = inversion 0 1 x := by
        have h₃ : x ∈ closedBall (0 : Space n) b.rIn := by
          rw [mem_closedBall, dist_zero_right]
          exact hx.le
        simp [q,b.one_of_mem_closedBall h₃]
      have hne : inversion 0 1 x ≠ 0 := mt (inversion_eq_center one_ne_zero).mp h₀
      rw [hq, link _ hne, inversion_inversion _ one_ne_zero]
  have hlo (x : Space n) (hx : ‖x‖ < 2) : h =ᶠ[𝓝 x] w := by
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖x‖ < 3 by linarith))] with z hz
    exact he z hz
  have hhi (x : Space n) (hx : 1 < ‖x‖) : h =ᶠ[𝓝 x] g ∘ q := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with z hz
    have hz' : 1 < ‖z‖ := hz
    by_cases hz₂ : ‖z‖ < 2
    · have h₃ : z ∈ closedBall (0 : Space n) b.rIn := by
        rw [mem_closedBall, dist_zero_right]
        exact le_trans hz₂.le (by change (2:ℝ) ≤ 3; norm_num)
      have hne : inversion 0 1 z ≠ 0 := mt (inversion_eq_center one_ne_zero).mp
        (norm_pos_iff.mp (by linarith))
      rw [he z (by linarith), Function.comp_apply,
        show q z = inversion 0 1 z by simp [q,b.one_of_mem_closedBall h₃],
        link _ hne, inversion_inversion _ one_ne_zero]
    · simp [h, hz₂]
  have hq (x : Space n) (hx : 1 < ‖x‖) : ContDiffAt ℝ ∞ q x :=
    b.contDiff.contDiffAt.smul (contDiffAt_const.inversion contDiffAt_const contDiffAt_id
      (norm_pos_iff.mp (by linarith)))
  have dh : ContDiff ℝ ∞ h := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge ‖x‖ 2 with hx | hx
    · exact dw.contDiffAt.congr_of_eventuallyEq (hlo x hx)
    · exact (dg.contDiffAt.comp x (hq x (by linarith))).congr_of_eventuallyEq
        (hhi x (by linarith))
  refine ⟨fun x => h x - g 0, dh.sub contDiff_const, ?_, fun x => ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space n) 4)
    intro x hx
    by_contra hn'
    rw [mem_closedBall, dist_zero_right, not_le] at hn'
    have hb : b x = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact hn'.le)
    exact hx (by simp [h, q, hb, show ¬ ‖x‖ < 2 by linarith])
  rw [fderiv_sub_const]
  rcases lt_or_ge ‖x‖ 2 with hx | hx
  · rw [(hlo x hx).fderiv_eq]
  have hx' : 1 < ‖x‖ := by linarith
  have small : ‖q x‖ < 1 := by
    rw [show q x = b x • inversion 0 1 x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg b.nonneg, ← dist_zero_right (inversion _ _ _), dist_inversion_center,
      dist_zero_right, one_pow, ← mul_div_assoc, mul_one]
    exact (div_lt_one (by linarith)).mpr (lt_of_le_of_lt b.le_one hx')
  rw [(hhi x hx').fderiv_eq, fderiv_comp _ (dg.differentiable (by simp) _)
    ((hq x hx').differentiableAt (by simp)), hw x hx']
  change LinearMap.det ((fderiv ℝ g (q x)).toLinearMap.comp (fderiv ℝ q x).toLinearMap) = _
  rw [LinearMap.det_comp, chart_zero hn dw dg link hw _ small, zero_mul]

lemma add_unit (h : H1) (n : ℕ) (hn : 2 ≤ n) (u v : Space n → Space n)
    (du : ContDiff ℝ ∞ u) (su : tsupport u ⊆ ball 0 1)
    (dv : ContDiff ℝ ∞ v) (sv : tsupport v ⊆ ball 0 1) :
    ∃ w : Space n → Space n, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      ∀ x, LinearMap.det (fderiv ℝ w x).toLinearMap =
        LinearMap.det (fderiv ℝ u x).toLinearMap + LinearMap.det (fderiv ℝ v x).toLinearMap := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨w,g,dw,dg,link,e⟩ := h n hn u v du su dv sv
  have hw (x : Space n) (hx : 1 < ‖x‖) :
      LinearMap.det (fderiv ℝ w x).toLinearMap = 0 := by
    have hb : x ∉ ball (0 : Space n) 1 := by simpa using not_lt.mpr hx.le
    rw [e, fderiv_of_notMem_tsupport ℝ (mt (@su x) hb), fderiv_of_notMem_tsupport ℝ (mt (@sv x) hb)]
    simp
  obtain ⟨z,dz,cz,ez⟩ := cap hn dw dg link hw
  exact ⟨z,dz,cz,fun x => (ez x).trans (e x)⟩

end

section
variable {n m : ℕ} {U K : Set (Space n)}

-- A finite cover problem with no differential or integral conditions.
-- I is the region using the identity label. V i carries the constant label q i.
-- Near D use the full map, and in the transition use at most n-1 labels
-- or map outside the prescribed radius. Only incidence and barycenters enter the condition.
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ U : Set (Space n), IsOpen U → IsConnected U →
    ∀ K : Set (Space n), IsCompact K → K ⊆ U →
    (¬ ∃ c ∈ U, ∀ y ∈ K, ∀ t ∈ Icc (0:ℝ) 1, c + t • (y - c) ∈ U) →
    ∀ R : ℝ, 0 < R →
    ∃ (m : ℕ) (I D : Set (Space n)) (V : Fin m → Set (Space n)) (q : Fin m → Space n),
      IsOpen I ∧ K ⊆ I ∧ closure I ⊆ D ∧ IsCompact D ∧ D ⊆ U ∧
      (∀ i, IsOpen (V i) ∧ IsCompact (closure (V i)) ∧ closure (V i) ⊆ U \ K) ∧
      (∀ x ∈ D, x ∈ I ∨ ∃ i, x ∈ V i) ∧
      ∀ (x : Space n) (a : ℝ) (w : Fin m → ℝ),
        0 ≤ a → (x ∉ I → a = 0) → (∀ i, 0 ≤ w i) → (∀ i, x ∉ V i → w i = 0) →
        let s := a + ∑ i, w i
        let z := s⁻¹ • (a • x + ∑ i, w i • q i)
        0 < s →
        (x ∈ D → x ∉ K → z ∉ K) ∧
        (x ∉ D → ‖z‖ ≤ R → ∃ A : Finset (Fin m), A.card < n ∧ ∀ i ∉ A, x ∉ closure (V i))

lemma through_fewer {A : Finset (Fin m)} (hA : A.card < n) {x : Space n}
    (b : Space n → (A → ℝ)) (db : DifferentiableAt ℝ b x)
    (g : (A → ℝ) → Space n) (dg : DifferentiableAt ℝ g (b x)) :
    LinearMap.det (fderiv ℝ (g ∘ b) x).toLinearMap = 0 := by
  rw [fderiv_comp x dg db]
  by_contra hn
  have he := (LinearMap.equivOfDetNeZero _ hn).injective
  have h : Function.Injective (fderiv ℝ b x).toLinearMap := by
    intro y z hy
    exact he (congrArg (fderiv ℝ g (b x)) hy)
  have := LinearMap.finrank_le_finrank_of_injective h
  simp only [finrank_euclideanSpace_fin, Module.finrank_pi, Fintype.card_coe] at this
  exact hA.not_ge this

lemma smooth_mask {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : E → ℝ} {p : E → Space n} {u : Space n → Space n} {b : ℝ → ℝ}
    (ds : ContDiff ℝ ∞ s) (dp : ContDiff ℝ ∞ p) (du : ContDiff ℝ ∞ u)
    (db : ContDiff ℝ ∞ b) (hb : ∀ᶠ t in 𝓝 (0:ℝ), b t = 0) :
    ContDiff ℝ ∞ (fun x => b (s x) • u ((s x)⁻¹ • p x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : s x = 0
  · apply (contDiffAt_const (c := (0 : Space n))).congr_of_eventuallyEq
    have hs : Tendsto s (𝓝 x) (𝓝 0) := hx ▸ ds.continuous.continuousAt (x := x)
    filter_upwards [hs.eventually hb] with z hz
    simp [hz]
  · exact (db.comp ds).contDiffAt.smul
      (du.contDiffAt.comp x ((ds.contDiffAt.inv hx).smul dp.contDiffAt))

lemma few_labels {u : Space n → Space n} {b : ℝ → ℝ} {a : Space n → ℝ}
    {w : Fin m → Space n → ℝ} (q : Fin m → Space n) (x : Space n)
    (du : ContDiff ℝ ∞ u) (db : ContDiff ℝ ∞ b)
    (hb : ∀ᶠ t in 𝓝 (0:ℝ), b t = 0)
    (dw : ∀ i, ContDiff ℝ ∞ (w i)) (ha : x ∉ tsupport a)
    (A : Finset (Fin m)) (hA : A.card < n) (hw : ∀ i ∉ A, x ∉ tsupport (w i)) :
    LinearMap.det (fderiv ℝ (fun z =>
      b (a z + ∑ i, w i z) • u ((a z + ∑ i, w i z)⁻¹ •
        (a z • z + ∑ i, w i z • q i))) x).toLinearMap = 0 := by
  let W : Space n → (A → ℝ) := fun z i => w i z
  let G : (A → ℝ) → Space n := fun r =>
    b (∑ i, r i) • u ((∑ i, r i)⁻¹ • ∑ i, r i • q i)
  have hW : ContDiff ℝ ∞ W := contDiff_pi.mpr fun i => dw i
  have hG : ContDiff ℝ ∞ G := by
    refine smooth_mask (s := fun r : A → ℝ => ∑ i, r i)
      (p := fun r : A → ℝ => ∑ i, r i • q i) ?_ ?_ du db hb <;> fun_prop
  have hnear : (fun z =>
      b (a z + ∑ i, w i z) • u ((a z + ∑ i, w i z)⁻¹ •
        (a z • z + ∑ i, w i z • q i))) =ᶠ[𝓝 x] G ∘ W := by
    have hh : ∀ᶠ z in 𝓝 x, ∀ i, i ∉ A → w i z = 0 := by
      apply eventually_all.mpr
      intro i
      by_cases hi : i ∈ A
      · exact Eventually.of_forall fun _ h => (h hi).elim
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (hw i hi)] with z hz
      exact fun _ => hz
    filter_upwards [hh, notMem_tsupport_iff_eventuallyEq.mp ha] with z hz hza
    have e₁ : ∑ i, w i z = ∑ i : A, w i z :=
      (Finset.sum_subset (Finset.subset_univ A) (fun i _ h => hz i h)).symm.trans
        (A.sum_subtype (fun _ => Iff.rfl) (fun i => w i z))
    have e₂ : ∑ i, w i z • q i = ∑ i : A, w i z • q i := by
      rw [← A.sum_subtype (fun _ => Iff.rfl) (fun i => w i z • q i)]
      exact (Finset.sum_subset (Finset.subset_univ A)
        (fun i _ h => by rw [hz i h, zero_smul])).symm
    change a z = 0 at hza
    simp only [hza, zero_add, zero_smul, e₁, e₂]
    rfl
  rw [hnear.fderiv_eq]
  exact through_fewer hA W (hW.differentiable (by simp) x) G
    (hG.differentiable (by simp) _)

lemma scalar_gate {S : Set ℝ} (hc : IsCompact S) (hs : S ⊆ Ioi 0) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ᶠ t in 𝓝 (0:ℝ), b t = 0) ∧
      ∀ t ∈ S, ∀ᶠ s in 𝓝 t, b s = 1 := by
  obtain ⟨L,hL,hSL,hL₀⟩ := exists_compact_between hc isOpen_Ioi hs
  obtain ⟨b,he,hz,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := ⊤) 𝓘(ℝ, ℝ) hc.isClosed hSL
  refine ⟨b, contMDiff_iff_contDiff.mp b.contMDiff, ?_, fun _ ht =>
    he.filter_mono (nhds_le_nhdsSet ht)⟩
  filter_upwards [hL.isClosed.isOpen_compl.mem_nhds
    (show (0:ℝ) ∈ Lᶜ from fun h => lt_irrefl (0:ℝ) (hL₀ h))] with z hz'
  exact hz z hz'

-- Smooth the finite cover with nonnegative weights. The normalization is
-- used only away from zero total weight. With too few active labels even
-- the transition factor depends on fewer than n real variables.
set_option maxHeartbeats 2300000 in
lemma localize_by_cover (topo : H2) (hn : 2 ≤ n) (ho : IsOpen U) (hc : IsConnected U)
    (f : Space n → ℝ) (cf : HasCompactSupport f) (sf : tsupport f ⊆ U)
    (hnv : ¬ ∃ c ∈ U, ∀ y ∈ tsupport f, ∀ t ∈ Icc (0:ℝ) 1, c + t • (y - c) ∈ U)
    (u : Space n → Space n) (du : ContDiff ℝ ∞ u) (cu : HasCompactSupport u)
    (eq : ∀ x, LinearMap.det (fderiv ℝ u x).toLinearMap = f x) :
    ∃ v : Space n → Space n, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U ∧
      ∀ x, LinearMap.det (fderiv ℝ v x).toLinearMap = f x := by
  obtain ⟨R,hR,hr⟩ := (show IsCompact (tsupport u) from cu).isBounded.subset_ball_lt 0 0
  obtain ⟨l,I,D,V,q,oi,ki,id',cd,sd,hv,cover,rule⟩ :=
    topo n hn U ho hc (tsupport f) cf sf hnv R hR
  obtain ⟨a,sa,da,ra⟩ := oi.exists_contDiff_support_eq (n := ⊤)
  choose w sw dw rw' using fun i => (hv i).1.exists_contDiff_support_eq (n := ⊤)
  let s := fun x => a x + ∑ i, w i x
  let p := fun x => a x • x + ∑ i, w i x • q i
  let z := fun x => (s x)⁻¹ • p x
  have ds : ContDiff ℝ ∞ s := da.add (ContDiff.sum fun i _ => dw i)
  have dp : ContDiff ℝ ∞ p := (da.smul contDiff_id).add
    (ContDiff.sum fun i _ => (dw i).smul contDiff_const)
  have ann (x) : 0 ≤ a x := (ra (mem_range_self x)).1
  have wnn (x i) : 0 ≤ w i x := (rw' i (mem_range_self x)).1
  have sn (x) : 0 ≤ s x := add_nonneg (ann x) (Finset.sum_nonneg fun i _ => wnn x i)
  have sp (x) (hx : x ∈ D) : 0 < s x := by
    rcases cover x hx with hi | ⟨i,hi⟩
    · have h : a x ≠ 0 := show x ∈ Function.support a by rwa [sa]
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (ann x) (Ne.symm h))
        (Finset.sum_nonneg fun i _ => wnn x i)
    · have h : w i x ≠ 0 := show x ∈ Function.support (w i) by rwa [sw]
      exact add_pos_of_nonneg_of_pos (ann x) (Finset.sum_pos'
        (fun i _ => wnn x i) ⟨i,Finset.mem_univ _,lt_of_le_of_ne (wnn x i) (Ne.symm h)⟩)
  obtain ⟨b,db,bz,be⟩ := scalar_gate (cd.image ds.continuous)
    (by rintro _ ⟨x,hx,rfl⟩; exact sp x hx)
  let v := fun x => b (s x) • u (z x)
  have dv : ContDiff ℝ ∞ v := smooth_mask ds dp du db bz
  have az (x) (hx : x ∉ I) : a x = 0 := by
    by_contra h
    exact hx (sa ▸ (show x ∈ Function.support a from h))
  have wz (x i) (hx : x ∉ V i) : w i x = 0 := by
    by_contra h
    exact hx (by rw [← sw]; exact h)
  have ck : IsCompact (D ∪ ⋃ i, closure (V i)) :=
    cd.union (isCompact_iUnion fun i => (hv i).2.1)
  have sv : tsupport v ⊆ D ∪ ⋃ i, closure (V i) := by
    apply closure_minimal _ ck.isClosed
    intro x hx
    by_contra hn'
    have h₀ : a x = 0 := az x fun h => hn' (Or.inl (id' (subset_closure h)))
    have h₁ (i) : w i x = 0 := wz x i fun h =>
      hn' (Or.inr (mem_iUnion.mpr ⟨i,subset_closure h⟩))
    exact hx (by simp [v, s, h₀, h₁, bz.self_of_nhds])
  refine ⟨v,dv,ck.of_isClosed_subset (isClosed_tsupport _) sv,
    sv.trans (union_subset sd (iUnion_subset fun i => (hv i).2.2.trans sdiff_subset)), ?_⟩
  intro x
  have near (hd : x ∈ D) : v =ᶠ[𝓝 x] u ∘ z := by
    filter_upwards [ds.continuous.continuousAt.eventually (be (s x) ⟨x,hd,rfl⟩)] with y hy
    simp [v,hy]
  by_cases hk : x ∈ tsupport f
  · have hi := ki hk
    have hh : ∀ᶠ y in 𝓝 x, ∀ i, w i y = 0 := by
      apply eventually_all.mpr
      intro i
      filter_upwards [(isClosed_closure (s := V i)).isOpen_compl.mem_nhds
        (show x ∈ (closure (V i))ᶜ from fun h => ((hv i).2.2 h).2 hk)] with y hy
      exact wz y i fun h => hy (subset_closure h)
    have hnear : v =ᶠ[𝓝 x] u := by
      filter_upwards [near (id' (subset_closure hi)), hh, oi.mem_nhds hi] with y he hy hy'
      have hn' : a y ≠ 0 := show y ∈ Function.support a by rwa [sa]
      rw [he]
      simp [z, p, s, hy, inv_smul_smul₀ hn']
    rw [hnear.fderiv_eq, eq]
  rw [image_eq_zero_of_notMem_tsupport hk]
  rcases (sn x).eq_or_lt with hz | hs
  · have hvz : v =ᶠ[𝓝 x] (fun _ => 0) := by
      have hh : Tendsto s (𝓝 x) (𝓝 0) := by rw [hz]; exact ds.continuous.continuousAt
      filter_upwards [hh.eventually bz] with y hy
      simp [v,hy]
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [hvz.fderiv_eq]
    simp
  have dz : DifferentiableAt ℝ z x :=
    ((ds.differentiable (by simp) x).inv hs.ne').smul (dp.differentiable (by simp) x)
  have h := rule x (a x) (fun i => w i x) (ann x) (az x) (wnn x) (wz x) hs
  by_cases hd : x ∈ D
  · have hout : z x ∉ tsupport f := h.1 hd hk
    rw [(near hd).fderiv_eq, fderiv_comp x (du.differentiable (by simp) _) dz]
    change LinearMap.det ((fderiv ℝ u (z x)).toLinearMap.comp (fderiv ℝ z x).toLinearMap) = _
    rw [LinearMap.det_comp, eq, image_eq_zero_of_notMem_tsupport hout, zero_mul]
  by_cases hrz : ‖z x‖ ≤ R
  · obtain ⟨A,hA,hout⟩ := h.2 hd hrz
    refine few_labels (a := a) q x du db bz dw ?_ A hA ?_
    · rw [tsupport, sa]
      exact fun h => hd (id' h)
    · intro i hi
      rw [tsupport, sw]
      exact hout i hi
  · have out : z x ∉ tsupport u := fun h =>
      hrz (by simpa using (mem_ball.mp (hr h)).le)
    have hvz : v =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [dz.continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp out)] with y hy
      change u (z y) = 0 at hy
      simp [v,hy]
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [hvz.fderiv_eq]
    simp

end

section
variable {n : ℕ} {U : Set (Space n)}

lemma dilate (u : Space n → Space n) (hu : ContDiff ℝ ∞ u)
    {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ∞ (fun x => r⁻¹ • u (r • x)) ∧
    tsupport (fun x => r⁻¹ • u (r • x)) ⊆ (fun x => r • x) ⁻¹' tsupport u ∧
    ∀ x, fderiv ℝ (fun x => r⁻¹ • u (r • x)) x = fderiv ℝ u (r • x) := by
  refine ⟨by fun_prop, ?_, fun x => ?_⟩
  · apply closure_minimal _ ((isClosed_tsupport _).preimage (by fun_prop))
    intro x h
    exact subset_closure (show u (r • x) ≠ 0 from fun e => h (by simp only [e, smul_zero]))
  · have hh := ((hu.differentiable (by simp) (r • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)).const_smul r⁻¹
    rw [show fderiv ℝ (fun x => r⁻¹ • u (r • x)) x = _ from hh.fderiv]
    ext y : 1
    change r⁻¹ • fderiv ℝ u (r • x) (r • y) = _
    rw [map_smul, inv_smul_smul₀ hr.ne']

private lemma add_pair (h : H1) (hn : 2 ≤ n)
    (u v : Space n → Space n) (hu : ContDiff ℝ ∞ u) (cu : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) (cv : HasCompactSupport v) :
    ∃ w : Space n → Space n, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      ∀ x, LinearMap.det (fderiv ℝ w x).toLinearMap =
        LinearMap.det (fderiv ℝ u x).toLinearMap + LinearMap.det (fderiv ℝ v x).toLinearMap := by
  obtain ⟨r, hr, hR⟩ := (IsCompact.union cu cv).isBounded.subset_ball_lt 0 0
  have sm : (fun x : Space n => r • x) ⁻¹' ball 0 r ⊆ ball 0 1 := by
    intro x hx
    simp only [mem_preimage, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr] at hx ⊢
    exact (mul_lt_mul_iff_right₀ hr).mp (by simpa using hx)
  obtain ⟨du,su,eu⟩ := dilate u hu hr
  obtain ⟨dv,sv,ev⟩ := dilate v hv hr
  obtain ⟨w,dw,cw,ew⟩ := add_unit h n hn _ _ du
    (su.trans ((preimage_mono (subset_union_left.trans hR)).trans sm)) dv
    (sv.trans ((preimage_mono (subset_union_right.trans hR)).trans sm))
  obtain ⟨dx,sx,ex⟩ := dilate w dw (inv_pos.mpr hr)
  refine ⟨_,dx,?_,fun x => ?_⟩
  · have ck := (show IsCompact (tsupport w) from cw).image
      (show Continuous (fun x : Space n => r • x) by fun_prop)
    apply ck.of_isClosed_subset (isClosed_tsupport _)
    intro x hx
    exact ⟨r⁻¹ • x, sx hx, smul_inv_smul₀ hr.ne' x⟩
  · rw [ex, ew, eu, ev, smul_inv_smul₀ hr.ne']

lemma compress (h : H1) (hn : 2 ≤ n)
    (u : Fin n → Space n → Space n) (du : ∀ i, ContDiff ℝ ∞ (u i))
    (cu : ∀ i, HasCompactSupport (u i)) (s : Finset (Fin n)) :
    ∃ w : Space n → Space n, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      ∀ x, LinearMap.det (fderiv ℝ w x).toLinearMap =
        ∑ i ∈ s, LinearMap.det (fderiv ℝ (u i) x).toLinearMap := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, contDiff_const, by simp [HasCompactSupport], fun x => ?_⟩
    simp
  | @insert i s hi ih =>
    obtain ⟨w,dw,cw,ew⟩ := ih
    obtain ⟨z,dz,cz,ez⟩ := add_pair h hn (u i) w (du i) (cu i) dw cw
    exact ⟨z,dz,cz,fun x => by rw [ez, ew, Finset.sum_insert hi]⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_115427.main := by
  intro h₁ h₂ n hn U hu hc f hf cf sf hi
  obtain ⟨u, h, e⟩ := finite_jacobians hu hc f hf cf sf hi
  by_cases hn' : n = 1
  · subst n
    exact ⟨u 0, (h 0).1, (h 0).2.1, (h 0).2.2, fun x _ => by simpa using e x⟩
  have hdim : 2 ≤ n := by omega
  obtain ⟨w,dw,cw,ew⟩ := compress h₁ hdim u (fun i => (h i).1) (fun i => (h i).2.1) Finset.univ
  have eq := fun x => (ew x).trans (e x)
  by_cases hv : ∃ c ∈ U, ∀ y ∈ tsupport f, ∀ t ∈ Icc (0:ℝ) 1, c + t • (y - c) ∈ U
  · obtain ⟨c,hc',hv'⟩ := hv
    obtain ⟨v,dv,cv,sv,ev⟩ := localize_visible hu f cf c hc' hv' w dw cw eq
    exact ⟨v,dv,cv,sv,fun x _ => ev x⟩
  · obtain ⟨v,dv,cv,sv,ev⟩ := localize_by_cover h₂ hdim hu hc f cf sf hv w dw cw eq
    exact ⟨v,dv,cv,sv,fun x _ => ev x⟩

end

end OMA.R_mo_115427_R2
