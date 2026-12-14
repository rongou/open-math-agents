import OMAStatements.S_mo_343536

/-
Crux: for every natural number d and every non-discrete Hausdorff
second-countable smooth manifold X modeled on Model d, both statements
below hold.

For every continuous complex vector cocycle A and every continuous
complex matrix-algebra cocycle A, there are points c_n in X, compact
K_n contained in A.patch (c_n), and continuous gauges g_n on
A.patch (c_n) with continuous inverses. The interiors of K_n cover X.
For every n, m and x in int K_n intersect int K_m, the transition
obtained by applying g_n(x), the original transition from c_n to c_m,
and then the inverse of g_m(x) is smooth in x when evaluated on every
fixed element of the source fiber. Each gauge is an automorphism in
the corresponding fiber category. The ranks may vary between patches.

For every pair of smooth matrix-algebra cocycles A and B and every
pair of smooth vector cocycles E and F on X, if there is a continuous
family of algebra isomorphisms between the A,E and B,F stabilizations
on their common patches that intertwines every pair of transitions,
there is such a family with smooth evaluations as well.

The invariant for adjoining a chart is that the transitions between
all existing charts are smooth near each pairwise compact intersection.
Shrink their open neighborhoods before using the old smooth charts
to improve the new gauge. Each local update preserves the smooth
locus and stays inside a prescribed open neighborhood of the section.
-/

namespace OMA
open Matrix
open scoped Matrix.Norms.Elementwise ContDiff Manifold

noncomputable section MatrixRetraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def columnMap (k : ι) : (ι → ℂ) →ₗ[ℂ] Matrix ι ι ℂ where
  toFun b := vecMulVec b (Pi.single k 1)
  map_add' b c := add_vecMulVec b c _
  map_smul' c b := smul_vecMulVec c b _

private theorem columnMap_single (k j : ι) :
    columnMap k (Pi.single j 1) = single j k 1 :=
  (single_eq_single_vecMulVec_single j k).symm

private theorem columnMap_mulVec (k : ι) (M : Matrix ι ι ℂ) (b : ι → ℂ) :
    columnMap k (M *ᵥ b) = M * columnMap k b :=
  (mul_vecMulVec M b _).symm

private def retractionFrame (k : ι) (v : ι → ℂ)
    (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  of fun i j => (T (single j k 1) *ᵥ v) i

private theorem retractionFrame_mulVec (k : ι) (v b : ι → ℂ)
    (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    retractionFrame k v T *ᵥ b = T (columnMap k b) *ᵥ v := by
  let L : Matrix ι ι ℂ →ₗ[ℂ] ι → ℂ :=
    (LinearMap.applyₗ (R := ℂ) v).comp Matrix.toLin'.toLinearMap
  let W := L.comp (T.comp (columnMap k))
  have hW : retractionFrame k v T = LinearMap.toMatrix' W := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change (T (single j k 1) *ᵥ v) i = (T (columnMap k (Pi.single j 1)) *ᵥ v) i
    rw [columnMap_single]
  rw [hW, ← Matrix.mulVecLin_apply, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  rfl

private theorem retractionFrame_intertwines (k : ι) (v : ι → ℂ)
    (a : Matrix ι ι ℂ ≃ₐ[ℂ] Matrix ι ι ℂ) (M : Matrix ι ι ℂ) :
    a M * retractionFrame k v a.toLinearMap = retractionFrame k v a.toLinearMap * M := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro b
  change (a M * retractionFrame k v a.toLinearMap) *ᵥ b =
    (retractionFrame k v a.toLinearMap * M) *ᵥ b
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, retractionFrame_mulVec,
    retractionFrame_mulVec, columnMap_mulVec]
  simp only [AlgEquiv.toLinearMap_apply, map_mul, Matrix.mulVec_mulVec]

private theorem retractionFrame_det_ne_zero (k : ι) (v : ι → ℂ)
    (a : Matrix ι ι ℂ ≃ₐ[ℂ] Matrix ι ι ℂ)
    (hv : a (single k k 1) *ᵥ v ≠ 0) :
    (retractionFrame k v a.toLinearMap).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨b, hb, hWb⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hb
  funext i
  change b i = 0
  have hsingle : (single k i (1 : ℂ)) *ᵥ b = b i • Pi.single k 1 := by
    ext j
    by_cases hj : j = k
    · subst j
      simp [Matrix.single_mulVec]
    · simp [Matrix.single_mulVec, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  have h := congrArg (fun w => a (single k i 1) *ᵥ w) hWb
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, retractionFrame_intertwines,
    ← Matrix.mulVec_mulVec, hsingle, Matrix.mulVec_smul, retractionFrame_mulVec,
    columnMap_single, AlgEquiv.toLinearMap_apply] at h
  exact (smul_eq_zero.mp h).resolve_right hv

private theorem exists_retractionFrame_det_ne_zero (k : ι)
    (a : Matrix ι ι ℂ ≃ₐ[ℂ] Matrix ι ι ℂ) :
    ∃ v : ι → ℂ, (retractionFrame k v a.toLinearMap).det ≠ 0 := by
  have hk : a (single k k 1) ≠ 0 := by
    intro h
    have h' : (single k k 1 : Matrix ι ι ℂ) = 0 := a.injective (h.trans a.map_zero.symm)
    have := congrArg (fun A : Matrix ι ι ℂ => A k k) h'
    simpa using this
  by_contra! h
  apply hk
  ext i j
  have hv : a (single k k 1) *ᵥ Pi.single j 1 = 0 := by
    by_contra hv
    exact retractionFrame_det_ne_zero k _ a hv (h _)
  simpa [Matrix.mulVec_single_one, Matrix.col] using congrFun hv i

private theorem retractionFrame_conjugates (k : ι) (v : ι → ℂ)
    (a : Matrix ι ι ℂ ≃ₐ[ℂ] Matrix ι ι ℂ)
    (h : (retractionFrame k v a.toLinearMap).det ≠ 0) (M : Matrix ι ι ℂ) :
    retractionFrame k v a.toLinearMap * M * (retractionFrame k v a.toLinearMap)⁻¹ = a M := by
  rw [← retractionFrame_intertwines, mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
    mul_one]


private theorem contDiff_matrix_det {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : V → Matrix ι ι ℂ} (hf : ∀ i j, ContDiff ℂ ∞ (fun p => f p i j)) :
    ContDiff ℂ ∞ (fun p => (f p).det) := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hf (σ i) i)

private theorem contDiff_matrix_inv :
    ContDiffOn ℂ ∞ (fun M : Matrix ι ι ℂ => M⁻¹) {M | M.det ≠ 0} := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  have hentry (i j : ι) : ContDiff ℂ ∞ (fun M : Matrix ι ι ℂ => M i j) :=
    contDiff_pi.mp (contDiff_pi.mp contDiff_id i) j
  apply ((contDiff_matrix_det hentry).contDiffOn.inv (fun _ h => h)).mul
  apply ContDiff.contDiffOn
  apply contDiff_matrix_det
  intro a b
  by_cases h : a = j
  · subst a
    simpa only [Matrix.updateRow_self] using
      (contDiff_const : ContDiff ℂ ∞ fun _ : Matrix ι ι ℂ => (Pi.single i 1 : ι → ℂ) b)
  · simpa only [Matrix.updateRow_ne h] using hentry a b

private def retractionFrameValues (k : ι) (v : ι → ℂ)
    (T : ι → ι → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  of fun i j => (T j k *ᵥ v) i

private theorem contDiff_retractionFrameValues (k : ι) (v : ι → ℂ) :
    ContDiff ℂ ∞ (retractionFrameValues k v : (ι → ι → Matrix ι ι ℂ) → Matrix ι ι ℂ) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [retractionFrameValues, Matrix.of_apply, Matrix.mulVec, dotProduct]
  apply ContDiff.sum
  intro a _
  apply ContDiff.mul _ contDiff_const
  have h : ContDiff ℂ ∞ (fun T : ι → ι → Matrix ι ι ℂ => T j k) :=
    contDiff_pi.mp (contDiff_pi.mp contDiff_id j) k
  exact contDiff_pi.mp (contDiff_pi.mp h i) a

private def matrixConjugation (M : Matrix ι ι ℂ) (h : M.det ≠ 0) :
    Matrix ι ι ℂ ≃ₐ[ℂ] Matrix ι ι ℂ :=
  let hM : Invertible M := ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h)).invertible
  Matrix.toLinAlgEquiv'.trans
    (((M.toLinearEquiv' hM).conjAlgEquiv ℂ).trans Matrix.toLinAlgEquiv'.symm)

private theorem matrixConjugation_apply (M : Matrix ι ι ℂ) (h : M.det ≠ 0)
    (N : Matrix ι ι ℂ) : matrixConjugation M h N = M * N * M⁻¹ := by
  apply Matrix.toLinAlgEquiv'.injective
  simp only [matrixConjugation, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
    LinearEquiv.conjAlgEquiv_apply, Matrix.toLinearEquiv'_apply,
    Matrix.toLinearEquiv'_symm_apply, Matrix.invOf_eq_nonsing_inv, map_mul]
  rfl

private theorem matrixConjugation_contDiffOn (N : Matrix ι ι ℂ) :
    ContDiffOn ℝ ∞ (fun M : Matrix ι ι ℂ => M * N * M⁻¹) {M | M.det ≠ 0} := by
  have hmul {s : Set (Matrix ι ι ℂ)} {f g : Matrix ι ι ℂ → Matrix ι ι ℂ}
      (hf : ContDiffOn ℂ ∞ f s) (hg : ContDiffOn ℂ ∞ g s) :
      ContDiffOn ℂ ∞ (fun M => f M * g M) s := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    simp only [Matrix.mul_apply]
    exact ContDiffOn.sum fun k _ =>
      (contDiffOn_pi.mp (contDiffOn_pi.mp hf i) k).mul
        (contDiffOn_pi.mp (contDiffOn_pi.mp hg k) j)
  exact (hmul (hmul contDiffOn_id contDiffOn_const) contDiff_matrix_inv).restrict_scalars ℝ

private theorem matrix_has_local_retraction (k : ι)
    (a : Matrix ι ι ℂ ≃ₐ[ℂ] Matrix ι ι ℂ) :
    ∃ U : Set (ι → ι → Matrix ι ι ℂ),
      IsOpen U ∧ (fun i j => a (single i j 1)) ∈ U ∧
      ∃ r : U → (Matrix ι ι ℂ ≃ₐ[ℂ] Matrix ι ι ℂ),
        (∀ M, ∃ f : (ι → ι → Matrix ι ι ℂ) → Matrix ι ι ℂ,
          ContDiffOn ℝ ∞ f U ∧ ∀ p : U, f p = r p M) ∧
        ∀ (b : Matrix ι ι ℂ ≃ₐ[ℂ] Matrix ι ι ℂ)
          (hb : (fun i j => b (single i j 1)) ∈ U),
          r ⟨fun i j => b (single i j 1), hb⟩ = b := by
  obtain ⟨v, hv⟩ := exists_retractionFrame_det_ne_zero k a
  let W := retractionFrameValues k v
  have hw : ContDiff ℂ ∞ W := contDiff_retractionFrameValues k v
  have hdet : Continuous (fun T => (W T).det) :=
    (contDiff_matrix_det (fun i j => contDiff_pi.mp (contDiff_pi.mp hw i) j)).continuous
  let U := {T | (W T).det ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun hdet continuous_const
  refine ⟨U, hU, hv, fun p => matrixConjugation (W p) p.2, ?_, ?_⟩
  · intro M
    refine ⟨fun T => W T * M * (W T)⁻¹, ?_, fun p => (matrixConjugation_apply (W p) p.2 M).symm⟩
    exact (matrixConjugation_contDiffOn M).comp (hw.restrict_scalars ℝ).contDiffOn (fun _ h => h)
  · intro b hb
    apply AlgEquiv.ext
    intro M
    exact (matrixConjugation_apply (W _) hb M).trans (retractionFrame_conjugates k v b hb M)


private def algebraCoefficients {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : Matrix ι ι ℂ ≃ₐ[ℂ] Matrix κ κ ℂ) : ι → ι → Matrix κ κ ℂ :=
  fun i j => e (single i j 1)

private theorem contDiff_matrixAlgEquiv
    {τ σ : Type*} [Fintype τ] [Fintype σ] [DecidableEq τ] [DecidableEq σ]
    (b : Matrix τ τ ℂ ≃ₐ[ℂ] Matrix σ σ ℂ) :
    ContDiff ℝ ∞ (fun M : Matrix τ τ ℂ => b M) :=
  (b.toLinearMap.restrictScalars ℝ).toContinuousLinearMap.contDiff

private theorem matrix_ambient_retraction {κ : Type*} [Fintype κ] [DecidableEq κ] (k : ι)
    (a : Matrix ι ι ℂ ≃ₐ[ℂ] Matrix κ κ ℂ) :
    ∃ U : Set (ι → ι → Matrix κ κ ℂ), IsOpen U ∧ algebraCoefficients a ∈ U ∧
      ∃ r : (ι → ι → Matrix κ κ ℂ) → (ι → ι → Matrix κ κ ℂ),
        ContDiffOn ℝ ∞ r U ∧
        Set.MapsTo r U (Set.range algebraCoefficients) ∧
        Set.EqOn r id (U ∩ Set.range algebraCoefficients) := by
  obtain ⟨V, hV, ha, g, hg, hfix⟩ := matrix_has_local_retraction k
    (AlgEquiv.refl : Matrix ι ι ℂ ≃ₐ[ℂ] Matrix ι ι ℂ)
  let toAut := fun (T : ι → ι → Matrix κ κ ℂ) i j => a.symm (T i j)
  have htoAut : ContDiff ℝ ∞ toAut := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    have hT : ContDiff ℝ ∞ (fun T : ι → ι → Matrix κ κ ℂ => T i j) :=
      contDiff_pi.mp (contDiff_pi.mp contDiff_id i) j
    exact (contDiff_matrixAlgEquiv a.symm).comp hT
  let U := toAut ⁻¹' V
  have hU : IsOpen U := hV.preimage htoAut.continuous
  have haU : algebraCoefficients a ∈ U := by
    change toAut (algebraCoefficients a) ∈ V
    change (fun i j => (single i j 1 : Matrix ι ι ℂ)) ∈ V at ha
    simpa only [toAut, algebraCoefficients, AlgEquiv.symm_apply_apply] using ha
  choose f hf heval using hg
  let r (T : ι → ι → Matrix κ κ ℂ) i j := a (f (single i j 1) (toAut T))
  refine ⟨U, hU, haU, r, ?_, ?_, ?_⟩
  · apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    have hc : ContDiffOn ℝ ∞ (fun T => f (single i j 1) (toAut T)) U :=
      (hf (single i j 1)).comp htoAut.contDiffOn (fun _ h => h)
    exact (contDiff_matrixAlgEquiv a).comp_contDiffOn hc
  · intro T hT
    refine ⟨(g ⟨toAut T, hT⟩).trans a, ?_⟩
    funext i j
    exact (congrArg a (heval (single i j 1) ⟨toAut T, hT⟩)).symm
  · rintro T ⟨hT, e, rfl⟩
    have hTe : toAut (algebraCoefficients e) = algebraCoefficients (e.trans a.symm) := rfl
    have hre : g ⟨toAut (algebraCoefficients e), hT⟩ = e.trans a.symm := by
      have hmem : (fun i j => (e.trans a.symm) (single i j 1)) ∈ V := by
        change algebraCoefficients (e.trans a.symm) ∈ V
        rw [← hTe]
        exact hT
      have h := hfix (e.trans a.symm) hmem
      exact (congrArg g (Subtype.ext hTe)).trans h
    funext i j
    change a (f (single i j 1) (toAut (algebraCoefficients e))) = e (single i j 1)
    rw [heval (single i j 1) ⟨toAut (algebraCoefficients e), hT⟩ |>.trans
      (congrArg (fun t : Matrix ι ι ℂ ≃ₐ[ℂ] Matrix ι ι ℂ => t (single i j 1)) hre)]
    simp only [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]

end MatrixRetraction
end OMA

namespace OMA
open Set Function TopologicalSpace
open S_mo_343536
open scoped Manifold ContDiff Topology

private theorem smooth_in_fiber_balls {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Model d) X] [IsManifold (𝓘(ℝ, Model d)) ∞ X]
    [T2Space X] [SigmaCompactSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : Continuous f) {H : Set X} (hH : IsClosed H)
    {O : Set (X × E)} (hO : IsOpen O) (hfO : ∀ x ∈ H, (x, f x) ∈ O) :
    ∃ q : C^∞⟮𝓘(ℝ, Model d), X; 𝓘(ℝ, E), E⟯,
      ∀ x ∈ H, ∃ ε > 0, q x ∈ Metric.ball (f x) ε ∧
        ∀ y ∈ Metric.ball (f x) ε, (x, y) ∈ O := by
  let t x : Set E := {p | x ∈ H → ∃ ε > 0, p ∈ Metric.ball (f x) ε ∧
    ∀ y ∈ Metric.ball (f x) ε, (x, y) ∈ O}
  have ht (x : X) : Convex ℝ (t x) := by
    intro p hp q hq a b ha hb hab hx
    obtain ⟨ε, hε, hp, hpO⟩ := hp hx
    obtain ⟨δ, hδ, hq, hqO⟩ := hq hx
    rcases le_total ε δ with h | h
    · exact ⟨δ, hδ, convex_ball _ _ (Metric.ball_subset_ball h hp) hq ha hb hab, hqO⟩
    · exact ⟨ε, hε, convex_ball _ _ hp (Metric.ball_subset_ball h hq) ha hb hab, hpO⟩
  have hloc (x : X) : ∃ c : E, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    refine ⟨f x, ?_⟩
    by_cases hx : x ∈ H
    · obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := isOpen_prod_iff.mp hO x (f x) (hfO x hx)
      obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp hV (f x) hxV
      have hsmall : ∀ᶠ y in 𝓝 x, f y ∈ Metric.ball (f x) (δ / 2) :=
        hf.continuousAt.eventually_mem (Metric.ball_mem_nhds _ (by positivity))
      filter_upwards [hU.eventually_mem hxU, hsmall] with y hyU hfy
      refine fun _ => ⟨δ / 2, by positivity, ?_, ?_⟩
      · simpa [Metric.mem_ball, dist_comm] using hfy
      · intro z hz
        apply hUV
        refine ⟨hyU, hδV ?_⟩
        calc
          dist z (f x) ≤ dist z (f y) + dist (f y) (f x) := dist_triangle _ _ _
          _ < δ := by
            rw [Metric.mem_ball] at hz hfy
            linarith
    · exact (hH.isOpen_compl.eventually_mem hx).mono fun y hy => fun hy' => False.elim (hy hy')
  exact exists_contMDiffMap_forall_mem_convex_of_local_const (𝓘(ℝ, Model d)) ht hloc

private theorem localized_retraction_smoothing_within {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Model d) X] [IsManifold (𝓘(ℝ, Model d)) ∞ X]
    [T2Space X] [NormalSpace X] [SigmaCompactSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P D : Set E} (hD : IsOpen D)
    {r : E → E} (hr : ContDiffOn ℝ ∞ r D)
    (hrP : MapsTo r D P) (hrId : EqOn r id (D ∩ P))
    {f : X → E} (hf : Continuous f) (hfP : ∀ x, f x ∈ P)
    {U C : Set X} (hU : IsOpen U) (hC : IsClosed C) (hCU : C ⊆ U)
    (hfD : MapsTo f U D)
    {G : Set (X × E)} (hG : IsOpen G) (hfG : ∀ x, (x, f x) ∈ G) :
    ∃ g : X → E, Continuous g ∧ (∀ x, g x ∈ P) ∧ EqOn g f Uᶜ ∧
      (∀ x, (x, g x) ∈ G) ∧
      (∀ x ∈ C, ContMDiffAt (𝓘(ℝ, Model d)) (𝓘(ℝ, E)) ∞ g x) ∧
      ∀ x, ContMDiffAt (𝓘(ℝ, Model d)) (𝓘(ℝ, E)) ∞ f x →
        ContMDiffAt (𝓘(ℝ, Model d)) (𝓘(ℝ, E)) ∞ g x := by
  classical
  let I := 𝓘(ℝ, Model d)
  obtain ⟨V, hV, hCV, hVU⟩ := normal_exists_closure_subset hC hU hCU
  obtain ⟨W, hW, hCW, hWV⟩ := normal_exists_closure_subset hC hV hCV
  obtain ⟨ψ, hψ, hψrange, hψsupp, hψone⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (n := ⊤) I hV isClosed_closure hWV
  let O := Prod.snd ⁻¹' D ∩ (fun z : X × E => (z.1, r z.2)) ⁻¹' G
  have hO : IsOpen O :=
    (continuous_fst.continuousOn.prodMk (hr.continuousOn.comp continuous_snd.continuousOn
      (fun _ h => h))).isOpen_inter_preimage (hD.preimage continuous_snd) hG
  have hfO (x : X) (hx : x ∈ closure V) : (x, f x) ∈ O := by
    have hxD := hfD (hVU hx)
    have he : r (f x) = f x := hrId ⟨hxD, hfP x⟩
    refine ⟨hxD, ?_⟩
    change (x, r (f x)) ∈ G
    rw [he]
    exact hfG x
  obtain ⟨q, hq⟩ := smooth_in_fiber_balls (d := d) hf isClosed_closure hO hfO
  let b := fun x => (1 - ψ x) • f x + ψ x • q x
  let g := fun x => if x ∈ U then r (b x) else f x
  have hb : Continuous b :=
    ((continuous_const.sub hψ.continuous).smul hf).add (hψ.continuous.smul q.contMDiff.continuous)
  have hbO (x : X) (hx : x ∈ closure V) : (x, b x) ∈ O := by
    obtain ⟨ε, hε, hqε, hεO⟩ := hq x hx
    have hψx := hψrange (mem_range_self x)
    exact hεO (b x) (convex_ball _ _ (Metric.mem_ball_self hε) hqε
      (sub_nonneg.mpr hψx.2) hψx.1 (sub_add_cancel 1 (ψ x)))
  have hzero (x : X) (hx : x ∉ V) : ψ x = 0 := by
    by_contra h
    exact hx (hψsupp ▸ mem_support.mpr h)
  have hbD : MapsTo b U D := by
    intro x hx
    by_cases hxV : x ∈ closure V
    · exact (hbO x hxV).1
    · simpa [b, hzero x (fun h => hxV (subset_closure h))] using hfD hx
  have hlocal (x : X) (hx : x ∈ U) : g =ᶠ[𝓝 x] r ∘ b :=
    (hU.eventually_mem hx).mono fun y hy => by simp [g, hy]
  have hout (x : X) (hx : x ∉ closure V) : g =ᶠ[𝓝 x] f := by
    filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hx] with y hy
    have hyψ := hzero y (fun h => hy (subset_closure h))
    by_cases hyU : y ∈ U
    · simpa [g, b, hyU, hyψ] using hrId ⟨hfD hyU, hfP y⟩
    · simp [g, hyU]
  have hrAt (x : X) (hx : x ∈ U) : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ r (b x) :=
    hr.contMDiffOn.contMDiffAt (hD.mem_nhds (hbD hx))
  refine ⟨g, continuous_iff_continuousAt.mpr ?_, ?_, fun x hx => by
    simp [g, show x ∉ U from hx], ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ U
    · exact ((hrAt x hx).continuousAt.comp hb.continuousAt).congr_of_eventuallyEq (hlocal x hx)
    · exact hf.continuousAt.congr_of_eventuallyEq (hout x (fun h => hx (hVU h)))
  · intro x
    by_cases hx : x ∈ U
    · simpa [g, hx] using hrP (hbD hx)
    · simpa [g, hx] using hfP x
  · intro x
    by_cases hx : x ∈ closure V
    · have h := (hbO x hx).2
      change (x, r (b x)) ∈ G at h
      simpa [g, hVU hx] using h
    · rw [(hout x hx).eq_of_nhds]
      exact hfG x
  · intro x hx
    have hxU := hVU (subset_closure (hCV hx))
    have hEq : g =ᶠ[𝓝 x] r ∘ q := by
      filter_upwards [hW.eventually_mem (hCW hx)] with y hy
      have hyψ := (hψone y).mp (subset_closure hy)
      have hyU := hVU (subset_closure (hWV (subset_closure hy)))
      simp [g, b, hyU, hyψ]
    have hbx : b x = q x := by simp [b, (hψone x).mp (subset_closure (hCW hx))]
    exact ((hbx ▸ hrAt x hxU).comp x q.contMDiff.contMDiffAt).congr_of_eventuallyEq hEq
  · intro x hfx
    by_cases hx : x ∈ U
    · have hbAt : ContMDiffAt I (𝓘(ℝ, E)) ∞ b x :=
        ((contMDiffAt_const.sub hψ.contMDiffAt).smul hfx).add
          (hψ.contMDiffAt.smul q.contMDiff.contMDiffAt)
      exact ((hrAt x hx).comp x hbAt).congr_of_eventuallyEq (hlocal x hx)
    · exact hfx.congr_of_eventuallyEq (hout x (fun h => hx (hVU h)))

end OMA

namespace OMA
open Set

private theorem separate_outside_open {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {K L W : Set X} (hK : IsClosed K) (hL : IsClosed L) (hW : IsOpen W)
    (hKL : K ∩ L ⊆ W) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ K ⊆ U ∧ L ⊆ V ∧ U ∩ V ⊆ W := by
  have hdis : Disjoint (K ∩ Wᶜ) (L ∩ Wᶜ) := Set.disjoint_left.mpr fun x hx hy =>
    hx.2 (hKL ⟨hx.1, hy.1⟩)
  obtain ⟨U, V, hU, hV, hKU, hLV, huv⟩ :=
    normal_separation (hK.inter hW.isClosed_compl) (hL.inter hW.isClosed_compl) hdis
  refine ⟨U ∪ W, V ∪ W, hU.union hW, hV.union hW, ?_, ?_, ?_⟩
  · intro x hx
    exact (em (x ∈ W)).elim Or.inr fun hxw => Or.inl (hKU ⟨hx, hxw⟩)
  · intro x hx
    exact (em (x ∈ W)).elim Or.inr fun hxw => Or.inl (hLV ⟨hx, hxw⟩)
  · intro x hx
    by_contra hxw
    exact Set.disjoint_left.mp huv (hx.1.resolve_right hxw) (hx.2.resolve_right hxw)

private theorem finite_overlap_shrinking {X I : Type*} [TopologicalSpace X] [NormalSpace X]
    [Finite I] (K U : I → Set X) (W : I → I → Set X)
    (hK : ∀ i, IsClosed (K i)) (hU : ∀ i, IsOpen (U i))
    (hKU : ∀ i, K i ⊆ U i) (hW : ∀ i j, IsOpen (W i j))
    (hKW : ∀ i j, K i ∩ K j ⊆ W i j) :
    ∃ V : I → Set X, (∀ i, IsOpen (V i) ∧ K i ⊆ V i ∧ V i ⊆ U i) ∧
      ∀ i j, V i ∩ V j ⊆ W i j := by
  classical
  choose P Q hP hQ hKP hKQ hPQ using
    (fun i j => separate_outside_open (hK i) (hK j) (hW i j) (hKW i j))
  let V := fun i => U i ∩ (⋂ j, P i j) ∩ ⋂ j, Q j i
  refine ⟨V, ?_, ?_⟩
  · intro i
    refine ⟨((hU i).inter (isOpen_iInter_of_finite (hP i))).inter
      (isOpen_iInter_of_finite fun j => hQ j i), ?_, fun _ h => h.1.1⟩
    intro x hx
    exact ⟨⟨hKU i hx, mem_iInter.mpr fun j => hKP i j hx⟩,
      mem_iInter.mpr fun j => hKQ j i hx⟩
  · intro i j x hx
    exact hPQ i j ⟨mem_iInter.mp hx.1.1.2 j, mem_iInter.mp hx.2.2 i⟩

end OMA

namespace OMA

private theorem exists_sequence_of_prefix_extension {S : ℕ → Type*}
    (P : ∀ n, (∀ i : Fin n, S i.val) → Prop)
    (initial : P 0 (fun i => Fin.elim0 i))
    (extend : ∀ n (p : ∀ i : Fin n, S i.val), P n p →
      ∃ x : S n, P (n + 1) (Fin.snoc (α := fun i => S i.val) p x)) :
    ∃ g : ∀ i, S i, ∀ n, P n (fun i => g i.val) := by
  classical
  let States n := {p : ∀ i : Fin n, S i.val // P n p}
  let s : ∀ n, States n := Nat.rec ⟨_, initial⟩ fun n p =>
    ⟨Fin.snoc (α := fun i => S i.val) p.val (extend n p.val p.2).choose,
      (extend n p.val p.2).choose_spec⟩
  have hstep (n : ℕ) (i : Fin n) : (s (n + 1)).val i.castSucc = (s n).val i := by
    change Fin.snoc (α := fun i => S i.val) (s n).val _ i.castSucc = _
    exact Fin.snoc_castSucc _ _ _
  have heq {m n : ℕ} (hmn : m ≤ n) (i : Fin m) :
      (s n).val ⟨i.val, i.isLt.trans_le hmn⟩ = (s m).val i := by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih =>
      exact (hstep n ⟨i.val, i.isLt.trans_le hmn⟩).trans ih
  let g (i : ℕ) : S i := (s (i + 1)).val (Fin.last i)
  refine ⟨g, fun n => ?_⟩
  have h : (fun i : Fin n => g i.val) = (s n).val := by
    funext i
    exact (heq i.isLt (Fin.last i.val)).symm
  rw [h]
  exact (s n).2

end OMA

namespace OMA
open Set Filter
open scoped Topology

private theorem locally_of_compact_improvement {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]
    {Y : X → Type*} {Good RegularAt : (∀ x, Y x) → X → Prop}
    (good_local : ∀ {f g x}, (∀ᶠ y in 𝓝 x, f y = g y) → Good f x → Good g x)
    (regular_local : ∀ {f g x}, (∀ᶠ y in 𝓝 x, f y = g y) → RegularAt f x → RegularAt g x)
    (improve : ∀ (f : ∀ x, Y x) {S T : Set X}, IsCompact S → IsCompact T → S ⊆ T →
      (∀ x, Good f x) → (∀ x ∈ S, RegularAt f x) →
      ∃ g : ∀ x, Y x, (∀ x, Good g x) ∧ (∀ x ∈ T, RegularAt g x) ∧
        ∀ x ∈ S, g x = f x)
    (f₀ : ∀ x, Y x) (hf₀ : ∀ x, Good f₀ x) :
    ∃ g : ∀ x, Y x, (∀ x, Good g x) ∧ (∀ x, RegularAt g x) := by
  classical
  let K := (CompactExhaustion.choice X).shiftr
  let States (n : ℕ) :=
    {f : ∀ x, Y x // (∀ x, Good f x) ∧ (∀ x ∈ K n, RegularAt f x)}
  let s₀ : States 0 := ⟨f₀, hf₀, fun _ h => False.elim h⟩
  have H (n : ℕ) (f : States n) :
      ∃ g : States (n + 1), ∀ x ∈ K n, g.val x = f.val x := by
    obtain ⟨g, hg, hreg, heq⟩ :=
      improve f.val (K.isCompact n) (K.isCompact (n + 1)) (K.subset_succ n) f.2.1 f.2.2
    exact ⟨⟨g, hg, hreg⟩, heq⟩
  let s : ∀ n, States n := Nat.rec s₀ (fun n f => (H n f).choose)
  have hstep (n : ℕ) (x : X) (hx : x ∈ K n) : (s (n + 1)).val x = (s n).val x :=
    (H n (s n)).choose_spec x hx
  have consistency {m n : ℕ} (hmn : m ≤ n) (x : X) (hx : x ∈ K m) :
      (s n).val x = (s m).val x := by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih => exact (hstep n x (K.subset hmn hx)).trans ih
  let g (x : X) : Y x := (s (K.find x)).val x
  have heq (n : ℕ) (x : X) (hx : K n ∈ 𝓝 x) : ∀ᶠ y in 𝓝 x, (s n).val y = g y := by
    have hx' : ∀ᶠ y in 𝓝 x, y ∈ K n := hx
    exact hx'.mono fun y hy => consistency (K.mem_iff_find_le.mp hy) y (K.mem_find y)
  refine ⟨g, ?_, ?_⟩
  · intro x
    obtain ⟨n, hn⟩ := K.exists_mem_nhds x
    exact good_local (heq n x hn) ((s n).2.1 x)
  · intro x
    obtain ⟨n, hn⟩ := K.exists_mem_nhds x
    exact regular_local (heq n x hn) ((s n).2.2 x (mem_of_mem_nhds hn))

end OMA

namespace OMA
open Set

private theorem compact_improvement_of_patch_updates {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X]
    {Y : X → Type*} {D : (∀ x, Y x) → Prop} {G : (∀ x, Y x) → Set X}
    {ι : Type*} {V : ι → Set X} (hV : ∀ i, IsOpen (V i))
    {K S : Set X} (hK : IsCompact K)
    (step : ∀ i (f : ∀ x, Y x) {C : Set X}, D f → IsCompact C → C ⊆ V i →
      ∃ g : ∀ x, Y x, D g ∧ G f ⊆ G g ∧ C ⊆ G g ∧ ∀ x ∈ S, g x = f x)
    (f₀ : ∀ x, Y x) (hf : D f₀) (hcover : K ⊆ G f₀ ∪ ⋃ i, V i)
    (hG : IsOpen (G f₀)) :
    ∃ g : ∀ x, Y x, D g ∧ G f₀ ⊆ G g ∧ K ⊆ G g ∧ ∀ x ∈ S, g x = f₀ x := by
  classical
  let L := K \ G f₀
  have hL : IsCompact L := hK.diff hG
  have cover (x : L) : ∃ i, x.val ∈ V i := by
    have h := hcover x.2.1
    exact mem_iUnion.mp (h.resolve_left x.2.2)
  choose i hi using cover
  choose C hC hc hCV using fun x : L => exists_compact_subset (hV (i x)) (hi x)
  have hcov : L ⊆ ⋃ x, interior (C x) := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hc ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := hL.elim_finite_subcover (fun x => interior (C x))
    (fun _ => isOpen_interior) hcov
  have aux (t : Finset L) :
      ∃ g : ∀ x, Y x, D g ∧ G f₀ ⊆ G g ∧
        (∀ x ∈ t, C x ⊆ G g) ∧ ∀ x ∈ S, g x = f₀ x := by
    induction t using Finset.induction_on with
    | empty => exact ⟨f₀, hf, Subset.rfl, by simp, fun _ _ => rfl⟩
    | insert x t _ ih =>
      obtain ⟨g, hg, hfg, ht, hgS⟩ := ih
      obtain ⟨g', hg', hgg', hx, hg'S⟩ := step (i x) g hg (hC x) (hCV x)
      refine ⟨g', hg', hfg.trans hgg', ?_, fun y hy => (hg'S y hy).trans (hgS y hy)⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact (ht y hy).trans hgg'
  obtain ⟨g, hg, hfg, hsg, hgS⟩ := aux s
  refine ⟨g, hg, hfg, ?_, hgS⟩
  intro x hx
  by_cases h : x ∈ G f₀
  · exact hfg h
  · obtain ⟨y, hy⟩ := mem_iUnion.mp (hs ⟨hx, h⟩)
    obtain ⟨hy', hy''⟩ := mem_iUnion.mp hy
    exact hsg y hy' (interior_subset hy'')

end OMA

namespace OMA
open Set Function Filter TopologicalSpace S_mo_343536
open scoped Topology ContDiff Manifold

section SectionAtlas

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Model d) X]
variable {Y : X → Type*} {ι : Type*}

/-- Coordinates for sections, including the ambient extensions of changes of chart. -/
private structure SectionAtlas (d : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (Model d) X] (Y : X → Type*) (ι : Type*) where
  patch : ι → Opens X
  E : ι → Type
  normed : ∀ i, NormedAddCommGroup (E i)
  scalar : ∀ i, @NormedSpace ℝ (E i) _ (normed i).toSeminormedAddCommGroup
  P : ∀ i, Set (E i)
  coordinates : ∀ i (x : patch i), Y x ≃ P i
  active : ι → Prop
  change : ∀ i j, (patch i ⊓ patch j : Opens X) → E i → E j
  correct : ∀ i j (p : (patch i ⊓ patch j : Opens X)) (v : Y p),
    change i j p (coordinates i ⟨p, p.2.1⟩ v).val = (coordinates j ⟨p, p.2.2⟩ v).val
  continuous_change : ∀ i j,
    letI := normed i
    letI := normed j
    Continuous (fun z : (patch i ⊓ patch j : Opens X) × E i => change i j z.1 z.2)
  smooth_change : ∀ i j, active i → active j →
    letI := normed i
    letI := normed j
    letI := scalar i
    letI := scalar j
    ContMDiff ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, E i))) (𝓘(ℝ, E j)) ∞
      (fun z : (patch i ⊓ patch j : Opens X) × E i => change i j z.1 z.2)
  retracts : ∀ i, active i →
    letI := normed i
    letI := scalar i
    ∀ p ∈ P i, ∃ D : Set (E i), IsOpen D ∧ p ∈ D ∧
      ∃ r : E i → E i, ContDiffOn ℝ ∞ r D ∧ MapsTo r D (P i) ∧ EqOn r id (D ∩ P i)

variable (A : SectionAtlas d X Y ι)

local instance (i : ι) : NormedAddCommGroup (A.E i) := A.normed i
local instance (i : ι) : NormedSpace ℝ (A.E i) := A.scalar i

private def SectionAtlas.value (i : ι) (f : ∀ x, Y x) (x : A.patch i) : A.E i :=
  (A.coordinates i x (f x)).val

private noncomputable def SectionAtlas.extendValue (i : ι) (f : ∀ x, Y x) (x : X) : A.E i := by
  classical
  exact if h : x ∈ A.patch i then A.value i f ⟨x, h⟩ else 0

private theorem SectionAtlas.extendValue_eq (i : ι) (f : ∀ x, Y x) (x : A.patch i) :
    A.extendValue i f x = A.value i f x := by
  classical
  exact dif_pos x.2

private theorem continuousAt_opens_iff {E : Type*} [TopologicalSpace E] {U : Opens X}
    {f : X → E} {x : U} : ContinuousAt (fun p : U => f p) x ↔ ContinuousAt f x := by
  have h : Filter.map (Subtype.val : U → X) (𝓝 x) = 𝓝 (x : X) :=
    U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x
  change Tendsto (f ∘ (Subtype.val : U → X)) (𝓝 x) (𝓝 (f x)) ↔
    Tendsto f (𝓝 (x : X)) (𝓝 (f x))
  rw [← tendsto_map'_iff, h]

private theorem SectionAtlas.continuous_value_iff (i : ι) (f : ∀ x, Y x) (x : A.patch i) :
    ContinuousAt (A.value i f) x ↔ ContinuousAt (A.extendValue i f) x := by
  rw [← continuousAt_opens_iff (U := A.patch i) (x := x)]
  rw [funext (A.extendValue_eq i f)]

private theorem SectionAtlas.smooth_value_iff (i : ι) (f : ∀ x, Y x) (x : A.patch i) :
    ContMDiffAt (𝓘(ℝ, Model d)) (𝓘(ℝ, A.E i)) ∞ (A.value i f) x ↔
      ContMDiffAt (𝓘(ℝ, Model d)) (𝓘(ℝ, A.E i)) ∞ (A.extendValue i f) x := by
  rw [← contMDiffAt_subtype_iff (U := A.patch i) (x := x)]
  rw [funext (A.extendValue_eq i f)]

private theorem SectionAtlas.transfer_continuous (i j : ι) (f : ∀ x, Y x)
    (x : X) (hi : x ∈ A.patch i) (hj : x ∈ A.patch j)
    (h : ContinuousAt (A.extendValue i f) x) :
    ContinuousAt (A.extendValue j f) x := by
  let p : (A.patch i ⊓ A.patch j : Opens X) := ⟨x, hi, hj⟩
  apply (continuousAt_opens_iff (x := p)).mp
  have hc : ContinuousAt (fun q : (A.patch i ⊓ A.patch j : Opens X) =>
      (q, A.extendValue i f q)) p :=
    continuousAt_id.prodMk ((continuousAt_opens_iff (x := p)).mpr h)
  have ht := (A.continuous_change i j).continuousAt.comp hc
  have heq : (fun q : (A.patch i ⊓ A.patch j : Opens X) =>
      A.change i j q (A.extendValue i f q)) = fun q : (A.patch i ⊓ A.patch j : Opens X) => A.extendValue j f q := by
    funext q
    rw [A.extendValue_eq i f (⟨q, q.2.1⟩ : A.patch i),
      A.extendValue_eq j f (⟨q, q.2.2⟩ : A.patch j)]
    exact A.correct i j q (f q)
  exact heq ▸ ht

private theorem SectionAtlas.transfer_smooth (i j : ι) (f : ∀ x, Y x)
    (x : X) (hi : x ∈ A.patch i) (hj : x ∈ A.patch j) (ai : A.active i) (aj : A.active j)
    (h : ContMDiffAt (𝓘(ℝ, Model d)) (𝓘(ℝ, A.E i)) ∞ (A.extendValue i f) x) :
    ContMDiffAt (𝓘(ℝ, Model d)) (𝓘(ℝ, A.E j)) ∞ (A.extendValue j f) x := by
  let p : (A.patch i ⊓ A.patch j : Opens X) := ⟨x, hi, hj⟩
  apply (contMDiffAt_subtype_iff (x := p)).mp
  have hc : ContMDiffAt (𝓘(ℝ, Model d))
      ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, A.E i))) ∞
      (fun q : (A.patch i ⊓ A.patch j : Opens X) => (q, A.extendValue i f q)) p :=
    contMDiffAt_id.prodMk ((contMDiffAt_subtype_iff (x := p)).mpr h)
  have ht := (A.smooth_change i j ai aj).contMDiffAt.comp p hc
  have heq : (fun q : (A.patch i ⊓ A.patch j : Opens X) =>
      A.change i j q (A.extendValue i f q)) = fun q : (A.patch i ⊓ A.patch j : Opens X) => A.extendValue j f q := by
    funext q
    rw [A.extendValue_eq i f (⟨q, q.2.1⟩ : A.patch i),
      A.extendValue_eq j f (⟨q, q.2.2⟩ : A.patch j)]
    exact A.correct i j q (f q)
  exact heq ▸ ht

private def SectionAtlas.ContinuousAt (f : ∀ x, Y x) (x : X) : Prop :=
  ∀ i, x ∈ A.patch i → _root_.ContinuousAt (A.extendValue i f) x

private def SectionAtlas.SmoothAt (f : ∀ x, Y x) (x : X) : Prop :=
  ∃ i, A.active i ∧ x ∈ A.patch i ∧
    ContMDiffAt (𝓘(ℝ, Model d)) (𝓘(ℝ, A.E i)) ∞ (A.extendValue i f) x

private theorem SectionAtlas.eventuallyEq_value {f g : ∀ x, Y x} {x : X}
    (h : ∀ᶠ y in 𝓝 x, f y = g y) (i : ι) :
    A.extendValue i f =ᶠ[𝓝 x] A.extendValue i g :=
  h.mono fun y hy => by simp only [SectionAtlas.extendValue, SectionAtlas.value, hy]

private theorem SectionAtlas.continuous_congr {f g : ∀ x, Y x} {x : X}
    (h : ∀ᶠ y in 𝓝 x, f y = g y) (hf : A.ContinuousAt f x) :
    A.ContinuousAt g x :=
  fun i hi => (hf i hi).congr_of_eventuallyEq (A.eventuallyEq_value h i).symm

private theorem SectionAtlas.smooth_congr {f g : ∀ x, Y x} {x : X}
    (h : ∀ᶠ y in 𝓝 x, f y = g y) (hf : A.SmoothAt f x) :
    A.SmoothAt g x := by
  obtain ⟨i, ai, hi, hf⟩ := hf
  exact ⟨i, ai, hi, hf.congr_of_eventuallyEq (A.eventuallyEq_value h i).symm⟩

private theorem SectionAtlas.update
    [T2Space X] [SecondCountableTopology X] [IsManifold (𝓘(ℝ, Model d)) ∞ X]
    (i : ι) (ai : A.active i) (f : ∀ x, Y x) (hf : ∀ x, A.ContinuousAt f x)
    {C V : Set X} (hC : IsClosed C) (hV : IsOpen V) (hCV : C ⊆ V)
    (hVpatch : closure V ⊆ A.patch i)
    {D : Set (A.E i)} (hD : IsOpen D)
    {r : A.E i → A.E i} (hr : ContDiffOn ℝ ∞ r D)
    (hrP : MapsTo r D (A.P i)) (hrId : EqOn r id (D ∩ A.P i))
    (hfD : ∀ x : A.patch i, x.val ∈ V → A.value i f x ∈ D)
    {G : Set (A.patch i × A.E i)} (hG : IsOpen G)
    (hfG : ∀ x : A.patch i, (x, A.value i f x) ∈ G) :
    ∃ g : ∀ x, Y x, (∀ x, A.ContinuousAt g x) ∧
      (∀ x, A.SmoothAt f x → A.SmoothAt g x) ∧
      (∀ x ∈ C, A.SmoothAt g x) ∧
      (∀ x ∉ closure V, g x = f x) ∧
      ∀ x : A.patch i, (x, A.value i g x) ∈ G := by
  classical
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Model d) X
  letI : LocallyCompactSpace (A.patch i) :=
    (A.patch i).isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have hf' : Continuous (A.value i f) := continuous_iff_continuousAt.mpr
    fun p => (A.continuous_value_iff i f p).mpr (hf p i p.2)
  obtain ⟨u, hu, huP, huf, huG, huC, huSmooth⟩ :=
    localized_retraction_smoothing_within (d := d)
      hD hr hrP hrId hf' (fun p => (A.coordinates i p (f p)).2)
      (hV.preimage continuous_subtype_val) (hC.preimage continuous_subtype_val)
      (fun _ h => hCV h) hfD hG hfG
  let g (x : X) : Y x := if hx : x ∈ A.patch i then
    (A.coordinates i ⟨x, hx⟩).symm ⟨u ⟨x, hx⟩, huP ⟨x, hx⟩⟩ else f x
  have hval (p : A.patch i) : A.value i g p = u p := by
    simp only [SectionAtlas.value, g, dif_pos p.2, Equiv.apply_symm_apply]
  have hval' : A.value i g = u := funext hval
  have heq (x : X) (hx : x ∉ closure V) : g x = f x := by
    by_cases hp : x ∈ A.patch i
    · have hh := huf (show (⟨x, hp⟩ : A.patch i) ∉ Subtype.val ⁻¹' V from
        fun h => hx (subset_closure h))
      apply (A.coordinates i ⟨x, hp⟩).injective
      apply Subtype.ext
      exact (hval ⟨x, hp⟩).trans hh
    · exact dif_neg hp
  have hevent (x : X) (hx : x ∉ closure V) : ∀ᶠ y in 𝓝 x, f y = g y :=
    (isClosed_closure.isOpen_compl.eventually_mem hx).mono fun y hy => (heq y hy).symm
  refine ⟨g, ?_, ?_, ?_, heq, ?_⟩
  · intro x
    by_cases hx : x ∈ closure V
    · intro j hj
      apply A.transfer_continuous i j g x (hVpatch hx) hj
      apply (A.continuous_value_iff i g ⟨x, hVpatch hx⟩).mp
      exact hval' ▸ hu.continuousAt
    · exact A.continuous_congr (hevent x hx) (hf x)
  · intro x hs
    by_cases hx : x ∈ closure V
    · obtain ⟨j, aj, hj, hjs⟩ := hs
      have his := A.transfer_smooth j i f x hj (hVpatch hx) aj ai hjs
      refine ⟨i, ai, hVpatch hx, (A.smooth_value_iff i g ⟨x, hVpatch hx⟩).mp ?_⟩
      rw [hval']
      exact huSmooth _ ((A.smooth_value_iff i f ⟨x, hVpatch hx⟩).mpr his)
    · exact A.smooth_congr (hevent x hx) hs
  · intro x hx
    have hp := hVpatch (subset_closure (hCV hx))
    refine ⟨i, ai, hp, (A.smooth_value_iff i g ⟨x, hp⟩).mp ?_⟩
    rw [hval']
    exact huC ⟨x, hp⟩ hx
  · intro x
    rw [hval]
    exact huG x

private theorem SectionAtlas.regular_on
    (f : ∀ x, Y x) (i : ι) (U : Opens X) (hU : U ≤ A.patch i) {s : Prop}
    (hf : ∀ x, A.ContinuousAt f x) (hs : s → A.active i)
    (hfs : s → ∀ x ∈ U, A.SmoothAt f x) :
    Regular (d := d) s U (fun p => A.value i f (Opens.inclusion hU p)) := by
  have he : (fun p : U => A.value i f (Opens.inclusion hU p)) =
      fun p : U => A.extendValue i f p :=
    funext fun p => (A.extendValue_eq i f (Opens.inclusion hU p)).symm
  rw [he]
  refine ⟨continuous_iff_continuousAt.mpr fun p =>
    (continuousAt_opens_iff (x := p)).mpr (hf p i (hU p.2)), ?_⟩
  intro h p
  obtain ⟨j, aj, hj, hjs⟩ := hfs h p p.2
  exact (contMDiffAt_subtype_iff (x := p)).mpr
    (A.transfer_smooth j i f p hj (hU p.2) aj (hs h) hjs)

private def SectionAtlas.guard (i j : ι) (H : Set X) (D : Set (A.E j)) :
    Set (A.patch i × A.E i) :=
  (fun z : A.patch i × A.E i => z.1.val) ⁻¹' Hᶜ ∪
    Prod.map (Opens.inclusion inf_le_left :
      (A.patch i ⊓ A.patch j : Opens X) → A.patch i) id ''
      ((fun z : (A.patch i ⊓ A.patch j : Opens X) × A.E i => A.change i j z.1 z.2) ⁻¹' D)

private theorem SectionAtlas.guard_open (i j : ι) {H : Set X} (hH : IsClosed H)
    {D : Set (A.E j)} (hD : IsOpen D) : IsOpen (A.guard i j H D) :=
  (hH.isOpen_compl.preimage (continuous_subtype_val.comp continuous_fst)).union
    (((A.patch i ⊓ A.patch j : Opens X).isOpen.isOpenMap_inclusion inf_le_left).prodMap
      (Homeomorph.refl _).isOpenMap _ (hD.preimage (A.continuous_change i j)))

private theorem SectionAtlas.guard_iff (i j : ι) (f : ∀ x, Y x) (p : A.patch i)
    {H : Set X} (hH : H ⊆ A.patch j) (D : Set (A.E j)) :
    (p, A.value i f p) ∈ A.guard i j H D ↔
      ∀ hx : p.val ∈ H, A.value j f ⟨p, hH hx⟩ ∈ D := by
  classical
  constructor
  · intro h hx
    rcases h with h | ⟨⟨q, z⟩, hz, hq⟩
    · exact False.elim (h hx)
    · change ((⟨q, q.2.1⟩ : A.patch i), z) = (p, A.value i f p) at hq
      obtain ⟨eq, rfl⟩ := Prod.mk.inj hq
      have eq' : q = ⟨p, p.2, hH hx⟩ := Subtype.ext (congrArg (fun v : A.patch i => (v : X)) eq)
      subst q
      change A.change i j ⟨p, p.2, hH hx⟩ (A.value i f p) ∈ D at hz
      simp only [SectionAtlas.value, A.correct i j ⟨p, p.2, hH hx⟩ (f p)] at hz
      exact hz
  · intro h
    by_cases hx : p.val ∈ H
    · right
      refine ⟨(⟨p, p.2, hH hx⟩, A.value i f p), ?_, rfl⟩
      change A.change i j ⟨p, p.2, hH hx⟩ (A.value i f p) ∈ D
      simp only [SectionAtlas.value, A.correct i j ⟨p, p.2, hH hx⟩ (f p)]
      exact h hx
    · exact Or.inl hx

private def SectionAtlas.SmoothNear (f : ∀ x, Y x) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, A.SmoothAt f y

private theorem SectionAtlas.smoothNear_congr {f g : ∀ x, Y x} {x : X}
    (h : ∀ᶠ y in 𝓝 x, f y = g y) (hf : A.SmoothNear f x) :
    A.SmoothNear g x :=
  (eventually_eventually_nhds.mpr h).mp (hf.mono fun y hy he => A.smooth_congr he hy)

private theorem SectionAtlas.compact_improvement
    [T2Space X] [SecondCountableTopology X] [IsManifold (𝓘(ℝ, Model d)) ∞ X]
    (f : ∀ x, Y x) (hf : ∀ x, A.ContinuousAt f x)
    {S K : Set X} (hS : IsClosed S) (hK : IsCompact K)
    (hs : ∀ x ∈ S, A.SmoothNear f x)
    (hcover : ∀ x ∈ K, ∃ i, A.active i ∧ x ∈ A.patch i) :
    ∃ g : ∀ x, Y x, (∀ x, A.ContinuousAt g x) ∧
      (∀ x, A.SmoothAt f x → A.SmoothAt g x) ∧
      (∀ x ∈ K, A.SmoothNear g x) ∧ (∀ x ∈ S, g x = f x) := by
  classical
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Model d) X
  let W := interior {x | A.SmoothAt f x}
  let L := K \ W
  have hL : IsCompact L := hK.diff isOpen_interior
  have hSW : S ⊆ W := fun x hx => mem_interior_iff_mem_nhds.mpr (hs x hx)
  have around (x : L) :
      ∃ (i : ι) (_ : A.active i) (D : Set (A.E i)) (_ : IsOpen D)
        (r : A.E i → A.E i) (_ : ContDiffOn ℝ ∞ r D)
        (_ : MapsTo r D (A.P i)) (_ : EqOn r id (D ∩ A.P i))
        (C V : Set X), IsCompact C ∧ x.val ∈ interior C ∧ C ⊆ V ∧ IsOpen V ∧
        (∀ y ∈ closure V, y ∈ A.patch i) ∧ Disjoint (closure V) S ∧
        ∀ (y : X) (hy : y ∈ closure V) (hp : y ∈ A.patch i), A.value i f ⟨y, hp⟩ ∈ D := by
    obtain ⟨i, ai, hi⟩ := hcover x x.2.1
    let p : A.patch i := ⟨x, hi⟩
    obtain ⟨D, hD, hpD, r, hr, hrP, hrId⟩ :=
      A.retracts i ai (A.value i f p) (A.coordinates i p (f p)).2
    let T := Subtype.val '' ((A.value i f) ⁻¹' D) ∩ Sᶜ
    have hv : Continuous (A.value i f) := continuous_iff_continuousAt.mpr
      fun y => (A.continuous_value_iff i f y).mpr (hf y i y.2)
    have hT : IsOpen T :=
      (((A.patch i).isOpen.isOpenEmbedding_subtypeVal.isOpenMap) _ (hD.preimage hv)).inter
        hS.isOpen_compl
    have hpT : x.val ∈ T := ⟨⟨p, hpD, rfl⟩, fun h => x.2.2 (hSW h)⟩
    obtain ⟨C, hC, hCi, hCT⟩ := exists_compact_subset hT hpT
    obtain ⟨V, hV, hCV, hVT⟩ := normal_exists_closure_subset hC.isClosed hT hCT
    refine ⟨i, ai, D, hD, r, hr, hrP, hrId, C, V, hC, hCi, hCV, hV, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨z, _, rfl⟩ := (hVT hy).1
      exact z.2
    · exact Set.disjoint_left.mpr fun y hy => (hVT hy).2
    · intro y hy hp
      obtain ⟨z, hz, rfl⟩ := (hVT hy).1
      exact hz
  choose i ai D hD r hr hrP hrId C V hC hCi hCV hV hVP hVS hfD using around
  have hLC : L ⊆ ⋃ x, interior (C x) :=
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hCi ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover (fun x => interior (C x))
    (fun _ => isOpen_interior) hLC
  let Admissible (g : ∀ x, Y x) := ∀ j : t, ∀ x (hx : x ∈ closure (V j.val)),
    A.value (i j.val) g ⟨x, hVP j.val x hx⟩ ∈ D j.val
  have aux (u : Finset t) : ∃ g : ∀ x, Y x, (∀ x, A.ContinuousAt g x) ∧
      Admissible g ∧ (∀ x, A.SmoothAt f x → A.SmoothAt g x) ∧
      (∀ j ∈ u, ∀ x ∈ C j.val, A.SmoothAt g x) ∧ (∀ x ∈ S, g x = f x) := by
    induction u using Finset.induction_on with
    | empty => exact ⟨f, hf, fun j x hx => hfD j.val x hx _, fun _ h => h,
        by simp, fun _ _ => rfl⟩
    | insert j u _ ih =>
      obtain ⟨g, hg, hadm, hpres, hCu, heq⟩ := ih
      let G := ⋂ k : t, A.guard (i j.val) (i k.val) (closure (V k.val)) (D k.val)
      have hG : IsOpen G := isOpen_iInter_of_finite fun k =>
        A.guard_open (i j.val) (i k.val) isClosed_closure (hD k.val)
      have hgG (p : A.patch (i j.val)) : (p, A.value (i j.val) g p) ∈ G :=
        mem_iInter.mpr fun k =>
          (A.guard_iff (i j.val) (i k.val) g p (hVP k.val) (D k.val)).mpr
            (fun hx => hadm k p hx)
      obtain ⟨g', hg', hpres', hCj, heq', hgG'⟩ := A.update (i j.val) (ai j.val) g hg
        (hC j.val).isClosed (hV j.val) (hCV j.val) (hVP j.val)
        (hD j.val) (hr j.val) (hrP j.val) (hrId j.val)
        (fun x hx => hadm j x (subset_closure hx)) hG hgG
      refine ⟨g', hg', ?_, fun x hx => hpres' x (hpres x hx), ?_, ?_⟩
      · intro k x hx
        by_cases hp : x ∈ A.patch (i j.val)
        · exact (A.guard_iff (i j.val) (i k.val) g' ⟨x, hp⟩ (hVP k.val)
            (D k.val)).mp (mem_iInter.mp (hgG' ⟨x, hp⟩) k) hx
        · have h := heq' x (fun h => hp (hVP j.val x h))
          change (A.coordinates (i k.val) ⟨x, hVP k.val x hx⟩ (g' x)).val ∈ D k.val
          rw [h]
          exact hadm k x hx
      · intro k hk x hx
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hCj x hx
        · exact hpres' x (hCu k hk x hx)
      · intro x hx
        exact (heq' x (fun h => Set.disjoint_left.mp (hVS j.val) h hx)).trans (heq x hx)
  obtain ⟨g, hg, _, hpres, hgc, heq⟩ := aux Finset.univ
  refine ⟨g, hg, hpres, ?_, heq⟩
  intro x hx
  by_cases hw : x ∈ W
  · have h : ∀ᶠ y in 𝓝 x, A.SmoothAt f y := mem_interior_iff_mem_nhds.mp hw
    exact h.mono hpres
  · obtain ⟨y, hy⟩ := mem_iUnion.mp (ht (show x ∈ L from ⟨hx, hw⟩))
    obtain ⟨hyt, hxy⟩ := mem_iUnion.mp hy
    exact (isOpen_interior.eventually_mem hxy).mono fun z hz =>
      hgc ⟨y, hyt⟩ (Finset.mem_univ _) z (interior_subset hz)

private theorem SectionAtlas.smooth
    [T2Space X] [SecondCountableTopology X] [IsManifold (𝓘(ℝ, Model d)) ∞ X]
    (f : ∀ x, Y x) (hf : ∀ x, A.ContinuousAt f x)
    (hcover : ∀ x : X, ∃ i, A.active i ∧ x ∈ A.patch i) :
    ∃ g : ∀ x, Y x, (∀ x, A.ContinuousAt g x) ∧ ∀ x, A.SmoothAt g x := by
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Model d) X
  obtain ⟨g, hg, hgs⟩ := locally_of_compact_improvement
    (Good := A.ContinuousAt) (RegularAt := A.SmoothNear)
    (fun h => A.continuous_congr h) (fun h => A.smoothNear_congr h)
    (fun f _ _ hS hT _ hf hfs => by
      obtain ⟨g, hg, _, hs, heq⟩ := A.compact_improvement f hf hS.isClosed hT hfs
        (fun x _ => hcover x)
      exact ⟨g, hg, hs, fun x hx => heq x hx⟩) f hf
  exact ⟨g, hg, fun x => (hgs x).self_of_nhds⟩
end SectionAtlas
end OMA

namespace OMA
open S_mo_343536 TopologicalSpace Set
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology

section Regularity

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Model d) X]
variable {s : Prop} {U V : Opens X}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem regular_const (v : E) : Regular (d := d) s U (fun _ => v) :=
  ⟨continuous_const, fun _ => contMDiff_const⟩

private theorem regular_restrict {f : V → E} (h : U ≤ V)
    (hf : Regular (d := d) s V f) :
    Regular (d := d) s U (fun p => f (Opens.inclusion h p)) :=
  ⟨hf.1.comp (continuous_inclusion h), fun hs =>
    (hf.2 hs).comp (contMDiff_inclusion h)⟩

private theorem regular_clm_apply {f : U → E →L[ℝ] F} {v : U → E}
    (hf : Regular (d := d) s U f) (hv : Regular (d := d) s U v) :
    Regular (d := d) s U (fun p => f p (v p)) :=
  ⟨hf.1.clm_apply hv.1, fun hs => (hf.2 hs).clm_apply (hv.2 hs)⟩

private theorem regular_clm_of_eval [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {f : U → E →L[ℝ] F}
    (hf : ∀ v, Regular (d := d) s U (fun p => f p v)) :
    Regular (d := d) s U f := by
  classical
  let b := Module.finBasis ℝ E
  let W : (Fin (Module.finrank ℝ E) → F) →ₗ[ℝ] (E →L[ℝ] F) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (b.constr ℝ).toLinearMap
  have hW (p : U) : W (fun i => f p (b i)) = f p := by
    have h : (W (fun i => f p (b i))).toLinearMap = (f p).toLinearMap := by
      apply b.ext
      intro i
      change b.constr ℝ (fun j => f p (b j)) (b i) = f p (b i)
      exact b.constr_basis ℝ _ i
    exact DFunLike.ext _ _ fun x => LinearMap.congr_fun h x
  let K := W.toContinuousLinearMap
  have hK : (fun p : U => K (fun i => f p (b i))) = f := funext hW
  rw [← hK]
  exact ⟨K.continuous.comp (continuous_pi fun i => (hf (b i)).1),
    fun hs => K.contMDiff.comp (contMDiff_pi_space.2 fun i => (hf (b i)).2 hs)⟩

private theorem regular_linear_apply [NormedSpace ℂ E] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {f : U → E →ₗ[ℂ] F} {v : U → E}
    (hf : ∀ w, Regular (d := d) s U (fun p => f p w))
    (hv : Regular (d := d) s U v) : Regular (d := d) s U (fun p => f p (v p)) := by
  let g : U → E →L[ℝ] F := fun p => ((f p).restrictScalars ℝ).toContinuousLinearMap
  have hg (w : E) : Regular (d := d) s U (fun p => g p w) := hf w
  exact regular_clm_apply (regular_clm_of_eval hg) hv

private theorem regular_add {f g : U → E}
    (hf : Regular (d := d) s U f) (hg : Regular (d := d) s U g) :
    Regular (d := d) s U (fun p => f p + g p) :=
  ⟨hf.1.add hg.1, fun hs => (hf.2 hs).add (hg.2 hs)⟩


private theorem regular_linear_inverse [NormedSpace ℂ E] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : U → E ≃ₗ[ℂ] F}
    (hf : ∀ w, Regular (d := d) s U (fun p => f p w)) (v : F) :
    Regular (d := d) s U (fun p => (f p).symm v) := by
  let t (p : U) := ((f p).restrictScalars ℝ).toContinuousLinearEquiv
  let u (p : U) : E →L[ℝ] F := t p
  have hu : Regular (d := d) s U u := regular_clm_of_eval hf
  let inv := ContinuousLinearMap.inverse (R := ℝ) (M := E) (M₂ := F)
  have hInv (p : U) : ContDiffAt ℝ ∞ inv (u p) := contDiffAt_map_inverse (t p)
  have hr : Regular (d := d) s U (inv ∘ u) := by
    refine ⟨continuous_iff_continuousAt.mpr fun p => (hInv p).continuousAt.comp hu.1.continuousAt,
      fun hs p => ((hInv p).contMDiffAt).comp p ((hu.2 hs).contMDiffAt)⟩
  have H := regular_clm_apply hr (regular_const v)
  simp only [Function.comp_apply, u, inv, ContinuousLinearMap.inverse_equiv] at H
  exact H

end Regularity

section CocycleIso

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Model d) X]
variable {Fiber : ℕ → Type} [∀ n, NormedAddCommGroup (Fiber n)] [∀ n, NormedSpace ℝ (Fiber n)]
variable {Iso : ℕ → ℕ → Type} [∀ m n, EquivLike (Iso m n) (Fiber m) (Fiber n)]
variable {a b s : Prop}

private structure CocycleIso (A : LocalCocycle (d := d) (X := X) a Fiber Iso)
    (B : LocalCocycle (d := d) (X := X) b Fiber Iso) (smooth : Prop) where
  map : ∀ i, (A.patch i ⊓ B.patch i : Opens X) → Iso (A.sizeIndex i) (B.sizeIndex i)
  regular : ∀ i v, Regular (d := d) smooth _ (fun p => map i p v)
  inverse_regular : ∀ i v, Regular (d := d) smooth _ (fun p => EquivLike.inv (map i p) v)
  compatible : ∀ i j x (hi : x ∈ (A.patch i ⊓ B.patch i : Opens X))
      (hj : x ∈ (A.patch j ⊓ B.patch j : Opens X)) v,
    map j ⟨x, hj⟩ (A.transition i j ⟨x, hi.1, hj.1⟩ v) =
      B.transition i j ⟨x, hi.2, hj.2⟩ (map i ⟨x, hi⟩ v)

private def CocycleIso.reverse
    (swap : ∀ {m n}, Iso m n → Iso n m)
    (hswap : ∀ {m n} (e : Iso m n) (v : Fiber n), swap e v = EquivLike.inv e v)
    {A : LocalCocycle (d := d) (X := X) a Fiber Iso}
    {B : LocalCocycle (d := d) (X := X) b Fiber Iso} (f : CocycleIso A B s) :
    CocycleIso B A s where
  map i p := swap (f.map i ⟨p, p.2.2, p.2.1⟩)
  regular i v := by
    simp only [hswap]
    exact regular_restrict (show B.patch i ⊓ A.patch i ≤ A.patch i ⊓ B.patch i from le_inf inf_le_right inf_le_left) (f.inverse_regular i v)
  inverse_regular i v := by
    have h {m n} (e : Iso m n) (u : Fiber m) : EquivLike.inv (swap e) u = e u := by
      apply EquivLike.injective (swap e)
      rw [EquivLike.apply_inv_apply, hswap, EquivLike.inv_apply_apply]
    simp only [h]
    exact regular_restrict (show B.patch i ⊓ A.patch i ≤ A.patch i ⊓ B.patch i from le_inf inf_le_right inf_le_left) (f.regular i v)
  compatible i j x hi hj v := by
    simp only [hswap]
    apply EquivLike.injective (f.map j ⟨x, hj.2, hj.1⟩)
    rw [EquivLike.apply_inv_apply,
      f.compatible i j x ⟨hi.2, hi.1⟩ ⟨hj.2, hj.1⟩, EquivLike.apply_inv_apply]

private theorem cocycle_transition_self (A : LocalCocycle (d := d) (X := X) a Fiber Iso)
    (i : X) (p : (A.patch i ⊓ A.patch i : Opens X)) (v : Fiber (A.sizeIndex i)) :
    A.transition i i p v = v :=
  (EquivLike.injective (A.transition i i p)) (A.cocycle i i i p p.2.1 p.2.1 p.2.1 v)

private def restrictCocycle (A : LocalCocycle (d := d) (X := X) a Fiber Iso)
    (U : X → Opens X) (hU : ∀ i, U i ≤ A.patch i) (h : ∀ i, i ∈ U i) :
    LocalCocycle (d := d) (X := X) a Fiber Iso where
  patch := U
  mem_patch := h
  sizeIndex := A.sizeIndex
  transition i j p := A.transition i j (Opens.inclusion (inf_le_inf (hU i) (hU j)) p)
  regular i j v := regular_restrict (inf_le_inf (hU i) (hU j)) (A.regular i j v)
  cocycle i j k x hi hj hk v := A.cocycle i j k x (hU i hi) (hU j hj) (hU k hk) v

end CocycleIso

section CompactCover

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]

private theorem exists_compact_chart_cover [Nonempty X] (U : X → Opens X)
    (hU : ∀ i, i ∈ U i) :
    ∃ (c : ℕ → X) (K : ℕ → Set X), (∀ n, IsCompact (K n)) ∧
      (∀ n, K n ⊆ U (c n)) ∧ (∀ x, ∃ n, x ∈ interior (K n)) := by
  choose K hK hc hKU using fun x => exists_compact_subset (U x).isOpen (hU x)
  have hcover : (univ : Set X) ⊆ ⋃ x, interior (K x) := by
    intro x _
    exact mem_iUnion.mpr ⟨x, hc x⟩
  obtain ⟨c, h⟩ := isLindelof_univ.indexed_countable_subcover
    (fun x => interior (K x)) (fun _ => isOpen_interior) hcover
  exact ⟨c, K ∘ c, fun n => hK (c n), fun n => hKU (c n),
    fun x => mem_iUnion.mp (h (mem_univ x))⟩

end CompactCover

section GaugeAssembly

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Model d) X]
variable {Fiber : ℕ → Type} [∀ n, NormedAddCommGroup (Fiber n)] [∀ n, NormedSpace ℝ (Fiber n)]
variable [∀ n, NormedSpace ℂ (Fiber n)] [∀ n, IsScalarTower ℝ ℂ (Fiber n)]
variable [∀ n, FiniteDimensional ℝ (Fiber n)]
variable {Iso : ℕ → ℕ → Type} [∀ m n, EquivLike (Iso m n) (Fiber m) (Fiber n)]
variable {s : Prop}

private theorem transition_inverse (A : LocalCocycle (d := d) (X := X) s Fiber Iso)
    (i j : X) (x : X) (hi : x ∈ A.patch i) (hj : x ∈ A.patch j) (v : Fiber (A.sizeIndex j)) :
    EquivLike.inv (A.transition i j ⟨x, hi, hj⟩) v = A.transition j i ⟨x, hj, hi⟩ v := by
  apply EquivLike.injective (A.transition i j ⟨x, hi, hj⟩)
  rw [EquivLike.apply_inv_apply, A.cocycle j i j x hj hi hj, cocycle_transition_self]

private theorem assemble_gauged_cover
    (chain : ∀ {l m n}, Iso l m → Iso m n → Iso l n)
    (hchain : ∀ {l m n} (e : Iso l m) (f : Iso m n) v, chain e f v = f (e v))
    (lin : ∀ {m n}, Iso m n → Fiber m →ₗ[ℂ] Fiber n)
    (hlin : ∀ {m n} (e : Iso m n) (v : Fiber m), lin e v = e v)
    (invLin : ∀ {m n}, Iso m n → Fiber n →ₗ[ℂ] Fiber m)
    (hinvLin : ∀ {m n} (e : Iso m n) (v : Fiber n), invLin e v = EquivLike.inv e v)
    (A : LocalCocycle (d := d) (X := X) s Fiber Iso)
    {J : Type*} (c : J → X) (V : J → Opens X)
    (hV : ∀ n, V n ≤ A.patch (c n)) (hcover : ∀ x : X, ∃ n, x ∈ V n)
    (g : ∀ n, V n → Iso (A.sizeIndex (c n)) (A.sizeIndex (c n)))
    (hg : ∀ n v, Regular (d := d) False (V n) (fun p => g n p v))
    (hgi : ∀ n v, Regular (d := d) False (V n) (fun p => EquivLike.inv (g n p) v))
    (t : ∀ n m, (V n ⊓ V m : Opens X) → Iso (A.sizeIndex (c n)) (A.sizeIndex (c m)))
    (ht : ∀ n m v, Regular (d := d) True (V n ⊓ V m) (fun p => t n m p v))
    (hcompat : ∀ n m (x : X) (hn : x ∈ V n) (hm : x ∈ V m) v,
      g m ⟨x, hm⟩ (t n m ⟨x, hn, hm⟩ v) =
        A.transition (c n) (c m) ⟨x, hV n hn, hV m hm⟩ (g n ⟨x, hn⟩ v)) :
    ∃ B : LocalCocycle (d := d) (X := X) True Fiber Iso, Nonempty (CocycleIso B A False) := by
  classical
  choose b hb using hcover
  let B : LocalCocycle (d := d) (X := X) True Fiber Iso :=
    { patch := fun i => V (b i)
      mem_patch := hb
      sizeIndex := fun i => A.sizeIndex (c (b i))
      transition := fun i j p => t (b i) (b j) p
      regular := fun i j v => ht (b i) (b j) v
      cocycle := by
        intro i j k x hi hj hk v
        apply EquivLike.injective (g (b k) ⟨x, hk⟩)
        rw [hcompat (b j) (b k) x hj hk, hcompat (b i) (b j) x hi hj,
          A.cocycle (c (b i)) (c (b j)) (c (b k)) x
            (hV (b i) hi) (hV (b j) hj) (hV (b k) hk),
          hcompat (b i) (b k) x hi hk] }
  let U i := B.patch i ⊓ A.patch i
  have incV (i : X) : U i ≤ V (b i) := inf_le_left
  have incA (i : X) : U i ≤ A.patch (c (b i)) ⊓ A.patch i :=
    le_inf ((incV i).trans (hV (b i))) inf_le_right
  let G (i : X) (p : U i) := g (b i) (Opens.inclusion (incV i) p)
  let T (i : X) (p : U i) := A.transition (c (b i)) i (Opens.inclusion (incA i) p)
  let T' (i : X) (p : U i) :=
    A.transition i (c (b i)) ⟨p, p.2.2, hV (b i) (incV i p.2)⟩
  have hTinv (i : X) (p : U i) v : EquivLike.inv (T i p) v = T' i p v :=
    transition_inverse A _ _ _ (hV (b i) (incV i p.2)) p.2.2 v
  have hinv (i : X) (p : U i) v :
      EquivLike.inv (chain (G i p) (T i p)) v = EquivLike.inv (G i p) (T' i p v) := by
    apply EquivLike.injective (chain (G i p) (T i p))
    rw [EquivLike.apply_inv_apply, hchain, EquivLike.apply_inv_apply, ← hTinv i p v,
      EquivLike.apply_inv_apply]
  refine ⟨B, ⟨⟨fun i p => chain (G i p) (T i p), ?_, ?_, ?_⟩⟩⟩
  · intro i v
    simp only [hchain]
    have h (w : Fiber (B.sizeIndex i)) :
        Regular (d := d) False (U i) (fun p => lin (T i p) w) := by
      simp only [hlin]
      exact ⟨(regular_restrict (incA i) (A.regular (c (b i)) i w)).1, False.elim⟩
    simpa only [hlin] using regular_linear_apply h (regular_restrict (incV i) (hg (b i) v))
  · intro i v
    simp only [hinv]
    have h (w : Fiber (B.sizeIndex i)) :
        Regular (d := d) False (U i) (fun p => invLin (G i p) w) := by
      simpa only [hinvLin] using regular_restrict (incV i) (hgi (b i) w)
    have inc (i : X) : U i ≤ A.patch i ⊓ A.patch (c (b i)) :=
      le_inf inf_le_right ((incV i).trans (hV (b i)))
    have hv : Regular (d := d) False (U i) (fun p => T' i p v) :=
      ⟨(regular_restrict (inc i) (A.regular i (c (b i)) v)).1, False.elim⟩
    simpa only [hinvLin] using regular_linear_apply h hv
  · intro i j x hi hj v
    simp only [hchain]
    have hiV := incV i hi
    have hjV := incV j hj
    have hiA := hV (b i) hiV
    have hjA := hV (b j) hjV
    change A.transition (c (b j)) j ⟨x, hjA, hj.2⟩
        (g (b j) ⟨x, hjV⟩ (t (b i) (b j) ⟨x, hiV, hjV⟩ v)) =
      A.transition i j ⟨x, hi.2, hj.2⟩
        (A.transition (c (b i)) i ⟨x, hiA, hi.2⟩ (g (b i) ⟨x, hiV⟩ v))
    rw [hcompat (b i) (b j) x hiV hjV,
      A.cocycle (c (b i)) (c (b j)) j x hiA hjA hj.2,
      A.cocycle (c (b i)) i j x hiA hi.2 hj.2]

end GaugeAssembly

section CompactGauges

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Model d) X]
variable {Fiber : ℕ → Type} [∀ n, NormedAddCommGroup (Fiber n)] [∀ n, NormedSpace ℝ (Fiber n)]
variable {Iso : ℕ → ℕ → Type} [∀ m n, EquivLike (Iso m n) (Fiber m) (Fiber n)]
variable {s : Prop}

private def inside (K : Set X) : Opens X := ⟨interior K, isOpen_interior⟩

private structure CompactGauges (A : LocalCocycle (d := d) (X := X) s Fiber Iso) where
  index : ℕ → X
  compact : ℕ → Set X
  isCompact : ∀ n, IsCompact (compact n)
  subset_patch : ∀ n, compact n ⊆ A.patch (index n)
  interiors_cover : ∀ x : X, ∃ n, x ∈ interior (compact n)
  gauge : ∀ n, A.patch (index n) → Iso (A.sizeIndex (index n)) (A.sizeIndex (index n))
  continuous : ∀ n v, Regular (d := d) False (A.patch (index n)) (fun p => gauge n p v)
  continuous_inverse : ∀ n v,
    Regular (d := d) False (A.patch (index n)) (fun p => EquivLike.inv (gauge n p) v)
  transition : ∀ n m, (inside (compact n) ⊓ inside (compact m) : Opens X) →
    Iso (A.sizeIndex (index n)) (A.sizeIndex (index m))
  smooth_transition : ∀ n m v,
    Regular (d := d) True (inside (compact n) ⊓ inside (compact m)) (fun p => transition n m p v)
  compatible : ∀ n m (x : X) (hn : x ∈ interior (compact n)) (hm : x ∈ interior (compact m)) v,
    gauge m ⟨x, subset_patch m (interior_subset hm)⟩ (transition n m ⟨x, hn, hm⟩ v) =
      A.transition (index n) (index m)
        ⟨x, subset_patch n (interior_subset hn), subset_patch m (interior_subset hm)⟩
        (gauge n ⟨x, subset_patch n (interior_subset hn)⟩ v)

private theorem CompactGauges.assemble
    [∀ n, NormedSpace ℂ (Fiber n)] [∀ n, IsScalarTower ℝ ℂ (Fiber n)]
    [∀ n, FiniteDimensional ℝ (Fiber n)]
    (chain : ∀ {l m n}, Iso l m → Iso m n → Iso l n)
    (hchain : ∀ {l m n} (e : Iso l m) (f : Iso m n) v, chain e f v = f (e v))
    (lin : ∀ {m n}, Iso m n → Fiber m →ₗ[ℂ] Fiber n)
    (hlin : ∀ {m n} (e : Iso m n) (v : Fiber m), lin e v = e v)
    (invLin : ∀ {m n}, Iso m n → Fiber n →ₗ[ℂ] Fiber m)
    (hinvLin : ∀ {m n} (e : Iso m n) (v : Fiber n), invLin e v = EquivLike.inv e v)
    {A : LocalCocycle (d := d) (X := X) s Fiber Iso} (G : CompactGauges A) :
    ∃ B : LocalCocycle (d := d) (X := X) True Fiber Iso, Nonempty (CocycleIso B A False) := by
  have hV (n : ℕ) : inside (G.compact n) ≤ A.patch (G.index n) :=
    interior_subset.trans (G.subset_patch n)
  refine assemble_gauged_cover (Fiber := Fiber) (Iso := Iso)
    (@chain) (@hchain) (@lin) (@hlin) (@invLin) (@hinvLin) A G.index
    (fun n => inside (G.compact n)) hV G.interiors_cover
    (fun n p => G.gauge n (Opens.inclusion (hV n) p))
    (fun n v => regular_restrict (hV n) (G.continuous n v))
    (fun n v => regular_restrict (hV n) (G.continuous_inverse n v))
    G.transition ?_ ?_
  · exact G.smooth_transition
  · intro n m x hn hm v
    exact G.compatible n m x hn hm v

end CompactGauges


section Tensor

open Matrix TensorProduct
open scoped Kronecker

private theorem endomorphismTransition_refl (m : ℕ) :
    endomorphismTransition (LinearEquiv.refl ℂ (FiberVector m)) = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro M
  apply Matrix.toLinAlgEquiv'.injective
  apply LinearMap.ext
  intro v
  simp [endomorphismTransition, LinearEquiv.conjAlgEquiv_apply]

private theorem endomorphismTransition_trans {m n p : ℕ}
    (e : FiberVector m ≃ₗ[ℂ] FiberVector n) (f : FiberVector n ≃ₗ[ℂ] FiberVector p) :
    endomorphismTransition (e.trans f) =
      (endomorphismTransition e).trans (endomorphismTransition f) := by
  apply AlgEquiv.ext
  intro M
  apply Matrix.toLinAlgEquiv'.injective
  apply LinearMap.ext
  intro v
  simp [endomorphismTransition, LinearEquiv.conjAlgEquiv_apply]

private theorem tensorTransition_kronecker {m n p q : ℕ}
    (e : FiberMatrix m ≃ₐ[ℂ] FiberMatrix p) (f : FiberMatrix n ≃ₐ[ℂ] FiberMatrix q)
    (M : FiberMatrix m) (N : FiberMatrix n) :
    tensorTransition e f (M ⊗ₖ N) = e M ⊗ₖ f N := by
  have h (m n : ℕ) (M : FiberMatrix m) (N : FiberMatrix n) :
      kroneckerAlgEquiv (Fin (m + 1)) (Fin (n + 1)) ℂ (M ⊗ₜ[ℂ] N) = M ⊗ₖ N := by
    simp
  rw [← h m n M N, ← h p q (e M) (f N)]
  simp only [tensorTransition, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  rfl

private theorem tensorTransition_trans {m n p q r s : ℕ}
    (a : FiberMatrix m ≃ₐ[ℂ] FiberMatrix p) (b : FiberMatrix n ≃ₐ[ℂ] FiberMatrix q)
    (c : FiberMatrix p ≃ₐ[ℂ] FiberMatrix r) (e : FiberMatrix q ≃ₐ[ℂ] FiberMatrix s) :
    tensorTransition (a.trans c) (b.trans e) =
      (tensorTransition a b).trans (tensorTransition c e) := by
  apply AlgEquiv.ext
  intro M
  obtain ⟨T, rfl⟩ := (kroneckerAlgEquiv (Fin (m + 1)) (Fin (n + 1)) ℂ).surjective M
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul U V => simp [tensorTransition_kronecker]
  | add U V hU hV => simpa only [map_add] using congrArg₂ (· + ·) hU hV

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Model d) X]
variable {s : Prop} {U : Opens X}

private theorem regular_kronecker {m n : ℕ} {f : U → FiberMatrix m} {g : U → FiberMatrix n}
    (hf : Regular (d := d) s U f) (hg : Regular (d := d) s U g) :
    Regular (d := d) s U (fun p => f p ⊗ₖ g p) := by
  constructor
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_pi_iff.mp (continuous_pi_iff.mp hf.1 i.1) j.1).mul
      (continuous_pi_iff.mp (continuous_pi_iff.mp hg.1 i.2) j.2)
  · intro hs
    apply contMDiff_pi_space.mpr
    intro i
    apply contMDiff_pi_space.mpr
    intro j
    have hm : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) :=
      contDiff_fst.mul contDiff_snd
    exact hm.contMDiff.comp
      ((contMDiff_pi_space.mp (contMDiff_pi_space.mp (hf.2 hs) i.1) j.1).prodMk_space
        (contMDiff_pi_space.mp (contMDiff_pi_space.mp (hg.2 hs) i.2) j.2))

private theorem regular_tensorTransition {m n p q : ℕ}
    {e : U → FiberMatrix m ≃ₐ[ℂ] FiberMatrix p} {f : U → FiberMatrix n ≃ₐ[ℂ] FiberMatrix q}
    (he : ∀ M, Regular (d := d) s U fun x => e x M)
    (hf : ∀ N, Regular (d := d) s U fun x => f x N)
    (M : ProductMatrix m n) :
    Regular (d := d) s U (fun x => tensorTransition (e x) (f x) M) := by
  obtain ⟨T, rfl⟩ := (kroneckerAlgEquiv (Fin (m + 1)) (Fin (n + 1)) ℂ).surjective M
  induction T using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using (regular_const (d := d) (U := U) (s := s) (0 : ProductMatrix p q))
  | tmul A B =>
    simpa only [kroneckerAlgEquiv_apply, kroneckerLinearEquiv_tmul, tensorTransition_kronecker]
      using regular_kronecker (he A) (hf B)
  | add A B hA hB =>
    simpa only [map_add] using regular_add hA hB

end Tensor

section Comparison

open Matrix TensorProduct
open scoped Kronecker

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Model d) X]
variable {s a b c e : Prop}

private theorem regular_endomorphismTransition {U : Opens X} {m n : ℕ}
    {g : U → FiberVector m ≃ₗ[ℂ] FiberVector n}
    (hg : ∀ v, Regular (d := d) s U fun p => g p v)
    (hgi : ∀ w, Regular (d := d) s U fun p => (g p).symm w)
    (M : FiberMatrix m) :
    Regular (d := d) s U (fun p => endomorphismTransition (g p) M) := by
  have h (j : Fin (n + 1)) :
      Regular (d := d) s U (fun p => g p (M *ᵥ ((g p).symm (Pi.single j 1)))) :=
    regular_linear_apply (f := fun p => (g p).toLinearMap) hg
      (regular_linear_apply (f := fun _ => Matrix.toLinAlgEquiv' M)
        (fun v => regular_const _) (hgi (Pi.single j 1)))
  have he (p : U) (i j : Fin (n + 1)) :
      endomorphismTransition (g p) M i j = (g p (M *ᵥ ((g p).symm (Pi.single j 1)))) i := by
    simp [endomorphismTransition, LinearEquiv.conjAlgEquiv_apply, Matrix.toLinAlgEquiv'_symm,
      LinearMap.toMatrixAlgEquiv', LinearMap.toMatrix'_apply]
  exact ⟨continuous_pi fun i => continuous_pi fun j => by
      simpa only [he] using continuous_pi_iff.mp (h j).1 i,
    fun hs => contMDiff_pi_space.mpr fun i => contMDiff_pi_space.mpr fun j => by
      simpa only [he] using contMDiff_pi_space.mp ((h j).2 hs) i⟩

private theorem tensor_natural {m n p q m' n' p' q' : ℕ}
    (a : FiberMatrix m ≃ₐ[ℂ] FiberMatrix p) (a' : FiberMatrix m' ≃ₐ[ℂ] FiberMatrix p')
    (u : FiberMatrix m ≃ₐ[ℂ] FiberMatrix m') (v : FiberMatrix p ≃ₐ[ℂ] FiberMatrix p')
    (b : FiberVector n ≃ₗ[ℂ] FiberVector q) (b' : FiberVector n' ≃ₗ[ℂ] FiberVector q')
    (g : FiberVector n ≃ₗ[ℂ] FiberVector n') (h : FiberVector q ≃ₗ[ℂ] FiberVector q')
    (ha : ∀ M, v (a M) = a' (u M)) (hb : ∀ w, h (b w) = b' (g w))
    (M : ProductMatrix m n) :
    tensorTransition v (endomorphismTransition h) (tensorTransition a (endomorphismTransition b) M) =
      tensorTransition a' (endomorphismTransition b')
        (tensorTransition u (endomorphismTransition g) M) := by
  have hea : a.trans v = u.trans a' := AlgEquiv.ext ha
  have heb : b.trans h = g.trans b' := LinearEquiv.ext hb
  change ((tensorTransition a (endomorphismTransition b)).trans
      (tensorTransition v (endomorphismTransition h))) M =
    ((tensorTransition u (endomorphismTransition g)).trans
      (tensorTransition a' (endomorphismTransition b'))) M
  rw [← tensorTransition_trans, ← tensorTransition_trans, ← endomorphismTransition_trans,
    ← endomorphismTransition_trans, hea, heb]

private def stablePatch (A : AzumayaData X (d := d) a) (E : VectorData X (d := d) e)
    (B : AzumayaData X (d := d) b) (F : VectorData X (d := d) c) (i : X) : Opens X :=
  (A.patch i ⊓ E.patch i) ⊓ (B.patch i ⊓ F.patch i)

private noncomputable def stableTransition (A : AzumayaData X (d := d) a) (E : VectorData X (d := d) e)
    (i j : X) (x : X) (hi : x ∈ (A.patch i ⊓ E.patch i : Opens X))
    (hj : x ∈ (A.patch j ⊓ E.patch j : Opens X)) :
    ProductMatrix (A.sizeIndex i) (E.sizeIndex i) ≃ₐ[ℂ] ProductMatrix (A.sizeIndex j) (E.sizeIndex j) :=
  tensorTransition (A.transition i j ⟨x, hi.1, hj.1⟩)
    (endomorphismTransition (E.transition i j ⟨x, hi.2, hj.2⟩))

private structure StableIso (s : Prop) (A : AzumayaData X (d := d) a)
    (E : VectorData X (d := d) e) (B : AzumayaData X (d := d) b) (F : VectorData X (d := d) c) where
  map : ∀ i, stablePatch A E B F i →
    ProductMatrix (A.sizeIndex i) (E.sizeIndex i) ≃ₐ[ℂ] ProductMatrix (B.sizeIndex i) (F.sizeIndex i)
  regular : ∀ i M, Regular (d := d) s _ (fun p => map i p M)
  compatible : ∀ i j x (hi : x ∈ stablePatch A E B F i) (hj : x ∈ stablePatch A E B F j) M,
    map j ⟨x, hj⟩ (stableTransition A E i j x hi.1 hj.1 M) =
      stableTransition B F i j x hi.2 hj.2 (map i ⟨x, hi⟩ M)

private theorem brauerEquivalent_iff_stableIso (A B : AzumayaData X (d := d) s) :
    BrauerEquivalent A B ↔ ∃ E F : VectorData X (d := d) s, Nonempty (StableIso s A E B F) :=
  ⟨fun ⟨E, F, m, hr, hc⟩ => ⟨E, F, ⟨m, hr, hc⟩⟩,
    fun ⟨E, F, ⟨m, hr, hc⟩⟩ => ⟨E, F, m, hr, hc⟩⟩

private def trivialLine (s : Prop) : VectorData X (d := d) s where
  patch _ := ⊤
  mem_patch _ := Set.mem_univ _
  sizeIndex _ := 0
  transition _ _ _ := LinearEquiv.refl ℂ _
  regular _ _ _ := regular_const _
  cocycle _ _ _ _ _ _ _ _ := rfl

private noncomputable def stableIso_of_cocycleIso
    {A : AzumayaData X (d := d) a} {B : AzumayaData X (d := d) b}
    (f : CocycleIso A B s) :
    StableIso s A (trivialLine a) B (trivialLine b) where
  map i p := tensorTransition (f.map i ⟨p, p.2.1.1, p.2.2.1⟩)
    (endomorphismTransition (LinearEquiv.refl ℂ (FiberVector 0)))
  regular i M :=
    regular_tensorTransition
      (fun T => regular_restrict
        (show stablePatch A (trivialLine a) B (trivialLine b) i ≤ A.patch i ⊓ B.patch i
          from fun _ hx => ⟨hx.1.1, hx.2.1⟩) (f.regular i T))
      (fun _ => regular_const _) M
  compatible i j x hi hj M :=
    tensor_natural _ _ _ _ _ _ _ _ (f.compatible i j x ⟨hi.1.1, hi.2.1⟩ ⟨hj.1.1, hj.2.1⟩)
      (fun _ => rfl) M

end Comparison

section Transport

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Model d) X]
variable {s a b c e a' b' c' e' : Prop}

private theorem transportStable
    {A : AzumayaData X (d := d) a} {E : VectorData X (d := d) e}
    {B : AzumayaData X (d := d) b} {F : VectorData X (d := d) c}
    {A' : AzumayaData X (d := d) a'} {E' : VectorData X (d := d) e'}
    {B' : AzumayaData X (d := d) b'} {F' : VectorData X (d := d) c'}
    (u : CocycleIso A' A s) (v : CocycleIso B B' s)
    (g : CocycleIso E' E s) (h : CocycleIso F F' s) (f : StableIso s A E B F) :
    ∃ (E'' : VectorData X (d := d) e') (F'' : VectorData X (d := d) c'),
      Nonempty (StableIso s A' E'' B' F'') := by
  let V i := stablePatch A' E' B' F' i ⊓ stablePatch A E B F i
  have memV (i : X) : i ∈ V i :=
    ⟨⟨⟨A'.mem_patch i, E'.mem_patch i⟩, B'.mem_patch i, F'.mem_patch i⟩,
      ⟨A.mem_patch i, E.mem_patch i⟩, B.mem_patch i, F.mem_patch i⟩
  let E'' := restrictCocycle E' V (fun _ _ hx => hx.1.1.2) memV
  let F'' := restrictCocycle F' V (fun _ _ hx => hx.1.2.2) memV
  let U := stablePatch A' E'' B' F''
  have leV (i : X) : U i ≤ V i := fun _ hx => hx.1.2
  have incOld (i : X) : U i ≤ stablePatch A E B F i := (leV i).trans inf_le_right
  have incA (i : X) : U i ≤ A'.patch i ⊓ A.patch i :=
    fun _ hx => ⟨(leV i hx).1.1.1, (leV i hx).2.1.1⟩
  have incE (i : X) : U i ≤ E'.patch i ⊓ E.patch i :=
    fun _ hx => ⟨(leV i hx).1.1.2, (leV i hx).2.1.2⟩
  have incB (i : X) : U i ≤ B.patch i ⊓ B'.patch i :=
    fun _ hx => ⟨(leV i hx).2.2.1, (leV i hx).1.2.1⟩
  have incF (i : X) : U i ≤ F.patch i ⊓ F'.patch i :=
    fun _ hx => ⟨(leV i hx).2.2.2, (leV i hx).1.2.2⟩
  let L (i : X) (p : U i) :=
    tensorTransition (u.map i (Opens.inclusion (incA i) p))
      (endomorphismTransition (g.map i (Opens.inclusion (incE i) p)))
  let R (i : X) (p : U i) :=
    tensorTransition (v.map i (Opens.inclusion (incB i) p))
      (endomorphismTransition (h.map i (Opens.inclusion (incF i) p)))
  have hL (i : X) (M : ProductMatrix (A'.sizeIndex i) (E'.sizeIndex i)) :
      Regular (d := d) s (U i) (fun p => L i p M) :=
    regular_tensorTransition
      (fun N => regular_restrict (incA i) (u.regular i N))
      (regular_endomorphismTransition (fun v => regular_restrict (incE i) (g.regular i v))
        (fun w => regular_restrict (incE i) (g.inverse_regular i w))) M
  have hR (i : X) (M : ProductMatrix (B.sizeIndex i) (F.sizeIndex i)) :
      Regular (d := d) s (U i) (fun p => R i p M) :=
    regular_tensorTransition
      (fun N => regular_restrict (incB i) (v.regular i N))
      (regular_endomorphismTransition (fun v => regular_restrict (incF i) (h.regular i v))
        (fun w => regular_restrict (incF i) (h.inverse_regular i w))) M
  refine ⟨E'', F'', ⟨⟨fun i p =>
    (L i p).trans ((f.map i (Opens.inclusion (incOld i) p)).trans (R i p)), ?_, ?_⟩⟩⟩
  · intro i M
    exact regular_linear_apply (f := fun p => (R i p).toLinearMap) (hR i)
      (regular_linear_apply (f := fun p => (f.map i (Opens.inclusion (incOld i) p)).toLinearMap)
        (fun N => regular_restrict (incOld i) (f.regular i N)) (hL i M))
  · intro i j x hi hj M
    have hl (N : ProductMatrix (A'.sizeIndex i) (E'.sizeIndex i)) :
        L j ⟨x, hj⟩ (stableTransition A' E'' i j x hi.1 hj.1 N) =
          stableTransition A E i j x (incOld i hi).1 (incOld j hj).1 (L i ⟨x, hi⟩ N) :=
      tensor_natural _ _ _ _ _ _ _ _ (u.compatible i j x (incA i hi) (incA j hj))
        (g.compatible i j x (incE i hi) (incE j hj)) N
    have hr (N : ProductMatrix (B.sizeIndex i) (F.sizeIndex i)) :
        R j ⟨x, hj⟩ (stableTransition B F i j x (incOld i hi).2 (incOld j hj).2 N) =
          stableTransition B' F'' i j x hi.2 hj.2 (R i ⟨x, hi⟩ N) :=
      tensor_natural _ _ _ _ _ _ _ _ (v.compatible i j x (incB i hi) (incB j hj))
        (h.compatible i j x (incF i hi) (incF j hj)) N
    change R j ⟨x, hj⟩ (f.map j ⟨x, incOld j hj⟩
        (L j ⟨x, hj⟩ (stableTransition A' E'' i j x hi.1 hj.1 M))) =
      stableTransition B' F'' i j x hi.2 hj.2
        (R i ⟨x, hi⟩ (f.map i ⟨x, incOld i hi⟩ (L i ⟨x, hi⟩ M)))
    exact (congrArg (fun N => R j ⟨x, hj⟩ (f.map j ⟨x, incOld j hj⟩ N)) (hl M)).trans
      ((congrArg (R j ⟨x, hj⟩)
        (f.compatible i j x (incOld i hi) (incOld j hj) (L i ⟨x, hi⟩ M))).trans (hr _))

end Transport


section SectionLinearCoordinates

open Module

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℂ E] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private noncomputable def realCLM (f : E →ₗ[ℂ] F) : E →L[ℝ] F :=
  (f.restrictScalars ℝ).toContinuousLinearMap

private theorem realCLM_apply (f : E →ₗ[ℂ] F) (v : E) : realCLM f v = f v := rfl

private noncomputable def realCLMLinear : (E →ₗ[ℂ] F) →ₗ[ℝ] (E →L[ℝ] F) where
  toFun := realCLM
  map_add' f g := by ext v; rfl
  map_smul' c f := by ext v; rfl

private noncomputable def coefficientLinear {β : Type} [Fintype β] (b : Basis β ℂ E) :
    (β → F) →L[ℝ] (E →L[ℝ] F) :=
  (realCLMLinear.comp (b.constr ℝ).toLinearMap).toContinuousLinearMap

private theorem coefficientLinear_eval {β : Type} [Fintype β] (b : Basis β ℂ E)
    (t : β → F) (i : β) : coefficientLinear b t (b i) = t i :=
  b.constr_basis ℝ t i

private theorem coefficientLinear_reconstruct {β : Type} [Fintype β] (b : Basis β ℂ E)
    (f : E →ₗ[ℂ] F) : coefficientLinear b (fun i => f (b i)) = realCLM f := by
  have h : b.constr ℝ (fun i => f (b i)) = f := by
    apply b.ext
    intro i
    exact b.constr_basis ℝ _ i
  exact congrArg realCLM h

private abbrev RealOperator (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] := E →L[ℝ] F

private theorem clm_algebra_retraction {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (k : ι)
    (a : Matrix ι ι ℂ ≃ₐ[ℂ] Matrix κ κ ℂ) :
    let P := Set.range (fun e : Matrix ι ι ℂ ≃ₐ[ℂ] Matrix κ κ ℂ => realCLM e.toLinearMap)
    ∃ D : Set (RealOperator (Matrix ι ι ℂ) (Matrix κ κ ℂ)), IsOpen D ∧ realCLM a.toLinearMap ∈ D ∧
      ∃ r : (RealOperator (Matrix ι ι ℂ) (Matrix κ κ ℂ)) → (RealOperator (Matrix ι ι ℂ) (Matrix κ κ ℂ)),
        ContDiffOn ℝ ∞ r D ∧ MapsTo r D P ∧ EqOn r id (D ∩ P) := by
  let pull (T : RealOperator (Matrix ι ι ℂ) (Matrix κ κ ℂ)) i j := T (Matrix.single i j 1)
  have hpull : ContDiff ℝ ∞ pull := by
    exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      (ContinuousLinearMap.apply ℝ (Matrix κ κ ℂ) (Matrix.single i j (1 : ℂ))).contDiff
  let pair : (ι → ι → Matrix κ κ ℂ) →L[ℝ] (ι × ι → Matrix κ κ ℂ) :=
    ({toFun := fun z ij => z ij.1 ij.2, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl} : (ι → ι → Matrix κ κ ℂ) →ₗ[ℝ] (ι × ι → Matrix κ κ ℂ)).toContinuousLinearMap
  let push := (coefficientLinear (Matrix.stdBasis ℂ ι ι)).comp pair
  have hpush (b : Matrix ι ι ℂ ≃ₐ[ℂ] Matrix κ κ ℂ) :
      push (algebraCoefficients b) = realCLM b.toLinearMap := by
    change coefficientLinear (Matrix.stdBasis ℂ ι ι)
      (fun ij => b (Matrix.single ij.1 ij.2 1)) = _
    have hb (ij : ι × ι) : Matrix.stdBasis ℂ ι ι ij = Matrix.single ij.1 ij.2 1 := by
      obtain ⟨i, j⟩ := ij
      exact Matrix.stdBasis_eq_single ℂ i j
    simpa only [hb, AlgEquiv.toLinearMap_apply] using
      (coefficientLinear_reconstruct (Matrix.stdBasis ℂ ι ι) b.toLinearMap)
  obtain ⟨U, hU, ha, r, hr, hrR, hrId⟩ := matrix_ambient_retraction k a
  refine ⟨pull ⁻¹' U, hU.preimage hpull.continuous, ha, fun T => push (r (pull T)), ?_, ?_, ?_⟩
  · exact push.contDiff.comp_contDiffOn (hr.comp hpull.contDiffOn fun _ h => h)
  · intro T hT
    obtain ⟨b, hb⟩ := hrR hT
    exact ⟨b, (hpush b).symm.trans (congrArg push hb)⟩
  · rintro T ⟨hT, b, rfl⟩
    change push (r (algebraCoefficients b)) = realCLM b.toLinearMap
    have hfix : r (algebraCoefficients b) = algebraCoefficients b :=
      hrId (show algebraCoefficients b ∈ U ∩ Set.range algebraCoefficients from
        ⟨hT, Set.mem_range_self b⟩)
    exact (congrArg push hfix).trans (hpush b)

private theorem clm_vector_retraction [CompleteSpace E] [FiniteDimensional ℂ E] (a : E ≃ₗ[ℂ] F) :
    let P := Set.range (fun e : E ≃ₗ[ℂ] F => realCLM e.toLinearMap)
    ∃ D : Set (E →L[ℝ] F), IsOpen D ∧ realCLM a.toLinearMap ∈ D ∧
      ∃ r : (E →L[ℝ] F) → (E →L[ℝ] F),
        ContDiffOn ℝ ∞ r D ∧ MapsTo r D P ∧ EqOn r id (D ∩ P) := by
  let b := Module.finBasis ℂ E
  let Q (T : E →L[ℝ] F) := b.constr ℝ (fun i => T (b i))
  let r (T : E →L[ℝ] F) := coefficientLinear b (fun i => T (b i))
  have hr : ContDiff ℝ ∞ r :=
    (coefficientLinear b).contDiff.comp (contDiff_pi.mpr fun i =>
      (ContinuousLinearMap.apply ℝ F (b i)).contDiff)
  let S (T : E →L[ℝ] F) := (realCLM a.symm.toLinearMap).comp (r T)
  have hS : ContDiff ℝ ∞ S := contDiff_const.clm_comp hr
  let D := S ⁻¹' {u | IsUnit u}
  have hD : IsOpen D := Units.isOpen.preimage hS.continuous
  have fix (f : E ≃ₗ[ℂ] F) : r (realCLM f.toLinearMap) = realCLM f.toLinearMap :=
    coefficientLinear_reconstruct b f.toLinearMap
  refine ⟨D, hD, ?_, r, hr.contDiffOn, ?_, ?_⟩
  · change IsUnit ((realCLM a.symm.toLinearMap).comp (r (realCLM a.toLinearMap)))
    rw [fix a]
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr (a.symm.bijective.comp a.bijective)
  · intro T hT
    have h : Function.Bijective (fun x => a.symm (Q T x)) :=
      ContinuousLinearMap.isUnit_iff_bijective.mp hT
    have hQ : Function.Bijective (Q T) := by
      convert a.bijective.comp h using 1
      funext x
      exact (a.apply_symm_apply (Q T x)).symm
    exact ⟨LinearEquiv.ofBijective (Q T) hQ, rfl⟩
  · rintro T ⟨_, f, rfl⟩
    exact fix f

end SectionLinearCoordinates
section LinearSectionAtlas

open Filter Function

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Model d) X]
variable {Y : X → Type*} {ι : Type*} {E F : ι → Type}
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedAddCommGroup (F i)]
variable [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedSpace ℝ (F i)]
variable [∀ i, NormedSpace ℂ (E i)] [∀ i, NormedSpace ℂ (F i)]
variable [∀ i, IsScalarTower ℝ ℂ (E i)] [∀ i, IsScalarTower ℝ ℂ (F i)]
variable [∀ i, FiniteDimensional ℝ (E i)] [∀ i, FiniteDimensional ℝ (F i)]

private theorem regular_realCLM {U : Opens X} {s : Prop} {i j : ι}
    {f : U → E i →ₗ[ℂ] F j}
    (hf : ∀ v, Regular (d := d) s U (fun p => f p v)) :
    Regular (d := d) s U (fun p => realCLM (f p)) :=
  regular_clm_of_eval hf

private noncomputable abbrev linearSectionAtlas
    (U : ι → Opens X) (active : ι → Prop) (T : ι → Type)
    (chart : ∀ i (p : U i), Y p ≃ T i)
    (lin : ∀ i, T i → E i →ₗ[ℂ] F i)
    (inj : ∀ i, Injective (fun a => realCLM (lin i a)))
    (pre : ∀ i j, (U i ⊓ U j : Opens X) → E j →ₗ[ℂ] E i)
    (post : ∀ i j, (U i ⊓ U j : Opens X) → F i →ₗ[ℂ] F j)
    (regPre : ∀ i j v, Regular (d := d) (active i ∧ active j) _
      (fun p => pre i j p v))
    (regPost : ∀ i j v, Regular (d := d) (active i ∧ active j) _
      (fun p => post i j p v))
    (compat : ∀ i j (p : (U i ⊓ U j : Opens X)) (a : Y p) v,
      post i j p (lin i (chart i ⟨p, p.2.1⟩ a) (pre i j p v)) =
        lin j (chart j ⟨p, p.2.2⟩ a) v)
    (retr : ∀ i, active i → ∀ a : T i,
      let P := Set.range (fun a => realCLM (lin i a))
      ∃ D : Set (E i →L[ℝ] F i), IsOpen D ∧ realCLM (lin i a) ∈ D ∧
        ∃ r : (E i →L[ℝ] F i) → (E i →L[ℝ] F i),
          ContDiffOn ℝ ∞ r D ∧ MapsTo r D P ∧ EqOn r id (D ∩ P)) :
    SectionAtlas d X Y ι where
  patch := U
  E i := E i →L[ℝ] F i
  normed _ := inferInstance
  scalar _ := inferInstance
  P i := Set.range (fun a => realCLM (lin i a))
  coordinates i p := (chart i p).trans (Equiv.ofInjective _ (inj i))
  active := active
  change i j p t := (realCLM (post i j p)).comp (t.comp (realCLM (pre i j p)))
  correct i j p a := ContinuousLinearMap.ext (compat i j p a)
  continuous_change i j := by
    have hPre := regular_realCLM (f := pre i j) (regPre i j)
    have hPost := regular_realCLM (f := post i j) (regPost i j)
    exact (hPost.1.comp continuous_fst).clm_comp
      (continuous_snd.clm_comp (hPre.1.comp continuous_fst))
  smooth_change i j ai aj := by
    have h : active i ∧ active j := ⟨ai, aj⟩
    have hPre := regular_realCLM (f := pre i j) (regPre i j)
    have hPost := regular_realCLM (f := post i j) (regPost i j)
    exact ((hPost.2 h).comp contMDiff_fst).clm_comp
      (contMDiff_snd.clm_comp ((hPre.2 h).comp contMDiff_fst))
  retracts i ai p := by
    rintro ⟨a, rfl⟩
    exact retr i ai a

end LinearSectionAtlas
section SmoothStable

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Model d) X]
variable [T2Space X] [SecondCountableTopology X] [IsManifold (𝓘(ℝ, Model d)) ∞ X]

private theorem stableTransition_cocycle (A : AzumayaData X (d := d) True)
    (E : VectorData X (d := d) True) (i j k x : X)
    (hi : x ∈ (A.patch i ⊓ E.patch i : Opens X))
    (hj : x ∈ (A.patch j ⊓ E.patch j : Opens X))
    (hk : x ∈ (A.patch k ⊓ E.patch k : Opens X)) :
    (stableTransition A E i j x hi hj).trans (stableTransition A E j k x hj hk) =
      stableTransition A E i k x hi hk := by
  have ha : (A.transition i j ⟨x, hi.1, hj.1⟩).trans (A.transition j k ⟨x, hj.1, hk.1⟩) =
      A.transition i k ⟨x, hi.1, hk.1⟩ :=
    AlgEquiv.ext (A.cocycle i j k x hi.1 hj.1 hk.1)
  have he : (E.transition i j ⟨x, hi.2, hj.2⟩).trans (E.transition j k ⟨x, hj.2, hk.2⟩) =
      E.transition i k ⟨x, hi.2, hk.2⟩ :=
    LinearEquiv.ext (E.cocycle i j k x hi.2 hj.2 hk.2)
  dsimp only [stableTransition]
  rw [← tensorTransition_trans, ← endomorphismTransition_trans, ha, he]

private theorem stableTransition_self (A : AzumayaData X (d := d) True)
    (E : VectorData X (d := d) True) (i x : X)
    (h : x ∈ (A.patch i ⊓ E.patch i : Opens X))
    (M : ProductMatrix (A.sizeIndex i) (E.sizeIndex i)) :
    stableTransition A E i i x h h M = M :=
  (stableTransition A E i i x h h).injective
    (DFunLike.congr_fun (stableTransition_cocycle A E i i i x h h h) M)

private theorem regular_stableTransition_on (A : AzumayaData X (d := d) True)
    (E : VectorData X (d := d) True) (i j : X) {U : Opens X}
    (hi : U ≤ (A.patch i ⊓ E.patch i : Opens X))
    (hj : U ≤ (A.patch j ⊓ E.patch j : Opens X))
    (M : ProductMatrix (A.sizeIndex i) (E.sizeIndex i)) :
    Regular (d := d) True U (fun p => stableTransition A E i j p (hi p.2) (hj p.2) M) := by
  let ha : U ≤ (A.patch i ⊓ A.patch j : Opens X) :=
    le_inf (hi.trans inf_le_left) (hj.trans inf_le_left)
  let he : U ≤ (E.patch i ⊓ E.patch j : Opens X) :=
    le_inf (hi.trans inf_le_right) (hj.trans inf_le_right)
  let hei : U ≤ (E.patch j ⊓ E.patch i : Opens X) :=
    le_inf (hj.trans inf_le_right) (hi.trans inf_le_right)
  apply regular_tensorTransition (fun N => regular_restrict ha (A.regular i j N)) _ M
  apply regular_endomorphismTransition (fun v => regular_restrict he (E.regular i j v))
  intro w
  have hc := regular_restrict hei (E.regular j i w)
  convert hc using 1
  funext p
  exact transition_inverse E i j p (hi p.2).2 (hj p.2).2 w

private def algTransport {L M N P : Type} [Semiring L] [Semiring M] [Semiring N] [Semiring P]
    [Algebra ℂ L] [Algebra ℂ M] [Algebra ℂ N] [Algebra ℂ P]
    (a : L ≃ₐ[ℂ] M) (b : N ≃ₐ[ℂ] P) : (M ≃ₐ[ℂ] N) ≃ (L ≃ₐ[ℂ] P) where
  toFun t := a.trans (t.trans b)
  invFun t := a.symm.trans (t.trans b.symm)
  left_inv t := by
    apply AlgEquiv.ext
    intro v
    simp
  right_inv t := by
    apply AlgEquiv.ext
    intro v
    simp

private theorem smooth_stable_iso (A B : AzumayaData X (d := d) True)
    (E F : VectorData X (d := d) True) (f : StableIso False A E B F) :
    Nonempty (StableIso True A E B F) := by
  classical
  let U := stablePatch A E B F
  have memU (x : X) : x ∈ U x := ⟨⟨A.mem_patch x, E.mem_patch x⟩, B.mem_patch x, F.mem_patch x⟩
  let L (i : X) := ProductMatrix (A.sizeIndex i) (E.sizeIndex i)
  let R (i : X) := ProductMatrix (B.sizeIndex i) (F.sizeIndex i)
  let T (i : X) := L i ≃ₐ[ℂ] R i
  let chart (i : X) (p : U i) : T p ≃ T i :=
    algTransport (stableTransition A E i p p p.2.1 (memU p).1)
      (stableTransition B F p i p (memU p).2 p.2.2)
  let pre (i j : X) (p : (U i ⊓ U j : Opens X)) :=
    stableTransition A E j i p p.2.2.1 p.2.1.1
  let post (i j : X) (p : (U i ⊓ U j : Opens X)) :=
    stableTransition B F i j p p.2.1.2 p.2.2.2
  let lin (i : X) (t : T i) : L i →ₗ[ℂ] R i := t.toLinearMap
  have inj (i : X) : Function.Injective (fun a => realCLM (lin i a)) := by
    intro a b h
    exact AlgEquiv.ext fun v => DFunLike.congr_fun h v
  have hc (i j : X) (p : (U i ⊓ U j : Opens X)) (a : T p) (v : L j) :
      post i j p (lin i (chart i ⟨p, p.2.1⟩ a) (pre i j p v)) =
        lin j (chart j ⟨p, p.2.2⟩ a) v := by
    have h₁ := stableTransition_cocycle A E j i p p p.2.2.1 p.2.1.1 (memU p).1
    have h₂ := stableTransition_cocycle B F p i j p (memU p).2 p.2.1.2 p.2.2.2
    change (stableTransition B F i j p p.2.1.2 p.2.2.2)
      (stableTransition B F p i p (memU p).2 p.2.1.2
        (a (stableTransition A E i p p p.2.1.1 (memU p).1 (pre i j p v)))) = _
    change _ = stableTransition B F p j p (memU p).2 p.2.2.2
      (a (stableTransition A E j p p p.2.2.1 (memU p).1 v))
    rw [show stableTransition A E i p p p.2.1.1 (memU p).1 (pre i j p v) =
      stableTransition A E j p p p.2.2.1 (memU p).1 v from DFunLike.congr_fun h₁ v]
    exact DFunLike.congr_fun h₂ _
  have hp (i j : X) (v : L j) : Regular (d := d) (True ∧ True) _
      (fun p => pre i j p v) := by
    have h := regular_stableTransition_on A E j i
      (U := U i ⊓ U j) (fun _ h => h.2.1) (fun _ h => h.1.1) v
    exact ⟨h.1, fun _ => h.2 trivial⟩
  have hq (i j : X) (v : R i) : Regular (d := d) (True ∧ True) _
      (fun p => post i j p v) := by
    have h := regular_stableTransition_on B F i j
      (U := U i ⊓ U j) (fun _ h => h.1.2) (fun _ h => h.2.2) v
    exact ⟨h.1, fun _ => h.2 trivial⟩
  let S := linearSectionAtlas (d := d) (Y := T) U (fun _ => True) T chart lin inj
    (fun i j p => (pre i j p).toLinearMap) (fun i j p => (post i j p).toLinearMap)
    hp hq hc (fun i _ a => clm_algebra_retraction (0, 0) a)
  let f₀ (x : X) := f.map x ⟨x, memU x⟩
  have hval (i : X) (p : U i) : chart i p (f₀ p) = f.map i p := by
    apply AlgEquiv.ext
    intro v
    have h := f.compatible p i p (memU p) p.2 (stableTransition A E i p p p.2.1 (memU p).1 v)
    rw [show stableTransition A E p i p (memU p).1 p.2.1
      (stableTransition A E i p p p.2.1 (memU p).1 v) = v from
        (DFunLike.congr_fun (stableTransition_cocycle A E i p i p p.2.1 (memU p).1 p.2.1) v).trans
          (stableTransition_self A E i p p.2.1 v)] at h
    exact h.symm
  have hf₀ (x : X) : S.ContinuousAt f₀ x := by
    intro i hi
    apply (S.continuous_value_iff i f₀ ⟨x, hi⟩).mp
    have h : S.value i f₀ = fun p => realCLM (f.map i p).toLinearMap := by
      funext p
      change realCLM (chart i p (f₀ p)).toLinearMap = _
      rw [hval]
    rw [h]
    exact (regular_clm_of_eval (f.regular i)).1.continuousAt
  obtain ⟨g, hg, hgs⟩ := S.smooth f₀ hf₀ (fun x => ⟨x, trivial, memU x⟩)
  refine ⟨⟨fun i p => chart i p (g p), ?_, ?_⟩⟩
  · intro i v
    have h := S.regular_on g i (U i) le_rfl (s := True) hg (fun _ => trivial) (fun _ x _ => hgs x)
    exact regular_clm_apply h (regular_const v)
  · intro i j x hi hj v
    have h := hc i j ⟨x, hi, hj⟩ (g x) (stableTransition A E i j x hi.1 hj.1 v)
    have hv : pre i j ⟨x, hi, hj⟩ (stableTransition A E i j x hi.1 hj.1 v) = v :=
      (DFunLike.congr_fun (stableTransition_cocycle A E i j i x hi.1 hj.1 hi.1) v).trans
        (stableTransition_self A E i x hi.1 v)
    rw [hv] at h
    exact h.symm

end SmoothStable
section SmoothGaugeConstruction

open Function Filter
open scoped Topology

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Model d) X]
variable {Fiber : ℕ → Type} [∀ n, NormedAddCommGroup (Fiber n)] [∀ n, NormedSpace ℝ (Fiber n)]
variable [∀ n, NormedSpace ℂ (Fiber n)] [∀ n, IsScalarTower ℝ ℂ (Fiber n)]
variable [∀ n, FiniteDimensional ℝ (Fiber n)]
variable {Iso : ℕ → ℕ → Type} [∀ m n, EquivLike (Iso m n) (Fiber m) (Fiber n)]

private structure GaugeOps (Fiber : ℕ → Type) [∀ n, NormedAddCommGroup (Fiber n)]
    [∀ n, NormedSpace ℝ (Fiber n)] [∀ n, NormedSpace ℂ (Fiber n)]
    [∀ n, IsScalarTower ℝ ℂ (Fiber n)] [∀ n, FiniteDimensional ℝ (Fiber n)]
    (Iso : ℕ → ℕ → Type) [∀ m n, EquivLike (Iso m n) (Fiber m) (Fiber n)] where
  lin : ∀ {i j}, Iso i j → Fiber i →ₗ[ℂ] Fiber j
  lin_apply : ∀ {i j} (e : Iso i j) v, lin e v = e v
  one : ∀ i, Iso i i
  one_apply : ∀ i v, one i v = v
  inv : ∀ {i j}, Iso i j → Iso j i
  inv_apply : ∀ {i j} (e : Iso i j) v, inv e v = EquivLike.inv e v
  comp : ∀ {i j k}, Iso i j → Iso j k → Iso i k
  comp_apply : ∀ {i j k} (e : Iso i j) (f : Iso j k) v, comp e f v = f (e v)
  retract : ∀ {i j} (a : Iso i j),
    let P := Set.range (fun b : Iso i j => realCLM (lin b))
    ∃ D : Set (Fiber i →L[ℝ] Fiber j), IsOpen D ∧ realCLM (lin a) ∈ D ∧
      ∃ r : (Fiber i →L[ℝ] Fiber j) → (Fiber i →L[ℝ] Fiber j),
        ContDiffOn ℝ ∞ r D ∧ MapsTo r D P ∧ EqOn r id (D ∩ P)

variable (O : GaugeOps Fiber Iso)

private theorem GaugeOps.inv_cancel {i j : ℕ} (a : Iso i j) (v : Fiber i) :
    O.inv a (a v) = v := by rw [O.inv_apply, EquivLike.inv_apply_apply]

private theorem GaugeOps.cancel_inv {i j : ℕ} (a : Iso i j) (v : Fiber j) :
    a (O.inv a v) = v := by rw [O.inv_apply, EquivLike.apply_inv_apply]

private theorem GaugeOps.inv_inv {i j : ℕ} (a : Iso i j) : O.inv (O.inv a) = a := by
  apply DFunLike.ext
  intro v
  apply EquivLike.injective (O.inv a)
  rw [O.cancel_inv, O.inv_cancel]

private def GaugeOps.preEquiv {i j k : ℕ} (a : Iso i j) : Iso j k ≃ Iso i k where
  toFun b := O.comp a b
  invFun b := O.comp (O.inv a) b
  left_inv b := by
    apply DFunLike.ext
    intro v
    simp only [O.comp_apply, O.cancel_inv]
  right_inv b := by
    apply DFunLike.ext
    intro v
    simp only [O.comp_apply, O.inv_cancel]

private theorem GaugeOps.regular_comp {i j k : ℕ} {s : Prop} {U : Opens X}
    {e : U → Iso i j} {f : U → Iso j k}
    (he : ∀ v, Regular (d := d) s U (fun p => e p v))
    (hf : ∀ v, Regular (d := d) s U (fun p => f p v)) (v : Fiber i) :
    Regular (d := d) s U (fun p => O.comp (e p) (f p) v) := by
  have h := regular_linear_apply (f := fun p => O.lin (f p))
    (fun w => by simpa only [O.lin_apply] using hf w) (he v)
  simpa only [O.comp_apply, O.lin_apply] using h

private theorem GaugeOps.regular_inv {i j : ℕ} {s : Prop} {U : Opens X}
    {e : U → Iso i j} (he : ∀ v, Regular (d := d) s U (fun p => e p v)) (v : Fiber j) :
    Regular (d := d) s U (fun p => O.inv (e p) v) := by
  let f (p : U) : Fiber i ≃ₗ[ℂ] Fiber j := LinearEquiv.ofBijective (O.lin (e p))
    (by simpa only [show (⇑(O.lin (e p))) = ⇑(e p) from funext (O.lin_apply (e p))]
      using EquivLike.bijective (e p))
  have hf (w : Fiber i) : Regular (d := d) s U (fun p => f p w) := by
    change Regular (d := d) s U (fun p => O.lin (e p) w)
    simpa only [O.lin_apply] using he w
  have hinv (p : U) : (f p).symm v = O.inv (e p) v := by
    apply (f p).injective
    rw [LinearEquiv.apply_symm_apply]
    change v = O.lin (e p) (O.inv (e p) v)
    rw [O.lin_apply, O.cancel_inv]
  simpa only [hinv] using regular_linear_inverse hf v

variable (A : LocalCocycle (d := d) (X := X) False Fiber Iso)
variable {U : Opens X} {i j : X}

private def gaugedMap
    (u : U ≤ A.patch i) (v : U ≤ A.patch j)
    (g : A.patch i → Iso (A.sizeIndex i) (A.sizeIndex i))
    (h : A.patch j → Iso (A.sizeIndex j) (A.sizeIndex j)) (p : U) :
    Iso (A.sizeIndex i) (A.sizeIndex j) :=
  O.comp (g ⟨p, u p.2⟩) (O.comp (A.transition i j ⟨p, u p.2, v p.2⟩) (O.inv (h ⟨p, v p.2⟩)))

private theorem gaugedMap_symm
    (u : U ≤ A.patch i) (v : U ≤ A.patch j)
    (g : A.patch i → Iso (A.sizeIndex i) (A.sizeIndex i))
    (h : A.patch j → Iso (A.sizeIndex j) (A.sizeIndex j)) (p : U) :
    O.inv (gaugedMap O A u v g h p) = gaugedMap O A v u h g p := by
  apply DFunLike.ext
  intro w
  apply EquivLike.injective (gaugedMap O A u v g h p)
  rw [O.cancel_inv]
  simp only [gaugedMap, O.comp_apply, O.cancel_inv, O.inv_cancel]
  rw [A.cocycle j i j p (v p.2) (u p.2) (v p.2), cocycle_transition_self, O.inv_cancel]

private theorem gaugedMap_self
    (u : U ≤ A.patch i) (g : A.patch i → Iso (A.sizeIndex i) (A.sizeIndex i)) (p : U)
    (v : Fiber (A.sizeIndex i)) : gaugedMap O A u u g g p v = v := by
  simp only [gaugedMap, O.comp_apply, cocycle_transition_self, O.inv_cancel]

variable (c : ℕ → X) (K : ℕ → Set X)

private def GaugeAt (n : ℕ) :=
  A.patch (c n) → Iso (A.sizeIndex (c n)) (A.sizeIndex (c n))

private def GaugeOverlap (i j : ℕ) (g : GaugeAt A c i) (h : GaugeAt A c j) : Prop :=
  ∃ (W : Opens X) (u : W ≤ A.patch (c i)) (v : W ≤ A.patch (c j)), K i ∩ K j ⊆ W ∧
    ∀ z, Regular (d := d) True W (fun p => gaugedMap O A u v g h p z)

private theorem GaugeOverlap.symm {i j : ℕ} {g : GaugeAt A c i} {h : GaugeAt A c j}
    (H : GaugeOverlap O A c K i j g h) : GaugeOverlap O A c K j i h g := by
  obtain ⟨W, u, v, hW, hreg⟩ := H
  refine ⟨W, v, u, fun _ hz => hW ⟨hz.2, hz.1⟩, ?_⟩
  intro z
  have he (p : W) : O.inv (gaugedMap O A u v g h p) z = gaugedMap O A v u h g p z :=
    DFunLike.congr_fun (gaugedMap_symm O A u v g h p) z
  simpa only [he] using O.regular_inv (e := fun p => gaugedMap O A u v g h p) hreg z

private def GaugePrefix (n : ℕ) (g : ∀ i : Fin n, GaugeAt A c i.val) : Prop :=
  (∀ i v, Regular (d := d) False (A.patch (c i.val)) (fun p => g i p v)) ∧
    ∀ i j : Fin n, GaugeOverlap O A c K i.val j.val (g i) (g j)

private theorem gauge_prefix_extend [T2Space X] [SecondCountableTopology X]
    [IsManifold (𝓘(ℝ, Model d)) ∞ X] (hK : ∀ i, IsCompact (K i))
    (hKP : ∀ i, K i ⊆ A.patch (c i)) (n : ℕ)
    (g : ∀ i : Fin n, GaugeAt A c i.val) (hg : GaugePrefix O A c K n g) :
    ∃ u : GaugeAt A c n, GaugePrefix O A c K (n + 1)
      (Fin.snoc (α := fun i => GaugeAt A c i) g u) := by
  classical
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Model d) X
  choose W hWl hWr hKW hreg using hg.2
  obtain ⟨V, hV, hVV⟩ := finite_overlap_shrinking
    (fun i : Fin n => K i.val) (fun i => A.patch (c i.val)) (fun i j => W i j)
    (fun i => (hK i.val).isClosed) (fun i => (A.patch (c i.val)).isOpen)
    (fun i => hKP i.val) (fun i j => (W i j).isOpen) hKW
  let N := A.sizeIndex (c n)
  let iRank : Option (Fin n) → ℕ := fun i => i.elim N (fun i => A.sizeIndex (c i.val))
  let U : Option (Fin n) → Opens X := fun i =>
    i.elim (A.patch (c n)) (fun i => (⟨V i, (hV i).1⟩ : Opens X) ⊓ A.patch (c n))
  let q : ∀ i, U i → Iso (iRank i) N :=
    fun i => Option.rec (motive := fun i => U i → Iso (iRank i) N) (fun _ => O.one N)
      (fun i p => O.comp (g i ⟨p, (hV i).2.2 p.2.1⟩)
        (A.transition (c i.val) (c n) ⟨p, (hV i).2.2 p.2.1, p.2.2⟩)) i
  have hq (i : Option (Fin n)) (v : Fiber (iRank i)) :
      Regular (d := d) False (U i) (fun p => q i p v) := by
    cases i with
    | none => exact regular_const (O.one N v)
    | some i =>
      let hi : U (some i) ≤ A.patch (c i.val) := fun _ h => (hV i).2.2 h.1
      let hij : U (some i) ≤ A.patch (c i.val) ⊓ A.patch (c n) :=
        fun _ h => ⟨(hV i).2.2 h.1, h.2⟩
      exact O.regular_comp (fun v => regular_restrict hi (hg.1 i v))
        (fun v => regular_restrict hij (A.regular (c i.val) (c n) v)) v
  let active (i : Option (Fin n)) := i.isSome = true
  let pre (i j : Option (Fin n)) (p : (U i ⊓ U j : Opens X)) :=
    O.comp (q j ⟨p, p.2.2⟩) (O.inv (q i ⟨p, p.2.1⟩))
  have preRegular (i j : Option (Fin n)) (v : Fiber (iRank j)) :
      Regular (d := d) (active i ∧ active j) _ (fun p => O.lin (pre i j p) v) := by
    simp only [O.lin_apply]
    have hcont := O.regular_comp
      (fun v => regular_restrict (U := U i ⊓ U j) inf_le_right (hq j v))
      (fun v => regular_restrict (U := U i ⊓ U j) inf_le_left (O.regular_inv (hq i) v)) v
    refine ⟨hcont.1, ?_⟩
    rintro ⟨ai, aj⟩
    cases i with
    | none => cases ai
    | some i =>
      cases j with
      | none => cases aj
      | some j =>
        have hsub : (U (some i) ⊓ U (some j) : Opens X) ≤ W j i := by
          intro p hp
          exact hVV j i ⟨hp.2.1, hp.1.1⟩
        have he (p : (U (some i) ⊓ U (some j) : Opens X)) :
            pre (some i) (some j) p v =
              gaugedMap O A (hWl j i) (hWr j i) (g j) (g i) (Opens.inclusion hsub p) v := by
          apply EquivLike.injective (q (some i) ⟨p, p.2.1⟩)
          change q (some i) ⟨p, p.2.1⟩
            (O.comp (q (some j) ⟨p, p.2.2⟩) (O.inv (q (some i) ⟨p, p.2.1⟩)) v) = _
          rw [O.comp_apply, O.cancel_inv]
          let x : X := p.val
          let hj : x ∈ A.patch (c j.val) := (hV j).2.2 p.2.2.1
          let hi : x ∈ A.patch (c i.val) := (hV i).2.2 p.2.1.1
          let hn : x ∈ A.patch (c n) := p.2.1.2
          let gi := g i ⟨x, hi⟩
          let gj := g j ⟨x, hj⟩
          let tjn := A.transition (c j.val) (c n) ⟨x, hj, hn⟩
          let tin := A.transition (c i.val) (c n) ⟨x, hi, hn⟩
          let tji := A.transition (c j.val) (c i.val) ⟨x, hj, hi⟩
          change O.comp gj tjn v = O.comp gi tin (O.comp gj (O.comp tji (O.inv gi)) v)
          calc
            O.comp gj tjn v = tjn (gj v) := O.comp_apply gj tjn v
            _ = tin (tji (gj v)) := (A.cocycle (c j.val) (c i.val) (c n) x hj hi hn _).symm
            _ = tin (gi (O.inv gi (tji (gj v)))) :=
              congrArg (fun w => tin w) (O.cancel_inv gi _).symm
            _ = O.comp gi tin (O.comp gj (O.comp tji (O.inv gi)) v) := by
              rw [O.comp_apply gi tin]
              exact (congrArg (fun w : Fiber (A.sizeIndex (c i.val)) => tin (gi w))
                ((O.comp_apply gj (O.comp tji (O.inv gi)) v).trans
                  (O.comp_apply tji (O.inv gi) (gj v)))).symm
        let k : (U (some i) ⊓ U (some j) : Opens X) → Fiber (iRank (some i)) :=
          fun p => gaugedMap O A (hWl j i) (hWr j i) (g j) (g i) (Opens.inclusion hsub p) v
        have hk : Regular (d := d) True (U (some i) ⊓ U (some j)) k :=
          regular_restrict hsub (hreg j i v)
        exact (funext he).symm ▸ hk.2 trivial
  let S := linearSectionAtlas (d := d) (Y := fun _ : X => Iso N N)
    (E := fun i => Fiber (iRank i)) (F := fun _ => Fiber N) U active
    (fun i => Iso (iRank i) N) (fun i p => O.preEquiv (q i p)) (fun _ e => O.lin e)
    (fun i a b h => DFunLike.ext a b fun v => by
      have h' : O.lin a v = O.lin b v := DFunLike.congr_fun h v
      simpa only [O.lin_apply] using h')
    (fun i j p => O.lin (pre i j p)) (fun _ _ _ => LinearMap.id)
    preRegular (fun _ _ v => regular_const v)
    (fun i j p a v => by
      change O.lin (O.comp (q i ⟨p, p.2.1⟩) a) (O.lin (pre i j p) v) =
        O.lin (O.comp (q j ⟨p, p.2.2⟩) a) v
      simp only [O.lin_apply, pre, O.comp_apply, O.cancel_inv])
    (fun _ _ a => O.retract a)
  let f₀ (_ : X) := O.one N
  have h₀ (x : X) : S.ContinuousAt f₀ x := by
    intro i hi
    apply (S.continuous_value_iff i f₀ ⟨x, hi⟩).mp
    have he : S.value i f₀ = fun p => realCLM (O.lin (q i p)) := by
      funext p
      apply ContinuousLinearMap.ext
      intro v
      change O.lin (O.comp (q i p) (O.one N)) v = O.lin (q i p) v
      simp only [O.lin_apply, O.comp_apply, O.one_apply]
    rw [he]
    have hreg : Regular (d := d) False (U i) (fun p => realCLM (O.lin (q i p))) :=
      regular_clm_of_eval fun v => by simpa only [realCLM_apply, O.lin_apply] using hq i v
    exact hreg.1.continuousAt
  let L := (⋃ i : Fin n, K i.val) ∩ K n
  have hL : IsCompact L := (isCompact_iUnion (fun i : Fin n => hK i.val)).inter_right (hK n).isClosed
  have hcover (x : X) (hx : x ∈ L) : ∃ i, S.active i ∧ x ∈ S.patch i := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx.1
    exact ⟨some i, rfl, (hV i).2.1 hi, hKP n hx.2⟩
  obtain ⟨f, hf, _, hsm, _⟩ := S.compact_improvement f₀ h₀ isClosed_empty hL
    (fun _ h => False.elim h) hcover
  let u : GaugeAt A c n := fun p => O.inv (f p)
  have hxf (v : Fiber N) : Regular (d := d) False (A.patch (c n)) (fun p => f p v) := by
    have h := S.regular_on f none (A.patch (c n)) le_rfl (s := False) hf False.elim False.elim
    have hv := regular_clm_apply h (regular_const v)
    have he (p : A.patch (c n)) : S.value none f (Opens.inclusion le_rfl p) v = f p v := by
      change O.lin (O.comp (O.one N) (f p)) v = _
      rw [O.lin_apply, O.comp_apply, O.one_apply]
    simpa only [he] using hv
  have hu (v : Fiber N) : Regular (d := d) False (A.patch (c n)) (fun p => u p v) :=
    O.regular_inv hxf v
  have newOverlap (i : Fin n) : GaugeOverlap O A c K i.val n (g i) u := by
    let G : Opens X := ⟨interior {x | S.SmoothAt f x}, isOpen_interior⟩
    let B : Opens X := U (some i) ⊓ G
    let hi : B ≤ A.patch (c i.val) := fun _ hp => (hV i).2.2 hp.1.1
    let hn : B ≤ A.patch (c n) := fun _ hp => hp.1.2
    refine ⟨B, hi, hn, ?_, ?_⟩
    · intro x hx
      exact ⟨⟨(hV i).2.1 hx.1, hKP n hx.2⟩,
        mem_interior_iff_mem_nhds.mpr (hsm x ⟨mem_iUnion.mpr ⟨i, hx.1⟩, hx.2⟩)⟩
    · intro v
      have h := S.regular_on f (some i) B inf_le_left (s := True) hf (fun _ => rfl)
        (fun _ x hx => by
          have hg : x ∈ interior {y : X | S.SmoothAt f y} := hx.2
          exact interior_subset (s := {y : X | S.SmoothAt f y}) hg)
      have hv := regular_clm_apply h (regular_const v)
      have he (p : B) : S.value (some i) f (Opens.inclusion inf_le_left p) v =
          gaugedMap O A hi hn (g i) u p v := by
        let a := g i ⟨p, hi p.2⟩
        let b := A.transition (c i.val) (c n) ⟨p, hi p.2, hn p.2⟩
        change O.lin (O.comp (O.comp a b) (f p)) v =
          O.comp a (O.comp b (O.inv (O.inv (f p)))) v
        calc
          _ = O.comp (O.comp a b) (f p) v := O.lin_apply _ _
          _ = f p (O.comp a b v) := O.comp_apply _ _ _
          _ = f p (b (a v)) := congrArg (fun z => f p z) (O.comp_apply a b v)
          _ = _ := ((O.comp_apply a _ v).trans
            ((O.comp_apply b _ (a v)).trans
              (DFunLike.congr_fun (O.inv_inv (f p)) (b (a v))))).symm
      simpa only [he] using hv
  refine ⟨u, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [Fin.val_last, Fin.snoc_last] using hu
    · simpa only [Fin.val_castSucc, Fin.snoc_castSucc] using hg.1 i
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Fin.val_last, Fin.snoc_last]
        refine ⟨A.patch (c n), le_rfl, le_rfl, fun _ h => hKP n h.1, ?_⟩
        intro v
        have h (p : A.patch (c n)) : gaugedMap O A le_rfl le_rfl u u p v = v :=
          gaugedMap_self O A le_rfl u p v
        simpa only [h] using (regular_const (d := d) (s := True) (U := A.patch (c n)) v)
      · simpa only [Fin.val_last, Fin.val_castSucc, Fin.snoc_last, Fin.snoc_castSucc] using (newOverlap j).symm O A c K
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa only [Fin.val_last, Fin.val_castSucc, Fin.snoc_last, Fin.snoc_castSucc] using newOverlap i
      · simpa only [Fin.val_castSucc, Fin.snoc_castSucc] using hg.2 i j

include O in
private theorem exists_compactGauges [Nonempty X] [T2Space X] [SecondCountableTopology X]
    [IsManifold (𝓘(ℝ, Model d)) ∞ X] :
    Nonempty (CompactGauges A) := by
  classical
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Model d) X
  obtain ⟨c, K, hK, hKP, hcover⟩ := exists_compact_chart_cover A.patch A.mem_patch
  obtain ⟨g, hg⟩ := exists_sequence_of_prefix_extension (GaugePrefix O A c K)
    ⟨fun i => i.elim0, fun i => i.elim0⟩ (gauge_prefix_extend O A c K hK hKP)
  have hg₁ (i : ℕ) (v : Fiber (A.sizeIndex (c i))) :
      Regular (d := d) False (A.patch (c i)) (fun p => g i p v) :=
    (hg (i + 1)).1 (Fin.last i) v
  have hg₂ (i j : ℕ) : GaugeOverlap O A c K i j (g i) (g j) :=
    (hg (max i j + 1)).2 ⟨i, Nat.lt_succ_of_le (le_max_left _ _)⟩
      ⟨j, Nat.lt_succ_of_le (le_max_right _ _)⟩
  refine ⟨⟨c, K, hK, hKP, hcover, g, hg₁, ?_, ?_, ?_, ?_⟩⟩
  · intro i v
    simpa only [O.inv_apply] using O.regular_inv (hg₁ i) v
  · intro i j
    exact gaugedMap O A (fun _ h => hKP i (interior_subset h.1))
      (fun _ h => hKP j (interior_subset h.2)) (g i) (g j)
  · intro i j v
    obtain ⟨W, u, w, hW, hr⟩ := hg₂ i j
    let hw : (inside (K i) ⊓ inside (K j) : Opens X) ≤ W :=
      fun _ h => hW ⟨interior_subset h.1, interior_subset h.2⟩
    exact regular_restrict hw (hr v)
  · intro i j x hi hj v
    simp only [gaugedMap, O.comp_apply, O.cancel_inv]

end SmoothGaugeConstruction
private def algebraGaugeOps :
    GaugeOps FiberMatrix (fun m n => FiberMatrix m ≃ₐ[ℂ] FiberMatrix n) where
  lin e := e.toLinearMap
  lin_apply _ _ := rfl
  one _ := AlgEquiv.refl
  one_apply _ _ := rfl
  inv e := e.symm
  inv_apply _ _ := rfl
  comp e f := e.trans f
  comp_apply _ _ _ := rfl
  retract a := clm_algebra_retraction 0 a

private def vectorGaugeOps :
    GaugeOps FiberVector (fun m n => FiberVector m ≃ₗ[ℂ] FiberVector n) where
  lin e := e.toLinearMap
  lin_apply _ _ := rfl
  one _ := LinearEquiv.refl ℂ _
  one_apply _ _ := rfl
  inv e := e.symm
  inv_apply _ _ := rfl
  comp e f := e.trans f
  comp_apply _ _ _ := rfl
  retract a := clm_vector_retraction a

section SmoothComparison

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Model d) X]

private structure SmoothComparison (d : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (Model d) X] where
  algebra : ∀ A : AzumayaData X (d := d) False,
    ∃ B : AzumayaData X (d := d) True, Nonempty (CocycleIso B A False)
  vector : ∀ A : VectorData X (d := d) False,
    ∃ B : VectorData X (d := d) True, Nonempty (CocycleIso B A False)
  full : ∀ (A B : AzumayaData X (d := d) True) (E F : VectorData X (d := d) True),
    Nonempty (StableIso False A E B F) → Nonempty (StableIso True A E B F)


private theorem smoothCocycle_of_discrete [DiscreteTopology X]
    {Fiber : ℕ → Type} [∀ n, NormedAddCommGroup (Fiber n)] [∀ n, NormedSpace ℝ (Fiber n)]
    {Iso : ℕ → ℕ → Type} [∀ m n, EquivLike (Iso m n) (Fiber m) (Fiber n)]
    (A : LocalCocycle (d := d) (X := X) False Fiber Iso) :
    ∃ B : LocalCocycle (d := d) (X := X) True Fiber Iso, Nonempty (CocycleIso B A False) := by
  let B : LocalCocycle (d := d) (X := X) True Fiber Iso :=
    { A with regular := fun i j v => ⟨(A.regular i j v).1, fun _ => contMDiff_of_discreteTopology⟩ }
  refine ⟨B, ⟨⟨fun i p => A.transition i i ⟨p, p.2.2, p.2.2⟩, ?_, ?_, ?_⟩⟩⟩
  · intro i v
    exact ⟨continuous_of_discreteTopology, False.elim⟩
  · intro i v
    exact ⟨continuous_of_discreteTopology, False.elim⟩
  · intro i j x hi hj v
    rw [cocycle_transition_self]
    change A.transition i j ⟨x, hi.2, hj.2⟩ v =
      A.transition i j ⟨x, hi.2, hj.2⟩ (A.transition i i ⟨x, hi.2, hi.2⟩ v)
    rw [cocycle_transition_self]

private theorem smoothComparison_of_discrete [DiscreteTopology X] : SmoothComparison d X where
  algebra := smoothCocycle_of_discrete
  vector := smoothCocycle_of_discrete
  full A B E F h := by
    obtain ⟨g⟩ := h
    exact ⟨⟨g.map, fun i v => ⟨(g.regular i v).1, fun _ => contMDiff_of_discreteTopology⟩,
      g.compatible⟩⟩

private structure SmoothSectionComparison (d : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (Model d) X] where
  algebra : ∀ A : AzumayaData X (d := d) False, Nonempty (CompactGauges A)
  vector : ∀ A : VectorData X (d := d) False, Nonempty (CompactGauges A)
  full : ∀ (A B : AzumayaData X (d := d) True) (E F : VectorData X (d := d) True),
    Nonempty (StableIso False A E B F) → Nonempty (StableIso True A E B F)

private theorem smoothSectionComparison
    [T2Space X] [SecondCountableTopology X] [IsManifold (𝓘(ℝ, Model d)) ∞ X]
    (h : ¬ DiscreteTopology X) : Nonempty (SmoothSectionComparison d X) := by
  classical
  haveI : Nonempty X := by
    by_contra! h₀
    letI : IsEmpty X := h₀
    exact h inferInstance
  exact ⟨⟨fun A => exists_compactGauges algebraGaugeOps A,
    fun A => exists_compactGauges vectorGaugeOps A,
    fun A B E F ⟨f⟩ => smooth_stable_iso A B E F f⟩⟩

private theorem smoothComparison
    [T2Space X] [SecondCountableTopology X] [IsManifold (𝓘(ℝ, Model d)) ∞ X] :
    Nonempty (SmoothComparison d X) := by
  classical
  by_cases hd : DiscreteTopology X
  · letI := hd
    exact ⟨smoothComparison_of_discrete⟩
  · obtain ⟨cmp⟩ := smoothSectionComparison (d := d) (X := X) hd
    refine ⟨⟨?_, ?_, cmp.full⟩⟩
    · intro A
      obtain ⟨G⟩ := cmp.algebra A
      exact G.assemble (fun e f => e.trans f) (fun _ _ _ => rfl)
        (fun e => e.toLinearMap) (fun _ _ => rfl) (fun e => e.symm.toLinearMap) (fun _ _ => rfl)
    · intro A
      obtain ⟨G⟩ := cmp.vector A
      exact G.assemble (fun e f => e.trans f) (fun _ _ _ => rfl)
        (fun e => e.toLinearMap) (fun _ _ => rfl) (fun e => e.symm.toLinearMap) (fun _ _ => rfl)

private theorem liftBrauer
    (cmp : SmoothComparison d X)
    {A B : AzumayaData X (d := d) True} {A₀ B₀ : AzumayaData X (d := d) False}
    (u : CocycleIso A A₀ False) (v : CocycleIso B B₀ False)
    (h : BrauerEquivalent A₀ B₀) : BrauerEquivalent A B := by
  obtain ⟨E, F, ⟨e⟩⟩ := (brauerEquivalent_iff_stableIso A₀ B₀).mp h
  obtain ⟨E', ⟨g⟩⟩ := cmp.vector E
  obtain ⟨F', ⟨k⟩⟩ := cmp.vector F
  have v' : CocycleIso B₀ B False :=
    CocycleIso.reverse (Fiber := FiberMatrix)
      (Iso := fun m n => FiberMatrix m ≃ₐ[ℂ] FiberMatrix n)
      (fun {m n} e => e.symm) (fun _ _ => rfl) v
  have k' : CocycleIso F F' False :=
    CocycleIso.reverse (Fiber := FiberVector)
      (Iso := fun m n => FiberVector m ≃ₗ[ℂ] FiberVector n)
      (fun {m n} e => e.symm) (fun _ _ => rfl) k
  obtain ⟨E'', F'', hEF⟩ := transportStable u v' g k' e
  exact (brauerEquivalent_iff_stableIso A B).mpr ⟨E'', F'', cmp.full A B E'' F'' hEF⟩

private theorem bijective_of_smoothComparison (cmp : SmoothComparison d X) :
    Function.Bijective (extendScalars (d := d) (X := X)) := by
  classical
  choose rep iso using cmp.algebra
  let lift (A : AzumayaData X (d := d) False) : BrauerGroup X (d := d) True := Quot.mk _ (rep A)
  have edge {A B : AzumayaData X (d := d) False} (h : BrauerEquivalent A B) :
      lift A = lift B := Quot.sound (liftBrauer cmp (Nonempty.some (iso A)) (Nonempty.some (iso B)) h)
  have lift_forget (A : AzumayaData X (d := d) True) : lift A.forget = Quot.mk _ A := by
    let raw := Nonempty.some (iso A.forget)
    let H : CocycleIso (rep A.forget) A False :=
      ⟨raw.map, raw.regular, raw.inverse_regular, raw.compatible⟩
    have h := cmp.full (rep A.forget) A (trivialLine True) (trivialLine True)
      ⟨stableIso_of_cocycleIso H⟩
    exact Quot.sound ((brauerEquivalent_iff_stableIso _ _).mpr ⟨_, _, h⟩)
  constructor
  · intro x y
    refine Quot.inductionOn x ?_
    intro A
    refine Quot.inductionOn y ?_
    intro B h
    change Quot.mk (BrauerEquivalent (smooth := False)) A.forget =
      Quot.mk (BrauerEquivalent (smooth := False)) B.forget at h
    change Quot.mk (BrauerEquivalent (smooth := True)) A =
      Quot.mk (BrauerEquivalent (smooth := True)) B
    rw [← lift_forget A, ← lift_forget B]
    have aux {C D : AzumayaData X (d := d) False}
        (h : Relation.EqvGen BrauerEquivalent C D) : lift C = lift D := by
      induction h with
      | rel _ _ h => exact edge h
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact aux (Quot.eqvGen_exact h)
  · intro x
    refine Quot.inductionOn x ?_
    intro A
    let raw := Nonempty.some (iso A)
    let h : CocycleIso (rep A).forget A False :=
      ⟨raw.map, raw.regular, raw.inverse_regular, raw.compatible⟩
    refine ⟨Quot.mk _ (rep A), Quot.sound ?_⟩
    exact (brauerEquivalent_iff_stableIso _ _).mpr ⟨_, _, ⟨stableIso_of_cocycleIso h⟩⟩

end SmoothComparison

end OMA

open OMA.S_mo_343536
open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_343536.main := by
  intro d X _ _ _ _ _
  obtain ⟨cmp⟩ := OMA.smoothComparison (d := d) (X := X)
  exact OMA.bijective_of_smoothComparison cmp
