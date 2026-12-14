import OMAStatements.S_mo_440710

-- Crux: for every open set s in Eucl 3 containing zero, every map w : Eucl 3 → Eucl 4
-- smooth on s, and every positive real t, the following equations cannot all hold.
-- For every i, j, a, b : Fin 3, writing Gᵢⱼ(y) = ⟪Dw(y)eᵢ, Dw(y)eⱼ⟫, the equations
-- are Gᵢⱼ(0) = δᵢⱼ, DGᵢⱼ(0)(eₐ) = 0, and D²Gᵢⱼ(0)(eₐ,e_b) = 2t δᵢⱼ δₐ_b.
-- Here eᵢ is the ith Euclidean basis vector and δ is the Kronecker delta.

open Set
open scoped Manifold ContDiff RealInnerProductSpace
open OMA.S_mo_440710

private def kronecker (i j : Fin 3) : ℝ := if i = j then 1 else 0

private def plane : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]

private theorem plane_zero : plane 0 = (0, 1) := rfl
private theorem plane_one : plane 1 = (0, 2) := rfl
private theorem plane_two : plane 2 = (1, 2) := rfl

-- The normal space is one-dimensional. Its Gauss matrix is a scalar multiple
-- of the matrix of two-by-two minors of a single three-by-three matrix.
private theorem normalGaussImpossible (t : ℝ) (ht : 0 < t)
    (d : Fin 3 → Eucl 4) (hd : Orthonormal ℝ d)
    (b : Fin 3 → Fin 3 → Eucl 4)
    (hn : ∀ i j k, ⟪d k, b i j⟫ = 0)
    (hG : ∀ i j k l,
      ⟪b i k, b j l⟫ - ⟪b i l, b j k⟫ =
        -t * (kronecker i k * kronecker j l - kronecker i l * kronecker j k)) :
    False := by
  let T := Submodule.span ℝ (range d)
  have hT : Module.finrank ℝ T = 3 := by
    simpa [T] using finrank_span_eq_card hd.linearIndependent
  have hN := T.finrank_add_finrank_orthogonal
  have hE : Module.finrank ℝ (Eucl 4) = 4 := by simp
  have hN' : Module.finrank ℝ Tᗮ = 1 := by omega
  let L : ℝ ≃ₗ[ℝ] Tᗮ := LinearEquiv.ofFinrankEq _ _ (by simp [hN'])
  have hmem (i j : Fin 3) : b i j ∈ Tᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    change z ∈ Submodule.span ℝ (range d) at hz
    induction hz using Submodule.span_induction with
    | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hn i j k
    | zero => simp
    | add x y _ _ hx hy => simp [inner_add_left, hx, hy]
    | smul c x _ hx => simp [real_inner_smul_left, hx]
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j => L.symm ⟨b i j, hmem i j⟩
  let ν : Eucl 4 := L 1
  have hB (i j : Fin 3) : b i j = A i j • ν := by
    have h := L.apply_symm_apply (⟨b i j, hmem i j⟩ : Tᗮ)
    change L (A i j) = _ at h
    rw [← mul_one (A i j), ← smul_eq_mul, map_smul] at h
    exact (congrArg Subtype.val h).symm
  let C : Matrix (Fin 3) (Fin 3) ℝ := fun p q =>
    ⟪b (plane p).1 (plane q).1, b (plane p).2 (plane q).2⟫ -
      ⟪b (plane p).1 (plane q).2, b (plane p).2 (plane q).1⟫
  have hC (p q : Fin 3) : C p q = if p = q then -t else 0 := by
    dsimp only [C]
    rw [hG]
    fin_cases p <;> fin_cases q
    all_goals first
      | change -t * (1 * 1 - 0 * 0) = -t; ring
      | change -t * (1 * 0 - 0 * 0) = 0; ring
      | change -t * (0 * 1 - 0 * 0) = 0; ring
      | change -t * (0 * 0 - 0 * 0) = 0; ring
      | change -t * (0 * 0 - 0 * 1) = 0; ring
      | change -t * (0 * 0 - 1 * 0) = 0; ring
  have hdet : C.det = (-t) ^ 3 := by
    rw [Matrix.det_fin_three]
    simp [hC, pow_succ]
  have hdet' : C.det = ⟪ν, ν⟫ ^ 3 * A.det ^ 2 := by
    rw [Matrix.det_fin_three C, Matrix.det_fin_three A]
    simp only [C, plane_zero, plane_one, plane_two, hB, real_inner_smul_left,
      real_inner_smul_right]
    ring
  have hh : 0 ≤ C.det := hdet'.symm ▸
    mul_nonneg (pow_nonneg real_inner_self_nonneg _) (sq_nonneg _)
  rw [hdet] at hh
  nlinarith [mul_pos (mul_pos ht ht) ht]

private noncomputable def axis (i : Fin 3) : Eucl 3 := EuclideanSpace.single i 1

private noncomputable def dir {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 3) (f : Eucl 3 → F) (x : Eucl 3) : F :=
  fderiv ℝ f x (axis i)

private theorem dir_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Eucl 3 → F} {s : Set (Eucl 3)} (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s)
    (i : Fin 3) : ContDiffOn ℝ ∞ (dir i f) s :=
  (hf.fderiv_of_isOpen hs (by simp)).clm_apply contDiffOn_const

private theorem dir_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Eucl 3 → F} {x : Eucl 3} (hf : ContDiffAt ℝ ∞ f x)
    (i j : Fin 3) : dir i (dir j f) x = dir j (dir i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  unfold dir
  rw [fderiv_clm_apply hd (differentiableAt_const (axis j)),
    fderiv_clm_apply hd (differentiableAt_const (axis i))]
  simpa using hf.isSymmSndFDerivAt (by rw [minSmoothness]; split <;> first | decide | contradiction) (axis i) (axis j)

private theorem dir_inner {f g : Eucl 3 → Eucl 4} {x : Eucl 3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    dir i (fun y => ⟪f y, g y⟫) x =
      ⟪dir i f x, g x⟫ + ⟪f x, dir i g x⟫ := by
  rw [dir, fderiv_inner_apply ℝ hf hg, add_comm]
  rfl

private noncomputable def inducedCoeff (w : Eucl 3 → Eucl 4)
    (i j : Fin 3) (x : Eucl 3) : ℝ :=
  ⟪dir i w x, dir j w x⟫

private theorem chartObstruction {s : Set (Eucl 3)} (hs : IsOpen s) (h0 : 0 ∈ s)
    (w : Eucl 3 → Eucl 4) (hw : ContDiffOn ℝ ∞ w s)
    (t : ℝ) (ht : 0 < t)
    (hval : ∀ i j, inducedCoeff w i j 0 = kronecker i j)
    (hfirst : ∀ i j a, dir a (inducedCoeff w i j) 0 = 0)
    (hsecond : ∀ i j a b,
      dir a (dir b (inducedCoeff w i j)) 0 = 2 * t * kronecker i j * kronecker a b) :
    False := by
  let d (i : Fin 3) := dir i w 0
  let B (i j : Fin 3) := dir i (dir j w) 0
  let T (a b i : Fin 3) := dir a (dir b (dir i w)) 0
  have hd : Orthonormal ℝ d := orthonormal_iff_ite.mpr hval
  have hB (i j : Fin 3) : B i j = B j i := dir_comm (hw.contDiffAt (hs.mem_nhds h0)) i j
  have hT₁ (a b i : Fin 3) : T a b i = T b a i :=
    dir_comm ((dir_smooth hw hs i).contDiffAt (hs.mem_nhds h0)) a b
  have hT₂ (a b i : Fin 3) : T a b i = T a i b := by
    have heq : dir b (dir i w) =ᶠ[nhds 0] dir i (dir b w) :=
      Filter.eventually_of_mem (hs.mem_nhds h0)
        (fun y hy => dir_comm (hw.contDiffAt (hs.mem_nhds hy)) b i)
    exact congrArg (fun f : Eucl 3 →L[ℝ] Eucl 4 => f (axis a)) heq.fderiv_eq
  have hT₃ (a b i : Fin 3) : T a b i = T i b a := by
    rw [hT₁ a b i, hT₂ b a i, hT₁ b i a]
  have hdif (i : Fin 3) (y : Eucl 3) (hy : y ∈ s) :
      DifferentiableAt ℝ (dir i w) y :=
    ((dir_smooth hw hs i).contDiffAt (hs.mem_nhds hy)).differentiableAt (by simp)
  have hbdif (a i : Fin 3) :
      DifferentiableAt ℝ (dir a (dir i w)) 0 :=
    ((dir_smooth (dir_smooth hw hs i) hs a).contDiffAt (hs.mem_nhds h0)).differentiableAt
      (by simp)
  have hfirst' (i j a : Fin 3) (y : Eucl 3) (hy : y ∈ s) :
      dir a (inducedCoeff w i j) y =
        ⟪dir a (dir i w) y, dir j w y⟫ + ⟪dir i w y, dir a (dir j w) y⟫ :=
    dir_inner (hdif i y hy) (hdif j y hy) a
  have hn (i j k : Fin 3) : ⟪d k, B i j⟫ = 0 := by
    have hp (p q r : Fin 3) :
        ⟪B p q, d r⟫ + ⟪B p r, d q⟫ = 0 := by
      rw [real_inner_comm (d q) (B p r)]
      exact (hfirst' q r p 0 h0).symm.trans (hfirst q r p)
    have h₁ := hp i j k
    have h₂ := hp j i k
    have h₃ := hp k i j
    rw [hB j i] at h₂
    rw [hB k i, hB k j] at h₃
    rw [real_inner_comm (B i j) (d k)]
    linarith
  have hsecond' (i j a b : Fin 3) :
      dir a (dir b (inducedCoeff w i j)) 0 =
        ⟪T a b i, d j⟫ + ⟪B b i, B a j⟫ +
          (⟪B a i, B b j⟫ + ⟪d i, T a b j⟫) := by
    have heq : dir b (inducedCoeff w i j) =ᶠ[nhds 0] (fun y =>
        ⟪dir b (dir i w) y, dir j w y⟫ + ⟪dir i w y, dir b (dir j w) y⟫) :=
      Filter.eventually_of_mem (hs.mem_nhds h0) (fun y hy => hfirst' i j b y hy)
    have heq' := heq.fderiv_eq (𝕜 := ℝ)
    have h₁ := HasFDerivAt.inner ℝ (hbdif b i).hasFDerivAt (hdif j 0 h0).hasFDerivAt
    have h₂ := HasFDerivAt.inner ℝ (hdif i 0 h0).hasFDerivAt (hbdif b j).hasFDerivAt
    change (fderiv ℝ (dir b (inducedCoeff w i j)) 0) (axis a) = _
    rw [heq']
    have hadd := (h₁.add h₂).fderiv
    change fderiv ℝ (fun y => ⟪dir b (dir i w) y, dir j w y⟫ +
      ⟪dir i w y, dir b (dir j w) y⟫) 0 = _ at hadd
    rw [hadd]
    change (⟪B b i, B a j⟫ + ⟪T a b i, d j⟫) +
        (⟪d i, T a b j⟫ + ⟪B a i, B b j⟫) = _
    ring
  -- The alternating sum of the second derivatives cancels the third derivatives of w.
  refine normalGaussImpossible (2 * t) (by positivity) d hd B hn ?_
  intro i j k l
  have h₁ := (hsecond' j k i l).symm.trans (hsecond j k i l)
  have h₂ := (hsecond' i l j k).symm.trans (hsecond i l j k)
  have h₃ := (hsecond' j l i k).symm.trans (hsecond j l i k)
  have h₄ := (hsecond' i k j l).symm.trans (hsecond i k j l)
  rw [hT₃ i l j, hT₂ i l k, hB l j, hB l k,
    real_inner_comm (B i k) (B j l)] at h₁
  rw [hT₃ j k i, hT₂ j k l, hB k i, hB j i] at h₂
  rw [hB k j, real_inner_comm (B i l) (B j k)] at h₃
  rw [hB l i, hB j i, hB l k] at h₄
  linear_combination (h₁ + h₂ - h₃ - h₄) / 2

section Perturbation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Eucl 3) M]
  [IsManifold 𝓘(ℝ, Eucl 3) ∞ M]

private theorem openChartTarget (x : M) : IsOpen (extChartAt 𝓘(ℝ, Eucl 3) x).target := by
  simpa [extChartAt_target] using (chartAt (Eucl 3) x).open_target

private theorem chartIsometry {g : SmoothMetric (n := 3) M} {u : M → Eucl 4}
    (hu : SmoothIsometricEmbedding g u) (x : M) (i j : Fin 3) (y : Eucl 3)
    (hy : y ∈ (extChartAt 𝓘(ℝ, Eucl 3) x).target) :
    metricCoefficient g x i j y =
      inducedCoeff (u ∘ (extChartAt 𝓘(ℝ, Eucl 3) x).symm) i j y := by
  have hc := ((contMDiffOn_extChartAt_symm (n := ∞) x y hy).contMDiffAt
    ((openChartTarget x).mem_nhds hy)).mdifferentiableAt (by simp)
  have hdu := (hu.1 ((extChartAt 𝓘(ℝ, Eucl 3) x).symm y)).mdifferentiableAt (by simp)
  unfold inducedCoeff dir metricCoefficient axis
  rw [← mfderiv_eq_fderiv, mfderiv_comp y hdu hc]
  exact (hu.2.2 _ _ _).symm

private theorem chartCoeffSmooth {g : SmoothMetric (n := 3) M} {u : M → Eucl 4}
    (hu : SmoothIsometricEmbedding g u) (x : M) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (metricCoefficient g x i j) (extChartAt 𝓘(ℝ, Eucl 3) x).target := by
  have hw := (hu.1.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
  exact (ContDiffOn.inner ℝ (dir_smooth hw (openChartTarget x) i)
    (dir_smooth hw (openChartTarget x) j)).congr (chartIsometry hu x i j)

private noncomputable def rescale (g : SmoothMetric (n := 3) M) (φ : M → ℝ)
    (hφ : ContMDiff 𝓘(ℝ, Eucl 3) 𝓘(ℝ, ℝ) ∞ φ) (hφ₀ : ∀ x, 0 ≤ φ x)
    (t : ℝ) (ht : 0 ≤ t) : SmoothMetric (n := 3) M where
  inner x := (1 + t * φ x) • g.inner x
  symm x a b := by simp [g.symm x a b]
  pos x a ha := by
    change 0 < (1 + t * φ x) * g.inner x a a
    exact mul_pos (by linarith [mul_nonneg ht (hφ₀ x)]) (g.pos x a ha)
  isVonNBounded x := by
    apply Bornology.IsVonNBounded.subset (s₂ := {a | g.inner x a a < 1}) _ (g.isVonNBounded x)
    intro a ha
    change (1 + t * φ x) * g.inner x a a < 1 at ha
    have hnonneg : 0 ≤ g.inner x a a := by
      by_cases h : a = 0
      · simp [h]
      · exact (g.pos x a h).le
    change g.inner x a a < 1
    nlinarith [mul_nonneg (mul_nonneg ht (hφ₀ x)) hnonneg]
  contMDiff := by
    have hf : ContMDiff 𝓘(ℝ, Eucl 3) 𝓘(ℝ, ℝ) ∞ (fun x => 1 + t * φ x) :=
      contMDiff_const.add (contMDiff_const.mul hφ)
    exact hf.smul_section g.contMDiff

private theorem rescaleClose {g : SmoothMetric (n := 3) M} {u : M → Eucl 4}
    (hu : SmoothIsometricEmbedding g u) (φ : M → ℝ)
    (hφ : ContMDiff 𝓘(ℝ, Eucl 3) 𝓘(ℝ, ℝ) ∞ φ) (hφ₀ : ∀ x, 0 ≤ φ x)
    (k : ℕ) (Ks : List (CompactChartSet (n := 3) M)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (t : ℝ) (ht : 0 < t), ∀ K ∈ Ks, MetricCloseOn k δ K g (rescale g φ hφ hφ₀ t ht.le) := by
  classical
  let I := {K // K ∈ Ks.toFinset} × Fin 3 × Fin 3 × Fin (k + 1)
  let F (K : CompactChartSet (n := 3) M) (i j : Fin 3) (z : Eucl 3) :=
    φ ((extChartAt 𝓘(ℝ, Eucl 3) K.center).symm z) * metricCoefficient g K.center i j z
  have hF (K : CompactChartSet (n := 3) M) (i j : Fin 3) :
      ContDiffOn ℝ ∞ (F K i j) (extChartAt 𝓘(ℝ, Eucl 3) K.center).target :=
    (hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm K.center)).contDiffOn.mul
      (chartCoeffSmooth hu K.center i j)
  have hbound (p : I) : ∃ C : ℝ, ∀ z ∈ p.1.val.points,
      ‖iteratedFDeriv ℝ p.2.2.2 (F p.1.val p.2.1 p.2.2.1) z‖ ≤ C := by
    let K := p.1.val
    let r := p.2.2.2.val
    let S := (extChartAt 𝓘(ℝ, Eucl 3) K.center).target
    have hopen : IsOpen S := openChartTarget K.center
    have hC := (contDiffOn_infty.mp (hF K p.2.1 p.2.2.1) r).continuousOn_iteratedFDerivWithin
      le_rfl hopen.uniqueDiffOn
    have hC' : ContinuousOn (iteratedFDeriv ℝ r (F K p.2.1 p.2.2.1)) S := by
      refine hC.congr (fun z hz => ?_)
      exact (iteratedFDerivWithin_eq_iteratedFDeriv hopen.uniqueDiffOn
        ((contDiffOn_infty.mp (hF K p.2.1 p.2.2.1) r).contDiffAt (hopen.mem_nhds hz)) hz).symm
    exact K.isCompact.exists_bound_of_continuousOn (hC'.mono K.subset_target)
  choose C hC using hbound
  obtain ⟨A, hA⟩ := (finite_range C).bddAbove
  obtain ⟨t, ht, htA⟩ := exists_pos_mul_lt hδ A
  refine ⟨t, ht, ?_⟩
  intro K hK i j r hr z hz
  let p : I := (⟨K, List.mem_toFinset.mpr hK⟩, i, j, ⟨r, by omega⟩)
  have hEq : (fun y => metricCoefficient (rescale g φ hφ hφ₀ t ht.le) K.center i j y -
      metricCoefficient g K.center i j y) = t • F K i j := by
    funext y
    change (1 + t * φ _) * metricCoefficient g K.center i j y -
      metricCoefficient g K.center i j y = t * (φ _ * metricCoefficient g K.center i j y)
    ring
  have hsmooth : ContDiffAt ℝ (r : ℕ∞ω) (F K i j) z :=
    (contDiffOn_infty.mp (hF K i j) r).contDiffAt
      ((openChartTarget K.center).mem_nhds (K.subset_target hz))
  rw [hEq, iteratedFDeriv_const_smul_apply hsmooth, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  exact (mul_le_mul_of_nonneg_left ((hC p z hz).trans (hA (mem_range_self p))) ht.le).trans_lt (by simpa [mul_comm] using htA)

end Perturbation

section Gluing

private theorem innerAxis (i j : Fin 3) : ⟪axis i, axis j⟫ = kronecker i j := by
  fin_cases i <;> fin_cases j <;>
    simp [axis, kronecker, EuclideanSpace.inner_single_left, EuclideanSpace.single]

private noncomputable def conformalCoeff (t : ℝ) (i j : Fin 3) (y : Eucl 3) : ℝ :=
  (1 + t * ⟪y, y⟫) * kronecker i j

private theorem dir_conformalCoeff (t : ℝ) (i j b : Fin 3) (y : Eucl 3) :
    dir b (conformalCoeff t i j) y = (2 * t * kronecker i j) * ⟪axis b, y⟫ := by
  unfold dir conformalCoeff
  have hi' := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
  have he := (((hi'.const_mul t).const_add 1).mul_const (kronecker i j)).fderiv
  rw [show fderiv ℝ (fun z : Eucl 3 => (1 + t * ⟪z, z⟫) * kronecker i j) y = _ from he]
  simp [fderivInnerCLM, real_inner_comm y (axis b)]
  ring

private theorem dir_innerAxis (a b : Fin 3) (c : ℝ) (y : Eucl 3) :
    dir a (fun z : Eucl 3 => c * ⟪axis b, z⟫) y = c * ⟪axis b, axis a⟫ := by
  unfold dir
  have h := ((innerSL ℝ (axis b)).hasFDerivAt (x := y)).const_mul c
  rw [show fderiv ℝ (fun z : Eucl 3 => c * ⟪axis b, z⟫) y = _ from h.fderiv]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Eucl 3) M]
  [IsManifold 𝓘(ℝ, Eucl 3) ∞ M]

private theorem normSqSmooth {u : M → Eucl 4}
    (hu : ContMDiff 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Eucl 4) ∞ u) :
    ContMDiff 𝓘(ℝ, Eucl 3) 𝓘(ℝ, ℝ) ∞ (fun x => ⟪u x, u x⟫) :=
  (contDiff_inner (𝕜 := ℝ)).contMDiff.comp (hu.prodMk_space hu)

private theorem rescaledObstruction {g : SmoothMetric (n := 3) M} {u v : M → Eucl 4}
    (hu : SmoothIsometricEmbedding g u) {s : Set (Eucl 3)} (hs : IsOpen s) (h0 : 0 ∈ s)
    (ξ : Eucl 3 → M) (hξ : ContMDiffOn 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Eucl 3) ∞ ξ s)
    (P : Eucl 3 →ₗᵢ[ℝ] Eucl 4) (hP : ∀ y ∈ s, u (ξ y) = P y)
    (t : ℝ) (ht : 0 < t)
    (hv : SmoothIsometricEmbedding
      (rescale g (fun x => ⟪u x, u x⟫) (normSqSmooth hu.1) (fun _ => real_inner_self_nonneg) t ht.le) v) :
    False := by
  have hc {m : M → Eucl 4} (hm : ContMDiff 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Eucl 4) ∞ m)
      (y : Eucl 3) (hy : y ∈ s) (a : Fin 3) :
      dir a (m ∘ ξ) y = mfderiv 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Eucl 4) m (ξ y)
        (mfderiv 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Eucl 3) ξ y (axis a)) := by
    unfold dir
    rw [← mfderiv_eq_fderiv, mfderiv_comp y
      ((hm (ξ y)).mdifferentiableAt (by simp))
      ((hξ y hy).contMDiffAt (hs.mem_nhds hy) |>.mdifferentiableAt (by simp))]
    rfl
  have hcoeff (i j : Fin 3) (y : Eucl 3) (hy : y ∈ s) :
      inducedCoeff (v ∘ ξ) i j y = conformalCoeff t i j y := by
    have hpu : (u ∘ ξ) =ᶠ[nhds y] P :=
      Filter.eventually_of_mem (hs.mem_nhds hy) (fun z hz => hP z hz)
    have hd (a : Fin 3) : dir a (u ∘ ξ) y = P (axis a) := by
      unfold dir
      rw [hpu.fderiv_eq, show fderiv ℝ (⇑P) y = _ from P.toContinuousLinearMap.hasFDerivAt.fderiv]
      rfl
    unfold inducedCoeff
    rw [hc hv.1 y hy i, hc hv.1 y hy j, hv.2.2]
    change (1 + t * ⟪u (ξ y), u (ξ y)⟫) * g.inner (ξ y)
      (mfderiv 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Eucl 3) ξ y (axis i))
      (mfderiv 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Eucl 3) ξ y (axis j)) = _
    rw [← hu.2.2, ← hc hu.1 y hy i, ← hc hu.1 y hy j, hd i, hd j,
      hP y hy, P.inner_map_map, P.inner_map_map, innerAxis]
    rfl
  have hder (i j b : Fin 3) (y : Eucl 3) (hy : y ∈ s) :
      dir b (inducedCoeff (v ∘ ξ) i j) y = (2 * t * kronecker i j) * ⟪axis b, y⟫ := by
    have he : inducedCoeff (v ∘ ξ) i j =ᶠ[nhds y] conformalCoeff t i j :=
      Filter.eventually_of_mem (hs.mem_nhds hy) (hcoeff i j)
    exact (congrArg (fun D : Eucl 3 →L[ℝ] ℝ => D (axis b)) he.fderiv_eq).trans
      (dir_conformalCoeff t i j b y)
  refine chartObstruction hs h0 (v ∘ ξ) (hv.1.comp_contMDiffOn hξ).contDiffOn t ht ?_ ?_ ?_
  · intro i j
    simpa [conformalCoeff] using hcoeff i j 0 h0
  · intro i j a
    simp [hder i j a 0 h0]
  · intro i j a b
    have he : dir b (inducedCoeff (v ∘ ξ) i j) =ᶠ[nhds 0]
        (fun z => (2 * t * kronecker i j) * ⟪axis b, z⟫) :=
      Filter.eventually_of_mem (hs.mem_nhds h0) (hder i j b)
    rw [show dir a (dir b (inducedCoeff (v ∘ ξ) i j)) 0 =
      dir a (fun z => (2 * t * kronecker i j) * ⟪axis b, z⟫) 0 from
        congrArg (fun D : Eucl 3 →L[ℝ] ℝ => D (axis a)) he.fderiv_eq]
    rw [dir_innerAxis, real_inner_comm (axis a) (axis b), innerAxis]

end Gluing

section InducedMetric

open Bundle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Eucl 3) M]
  [IsManifold 𝓘(ℝ, Eucl 3) ∞ M]

set_option synthInstance.maxHeartbeats 160000 in
private noncomputable def immersionForm (u : M → Eucl 4) (x : M) :
    TangentSpace 𝓘(ℝ, Eucl 3) x →L[ℝ] TangentSpace 𝓘(ℝ, Eucl 3) x →L[ℝ] ℝ :=
  let D : Eucl 3 →L[ℝ] Eucl 4 := mfderiv 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Eucl 4) u x
  ((ContinuousLinearMap.compL ℝ (Eucl 3) (Eucl 4) ℝ).flip D) ∘SL
    ((innerSL ℝ (E := Eucl 4)) ∘SL D)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 160000 in
private theorem immersionFormSmooth {u : M → Eucl 4}
    (hu : ContMDiff 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Eucl 4) ∞ u) :
    ContMDiff 𝓘(ℝ, Eucl 3) (𝓘(ℝ, Eucl 3).prod 𝓘(ℝ, Eucl 3 →L[ℝ] Eucl 3 →L[ℝ] ℝ)) ∞
      (fun x => (⟨x, immersionForm u x⟩ :
        TotalSpace (Eucl 3 →L[ℝ] Eucl 3 →L[ℝ] ℝ)
          (fun x => TangentSpace 𝓘(ℝ, Eucl 3) x →L[ℝ] TangentSpace 𝓘(ℝ, Eucl 3) x →L[ℝ] ℝ))) := by
  intro x
  rw [contMDiffAt_section]
  let D (y : M) := inTangentCoordinates 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Eucl 4) id u
    (mfderiv 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Eucl 4) u) x y
  have hD : ContMDiffAt 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Eucl 3 →L[ℝ] Eucl 4) ∞ D x :=
    (hu x).mfderiv_const (by simp)
  let L := (ContinuousLinearMap.compL ℝ (Eucl 3) (Eucl 4) ℝ).flip
  have hLs : ContMDiff 𝓘(ℝ, Eucl 3 →L[ℝ] Eucl 4)
      𝓘(ℝ, (Eucl 4 →L[ℝ] ℝ) →L[ℝ] Eucl 3 →L[ℝ] ℝ) ∞ L :=
    ContinuousLinearMap.contMDiff (𝕜 := ℝ) (n := ∞) (E := Eucl 3 →L[ℝ] Eucl 4)
      (F := (Eucl 4 →L[ℝ] ℝ) →L[ℝ] Eucl 3 →L[ℝ] ℝ) L
  have hL : ContMDiffAt 𝓘(ℝ, Eucl 3) 𝓘(ℝ, (Eucl 4 →L[ℝ] ℝ) →L[ℝ] Eucl 3 →L[ℝ] ℝ)
      ∞ (fun y => L (D y)) x :=
    (hLs (D x)).comp x hD
  have hB := hL.clm_comp
    (g := fun y => L (D y)) (f := fun y => (innerSL ℝ) ∘SL D y)
    (contMDiffAt_const.clm_comp hD)
  apply hB.congr_of_eventuallyEq
  filter_upwards [(chartAt (Eucl 3) x).open_source.mem_nhds (mem_chart_source _ _)] with y hy
  ext a b
  have hhy : y ∈ (trivializationAt (Eucl 3 →L[ℝ] ℝ)
      (fun z => TangentSpace 𝓘(ℝ, Eucl 3) z →L[ℝ] ℝ) x).baseSet := by
    simpa using hy
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply]
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hhy]
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply]
  simp [L, D, immersionForm, inTangentCoordinates, ContinuousLinearMap.inCoordinates, hy,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.one_def] <;> rfl

set_option synthInstance.maxHeartbeats 160000 in
private noncomputable def immersionMetric {u : M → Eucl 4}
    (hu : ContMDiff 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Eucl 4) ∞ u)
    (hI : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Eucl 4) u x)) :
    SmoothMetric (n := 3) M where
  inner := immersionForm u
  symm x a b := by
    let D : Eucl 3 →L[ℝ] Eucl 4 := mfderiv 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Eucl 4) u x
    exact real_inner_comm (D b) (D a)
  pos x a ha := by
    let D : Eucl 3 →L[ℝ] Eucl 4 := mfderiv 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Eucl 4) u x
    have hne : D a ≠ 0 := by
      intro hh
      exact ha (hI x (hh.trans D.map_zero.symm))
    change 0 < ⟪D a, D a⟫
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  isVonNBounded x := by
    let D : Eucl 3 →L[ℝ] Eucl 4 := mfderiv 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Eucl 4) u x
    obtain ⟨K, _, hK⟩ := D.toLinearMap.injective_iff_antilipschitz.mp (hI x)
    have hs : Bornology.IsVonNBounded ℝ {a : Eucl 3 | ⟪D a, D a⟫ < 1} := by
      apply NormedSpace.isVonNBounded_of_isBounded ℝ
      apply (hK.isBounded_preimage (Metric.isBounded_ball (x := (0 : Eucl 4)) (r := 1))).subset
      intro a ha
      change ⟪D a, D a⟫ < 1 at ha
      rw [real_inner_self_eq_norm_sq] at ha
      change D a ∈ Metric.ball (0 : Eucl 4) 1
      rw [Metric.mem_ball, dist_zero_right]
      nlinarith [norm_nonneg (D a)]
    exact hs
  contMDiff := immersionFormSmooth hu

end InducedMetric

universe u

private abbrev Ambient := ULift.{u} (Eucl 4)

set_option synthInstance.maxHeartbeats 160000 in
private noncomputable def ambientDown : Ambient.{u} →ₗ[ℝ] Eucl 4 where
  toFun := ULift.down
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option synthInstance.maxHeartbeats 160000 in
private noncomputable instance ambientInner : InnerProductSpace ℝ Ambient.{u} :=
  InnerProductSpace.induced ambientDown

set_option synthInstance.maxHeartbeats 160000 in
private noncomputable def ambientIso : Ambient.{u} ≃ₗᵢ[ℝ] Eucl 4 where
  toLinearEquiv := LinearEquiv.ofBijective ambientDown ⟨ULift.down_injective, ULift.down_surjective⟩
  norm_map' _ := rfl

set_option synthInstance.maxHeartbeats 160000 in
private instance ambientDim : Fact (Module.finrank ℝ Ambient.{u} = 3 + 1) :=
  ⟨by simpa using (ambientIso.{u}.toLinearEquiv.finrank_eq)⟩

private abbrev Sphere := Metric.sphere (0 : Ambient.{u}) 1

set_option synthInstance.maxHeartbeats 160000 in
private noncomputable def pole : Ambient.{u} :=
  ULift.up (EuclideanSpace.single 3 1)

set_option synthInstance.maxHeartbeats 160000 in
private theorem normPole : ‖pole.{u}‖ = 1 := by
  change ‖EuclideanSpace.single (3 : Fin 4) (1 : ℝ)‖ = 1
  simp [EuclideanSpace.single]

set_option synthInstance.maxHeartbeats 160000 in
private noncomputable def height : Ambient.{u} →L[ℝ] ℝ := innerSL ℝ pole

set_option synthInstance.maxHeartbeats 160000 in
private theorem heightPole : height pole.{u} = 1 := by
  change ⟪pole.{u}, pole.{u}⟫ = _
  rw [real_inner_self_eq_norm_sq, normPole]
  norm_num

set_option synthInstance.maxHeartbeats 160000 in
private noncomputable def horiz : Ambient.{u} →L[ℝ] Ambient.{u} :=
  ContinuousLinearMap.id ℝ Ambient.{u} - height.{u}.smulRight pole.{u}

set_option synthInstance.maxHeartbeats 160000 in
private theorem horiz_apply (x : Ambient.{u}) : horiz x = x - height x • pole := rfl

set_option synthInstance.maxHeartbeats 160000 in
private theorem heightHoriz (x : Ambient.{u}) : height (horiz x) = 0 := by
  rw [horiz_apply, map_sub, map_smul, heightPole, smul_eq_mul, mul_one, sub_self]

set_option synthInstance.maxHeartbeats 160000 in
private theorem horizPole : horiz pole.{u} = 0 := by
  rw [horiz_apply, heightPole, one_smul, sub_self]

set_option synthInstance.maxHeartbeats 160000 in
private theorem horizDecomp (x : Ambient.{u}) : horiz x + height x • pole = x := by
  rw [horiz_apply, sub_add_cancel]

set_option synthInstance.maxHeartbeats 160000 in
private theorem sphereNormDecomp (x : Sphere.{u}) :
    ⟪horiz x.val, horiz x.val⟫ + height x.val ^ 2 = 1 := by
  have h : ⟪x.val, x.val⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.prop]
    norm_num
  have ho : ⟪pole, horiz x.val⟫ = 0 := heightHoriz x.val
  rw [← horizDecomp x.val] at h
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    ho, real_inner_comm pole (horiz x.val), mul_zero, zero_add, add_zero] at h
  have hn : @inner ℝ Ambient.{u} _ pole.{u} pole.{u} = 1 := heightPole.{u}
  rw [hn, mul_one] at h
  nlinarith

-- Flatten the upper cap while retaining the height on the lower hemisphere.
set_option synthInstance.maxHeartbeats 160000 in
private noncomputable def flatHeight (z : ℝ) : ℝ := z * (1 - Real.smoothTransition (2 * z))

set_option synthInstance.maxHeartbeats 160000 in
private theorem flatSmooth : ContDiff ℝ ∞ flatHeight :=
  contDiff_id.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)))

set_option synthInstance.maxHeartbeats 160000 in
private theorem flat_nonpos {z : ℝ} (hz : z ≤ 0) : flatHeight z = z := by
  simp [flatHeight, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * z ≤ 0)]

set_option synthInstance.maxHeartbeats 160000 in
private theorem flat_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ flatHeight z :=
  mul_nonneg hz (sub_nonneg.mpr (Real.smoothTransition.le_one _))

set_option synthInstance.maxHeartbeats 160000 in
private theorem flat_zero {z : ℝ} (hz : 1 / 2 ≤ z) : flatHeight z = 0 := by
  simp [flatHeight, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * z)]

set_option synthInstance.maxHeartbeats 160000 in
private theorem flatDeriv : HasDerivAt flatHeight 1 0 := by
  have hs : ContDiff ℝ ∞ (fun z : ℝ => Real.smoothTransition (2 * z)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have h : DifferentiableAt ℝ (fun z : ℝ => Real.smoothTransition (2 * z)) 0 :=
    hs.contDiffAt.differentiableAt (by simp)
  have hd := (hasDerivAt_id (0 : ℝ)).mul ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h.hasDerivAt)
  have he : 1 * (1 - Real.smoothTransition (2 * (0 : ℝ))) +
      id (0 : ℝ) * (0 - deriv (fun z => Real.smoothTransition (2 * z)) 0) = 1 := by
    simp [Real.smoothTransition.zero]
  have hd' : HasDerivAt flatHeight
      (1 * (1 - Real.smoothTransition (2 * (0 : ℝ))) +
        id (0 : ℝ) * (0 - deriv (fun z => Real.smoothTransition (2 * z)) 0)) 0 := hd
  simpa only [he] using hd'

set_option synthInstance.maxHeartbeats 160000 in
private noncomputable def flatten (x : Ambient.{u}) : Ambient.{u} :=
  horiz x + flatHeight (height x) • pole

set_option synthInstance.maxHeartbeats 160000 in
private theorem flattenSmooth : ContDiff ℝ ∞ (flatten : Ambient.{u} → Ambient.{u}) :=
  horiz.contDiff.add ((flatSmooth.comp height.contDiff).smul contDiff_const)

set_option synthInstance.maxHeartbeats 160000 in
private theorem flattenHeight (x : Ambient.{u}) : height (flatten x) = flatHeight (height x) := by
  rw [flatten, map_add, heightHoriz, map_smul, heightPole, smul_eq_mul, mul_one, zero_add]

set_option synthInstance.maxHeartbeats 160000 in
private theorem flattenHoriz (x : Ambient.{u}) : horiz (flatten x) = horiz x := by
  rw [horiz_apply (flatten x), flattenHeight, flatten, add_sub_cancel_right]

set_option synthInstance.maxHeartbeats 160000 in
private theorem injFlattenSphere : Function.Injective (fun x : Sphere.{u} => flatten x.val) := by
  intro x y h
  have hz := congrArg height h
  simp only [flattenHeight] at hz
  have hp := congrArg horiz h
  simp only [flattenHoriz] at hp
  have hx := sphereNormDecomp x
  have hy := sphereNormDecomp y
  rw [hp] at hx
  have he : height x.val = height y.val := by
    have hsq : height x.val ^ 2 = height y.val ^ 2 := by linarith
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with h' | h'
    · exact h'
    · by_contra hne
      rcases lt_trichotomy (height x.val) 0 with hn | h0 | hh
      · rw [flat_nonpos hn.le] at hz
        have hp' : 0 ≤ height y.val := by linarith
        linarith [flat_nonneg hp']
      · exact hne (by linarith)
      · have hn' : height y.val < 0 := by linarith
        rw [flat_nonpos hn'.le] at hz
        linarith [flat_nonneg hh.le]
  exact Subtype.ext (by rw [← horizDecomp x.val, ← horizDecomp y.val, hp, he])

set_option synthInstance.maxHeartbeats 160000 in
private theorem flattenDerivative (x : Ambient.{u}) :
    HasFDerivAt flatten
      (horiz + ((deriv flatHeight (height x)) • height).smulRight pole) x := by
  exact horiz.hasFDerivAt.add
    (((flatSmooth.contDiffAt.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt x
      height.hasFDerivAt).smul_const pole)

set_option synthInstance.maxHeartbeats 160000 in
private theorem derivFlattenTangentInjective (x : Sphere.{u}) :
    Function.Injective (mfderiv 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Ambient) (fun x : Sphere => flatten x.val) x) := by
  let D : TangentSpace 𝓘(ℝ, Eucl 3) x →L[ℝ] Ambient.{u} := mfderiv 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Ambient) (Subtype.val : Sphere → Ambient) x
  have hD : Function.Injective D := mfderiv_coe_sphere_injective x
  have hC := (contMDiff_coe_sphere (m := ∞) (n := 3) (E := Ambient)).mdifferentiableAt (x := x) (by simp)
  change Function.Injective (mfderiv 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Ambient)
    (flatten ∘ Subtype.val) x)
  rw [mfderiv_comp x (flattenSmooth.contMDiff.mdifferentiableAt (by simp)) hC,
    mfderiv_eq_fderiv, (flattenDerivative x.val).fderiv]
  apply (LinearMap.ker_eq_bot.mp ?_)
  rw [LinearMap.ker_eq_bot']
  intro a ha
  change horiz (D a) + (deriv flatHeight (height x.val) * height (D a)) • pole = 0 at ha
  have hP : horiz (D a) = 0 := by
    have h := congrArg horiz ha
    rw [map_add, map_smul, horizPole, smul_zero, add_zero, map_zero, horiz_apply (horiz (D a)),
      heightHoriz, zero_smul, sub_zero] at h
    exact h
  have he : D a = height (D a) • pole := by
    exact (horizDecomp (D a)).symm.trans (by rw [hP, zero_add])
  have horth : ⟪x.val, D a⟫ = 0 := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    rw [← range_mfderiv_coe_sphere (n := 3) x]
    exact ⟨a, rfl⟩
  have hz : height (D a) = 0 := by
    by_cases hx : height x.val = 0
    · rw [hx, flatDeriv.deriv, one_mul, hP, zero_add] at ha
      have hh := congrArg height ha
      simpa [heightPole] using hh
    · have hh : height (D a) * height x.val = 0 := by
        change height (D a) * ⟪pole, x.val⟫ = 0
        rw [he, real_inner_smul_right, real_inner_comm pole x.val] at horth
        exact horth
      exact (mul_eq_zero.mp hh).resolve_right hx
  apply hD
  rw [map_zero, he, hz, zero_smul]

set_option synthInstance.maxHeartbeats 160000 in
private noncomputable def sphereEmbedding (x : Sphere.{u}) : Eucl 4 :=
  ambientIso (flatten x.val)

set_option synthInstance.maxHeartbeats 160000 in
private theorem sphereEmbeddingSmooth :
    ContMDiff 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Eucl 4) ∞ (sphereEmbedding : Sphere.{u} → Eucl 4) :=
  ambientIso.toContinuousLinearEquiv.contDiff.contMDiff.comp
    (flattenSmooth.contMDiff.comp contMDiff_coe_sphere)

set_option synthInstance.maxHeartbeats 160000 in
private theorem sphereEmbeddingInjective : Function.Injective (sphereEmbedding : Sphere.{u} → Eucl 4) :=
  ambientIso.injective.comp injFlattenSphere

set_option synthInstance.maxHeartbeats 160000 in
private theorem sphereEmbeddingDerivativeInjective (x : Sphere.{u}) :
    Function.Injective (mfderiv 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Eucl 4) sphereEmbedding x) := by
  change Function.Injective (mfderiv 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Eucl 4)
    (ambientIso.toContinuousLinearEquiv ∘ (flatten ∘ (Subtype.val : Sphere → Ambient))) x)
  have hh : ContMDiff 𝓘(ℝ, Ambient.{u}) 𝓘(ℝ, Eucl 4) ∞
      (ambientIso.{u}.toContinuousLinearEquiv : Ambient.{u} → Eucl 4) :=
    ambientIso.toContinuousLinearEquiv.contDiff.contMDiff
  rw [mfderiv_comp x (hh _ |>.mdifferentiableAt (by simp))
    ((flattenSmooth.contMDiff.comp contMDiff_coe_sphere).mdifferentiableAt (by simp))]
  have hder : mfderiv 𝓘(ℝ, Ambient.{u}) 𝓘(ℝ, Eucl 4)
      ambientIso.{u}.toContinuousLinearEquiv (flatten x.val) =
        ambientIso.{u}.toContinuousLinearEquiv.toContinuousLinearMap :=
    mfderiv_eq_fderiv.trans
      ambientIso.{u}.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv
  change Function.Injective (mfderiv 𝓘(ℝ, Ambient.{u}) 𝓘(ℝ, Eucl 4)
    ambientIso.{u}.toContinuousLinearEquiv (flatten x.val) ∘SL
      mfderiv 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Ambient.{u}) (flatten ∘ Subtype.val) x)
  rw [hder]
  exact ambientIso.injective.comp (derivFlattenTangentInjective x)

set_option synthInstance.maxHeartbeats 160000 in
private noncomputable def equatorIso :
    Eucl 3 ≃ₗᵢ[ℝ] (ℝ ∙ pole.{u})ᗮ :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton 3 (by
    intro h
    simpa [h] using normPole.{u} : pole.{u} ≠ 0)).repr.symm

set_option synthInstance.maxHeartbeats 160000 in
private noncomputable def equator : Eucl 3 →ₗᵢ[ℝ] Ambient.{u} :=
  (ℝ ∙ pole.{u})ᗮ.subtypeₗᵢ.comp equatorIso.toLinearIsometry

set_option synthInstance.maxHeartbeats 160000 in
private theorem equatorHeight (y : Eucl 3) : height (equator.{u} y) = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (equatorIso.{u} y).prop

-- Extend the cap parametrization smoothly to the whole coordinate space.
set_option synthInstance.maxHeartbeats 160000 in
private noncomputable def clamp (y : Eucl 3) : Eucl 3 :=
  (1 - Real.smoothTransition (4 * ⟪y, y⟫ - 1)) • y

set_option synthInstance.maxHeartbeats 160000 in
private theorem clampSmooth : ContDiff ℝ ∞ clamp :=
  (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_inner.comp (contDiff_id.prodMk contDiff_id))).sub
      contDiff_const))).smul contDiff_id

set_option synthInstance.maxHeartbeats 160000 in
private theorem clampBound (y : Eucl 3) : ‖clamp y‖ ^ 2 < 1 := by
  by_cases hy : 1 / 2 ≤ ‖y‖ ^ 2
  · have ht : 1 ≤ 4 * ⟪y, y⟫ - 1 := by rw [real_inner_self_eq_norm_sq]; linarith
    have hz : clamp y = 0 := by
      unfold clamp
      rw [Real.smoothTransition.one_of_one_le ht, sub_self, zero_smul]
    simp [hz]
  · have h : 0 ≤ 1 - Real.smoothTransition (4 * ⟪y, y⟫ - 1) :=
      sub_nonneg.mpr (Real.smoothTransition.le_one _)
    have h' : 1 - Real.smoothTransition (4 * ⟪y, y⟫ - 1) ≤ 1 :=
      sub_le_self _ (Real.smoothTransition.nonneg _)
    have hn : ‖clamp y‖ ≤ ‖y‖ := by
      rw [clamp, norm_smul, Real.norm_eq_abs, abs_of_nonneg h]
      exact mul_le_of_le_one_left (norm_nonneg _) h'
    nlinarith [mul_nonneg (sub_nonneg.mpr hn)
      (add_nonneg (norm_nonneg y) (norm_nonneg (clamp y)))]

set_option synthInstance.maxHeartbeats 160000 in
private noncomputable def capHeight (y : Eucl 3) : ℝ :=
  Real.sqrt (1 - ⟪clamp y, clamp y⟫)

set_option synthInstance.maxHeartbeats 160000 in
private theorem capSmooth : ContDiff ℝ ∞ capHeight := by
  have h : ContDiff ℝ ∞ (fun y => 1 - ⟪clamp y, clamp y⟫) :=
    contDiff_const.sub (contDiff_inner.comp (clampSmooth.prodMk clampSmooth))
  exact h.sqrt (fun y => by rw [real_inner_self_eq_norm_sq]; linarith [clampBound y])

set_option synthInstance.maxHeartbeats 160000 in
private noncomputable def capPoint (y : Eucl 3) : Ambient.{u} :=
  equator (clamp y) + capHeight y • pole

set_option synthInstance.maxHeartbeats 160000 in
private theorem capPointSmooth : ContDiff ℝ ∞ (capPoint : Eucl 3 → Ambient.{u}) :=
  (equator.toContinuousLinearMap.contDiff.comp clampSmooth).add (capSmooth.smul contDiff_const)

set_option synthInstance.maxHeartbeats 160000 in
private theorem capPointMem (y : Eucl 3) : capPoint.{u} y ∈ Metric.sphere 0 1 := by
  have hz : ⟪pole.{u}, equator.{u} (clamp y)⟫ = 0 := equatorHeight (clamp y)
  have hs : (capHeight y) ^ 2 = 1 - ‖clamp y‖ ^ 2 := by
    rw [capHeight, real_inner_self_eq_norm_sq]
    exact Real.sq_sqrt (by linarith [clampBound y])
  rw [mem_sphere_zero_iff_norm]
  have hi : ⟪capPoint.{u} y, capPoint.{u} y⟫ = 1 := by
    have ho : ⟪equator.{u} (clamp y), capHeight y • pole.{u}⟫ = 0 := by
      rw [real_inner_smul_right, real_inner_comm pole (equator.{u} (clamp y)), hz, mul_zero]
    have hadd : ‖equator.{u} (clamp y) + capHeight y • pole.{u}‖ ^ 2 =
        ‖equator.{u} (clamp y)‖ ^ 2 + ‖capHeight y • pole.{u}‖ ^ 2 := by
      simpa only [pow_two] using
        (norm_add_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero _ _).mpr ho
    rw [real_inner_self_eq_norm_sq, capPoint, hadd, LinearIsometry.norm_map, norm_smul, normPole,
      mul_one, Real.norm_eq_abs, sq_abs, hs]
    ring
  rw [real_inner_self_eq_norm_sq] at hi
  nlinarith [norm_nonneg (capPoint.{u} y)]

set_option synthInstance.maxHeartbeats 160000 in
private noncomputable def capParam (y : Eucl 3) : Sphere.{u} :=
  ⟨capPoint y, capPointMem y⟩

set_option synthInstance.maxHeartbeats 160000 in
private theorem capParamSmooth :
    ContMDiff 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Eucl 3) ∞ (capParam : Eucl 3 → Sphere.{u}) :=
  capPointSmooth.contMDiff.codRestrict_sphere capPointMem

set_option synthInstance.maxHeartbeats 160000 in
private theorem sphereFlatPatch :
    ∃ (s : Set (Eucl 3)) (_ : IsOpen s) (_ : (0 : Eucl 3) ∈ s)
      (ξ : Eucl 3 → Sphere.{u}) (_ : ContMDiffOn 𝓘(ℝ, Eucl 3) 𝓘(ℝ, Eucl 3) ∞ ξ s)
      (P : Eucl 3 →ₗᵢ[ℝ] Eucl 4), ∀ y ∈ s, sphereEmbedding (ξ y) = P y := by
  refine ⟨Metric.ball 0 (1/2), Metric.isOpen_ball, Metric.mem_ball_self (by norm_num),
    capParam, capParamSmooth.contMDiffOn, ambientIso.toLinearIsometry.comp equator, ?_⟩
  intro y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  have hs : ‖y‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg y]
  have hclamp : clamp y = y := by
    have h : 4 * ⟪y, y⟫ - 1 ≤ 0 := by rw [real_inner_self_eq_norm_sq]; linarith
    unfold clamp
    rw [Real.smoothTransition.zero_of_nonpos h, sub_zero, one_smul]
  have hh : 1 / 2 ≤ capHeight y := by
    have hnn : 0 ≤ capHeight y := Real.sqrt_nonneg _
    have he : capHeight y ^ 2 = 1 - ‖y‖ ^ 2 := by
      rw [capHeight, hclamp, real_inner_self_eq_norm_sq]
      exact Real.sq_sqrt (by linarith)
    nlinarith
  have hh' : height (capPoint.{u} y) = capHeight y := by
    rw [capPoint, map_add, equatorHeight, map_smul, heightPole, smul_eq_mul, mul_one, zero_add]
  change ambientIso (flatten (capPoint.{u} y)) = ambientIso (equator y)
  rw [flatten, hh', flat_zero hh, zero_smul, add_zero, horiz_apply, hh', capPoint, hclamp,
    add_sub_cancel_right]

set_option synthInstance.maxHeartbeats 160000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_440710.main) := by
  intro H
  have H' := @H 3 4 Sphere inferInstance inferInstance inferInstance inferInstance inferInstance
  let g := immersionMetric sphereEmbeddingSmooth sphereEmbeddingDerivativeInjective
  have hu : SmoothIsometricEmbedding g sphereEmbedding := by
    refine ⟨sphereEmbeddingSmooth,
      (sphereEmbeddingSmooth.continuous.isClosedEmbedding sphereEmbeddingInjective).isEmbedding,
      ?_⟩
    intro x a b
    rfl
  obtain ⟨k, -, hk⟩ := H' g sphereEmbedding hu
  obtain ⟨Ks, δ, hδ, hStable⟩ := hk 1 zero_lt_one
  obtain ⟨t, ht, hclose⟩ := rescaleClose hu (fun x => ⟪sphereEmbedding x, sphereEmbedding x⟫)
    (normSqSmooth hu.1) (fun _ => real_inner_self_nonneg) k Ks δ hδ
  obtain ⟨v, hv, -⟩ := hStable
    (rescale g (fun x => ⟪sphereEmbedding x, sphereEmbedding x⟫)
      (normSqSmooth hu.1) (fun _ => real_inner_self_nonneg) t ht.le) hclose
  obtain ⟨s, hs, h0, ξ, hξ, P, hP⟩ := sphereFlatPatch
  exact rescaledObstruction hu hs h0 ξ hξ P hP t ht hv
