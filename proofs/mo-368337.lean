import OMAStatements.S_mo_368337

/-
Crux (finiteCubicFamily_pairJetRegular). Let E be a finite-dimensional real inner
product space, G a finite-dimensional real normed space, and M and N smooth
manifolds modeled on E and G respectively. For every sequence
A : ℕ → CubicPatch E G M N, every smooth f : M → N, all m, l : ℕ, every
e : G ≃L[ℝ] (Fin (m + 1) → ℝ), and every p : Fin l → CubicData E G, assume
that for every i : Fin l and z ∈ tsupport (A i).a, the i-stage prefix value
cubicStage A f i (prefixParam l p) z belongs to interior {w | (A i).β w = 1}
and ‖(A i).velocity z (p i)‖ < (A i).radius / 4. Write F for
finiteCubicFamily A f l. For all distinct x, y : M with F (x, p) = F (y, p),
if (∃ i < l, 0 < (A i).a x) and (∃ j < l, 0 < (A j).a y), there exist
source charts c, c' and a target chart d in the respective smooth maximal
atlases with x ∈ c.source, y ∈ c'.source, and both F (x, p) and F (y, p)
in d.source, such that the derivative in the parameter variable of
firstJet (e ∘ pairFamilyDifference F c c' d) at ((c x, c' y), p) is surjective.

Vary the last patch with positive weight at each point. Each direction
prescribes the first jet there and vanishes to first order at the other
point. In the direction associated with the second point, hold the value
fixed and transfer the spatial derivative by the invertible differential
between target charts.

The exact rational overlap, stabilization, and jet checks are in
scratch/box/test_patch_box.py and scratch/box/test_pair_directions.py.
-/

open Set Function Filter Module Manifold
open scoped Topology ContDiff BigOperators Manifold RealInnerProductSpace ENNReal

universe u v

noncomputable section

namespace ImmersionPerturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {m : ℕ}

abbrev Rows (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :=
  Fin m → (E →L[ℝ] ℝ)

abbrev AffineParameters (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :=
  Rows E m × (Fin m → ℝ)

abbrev BadParameters (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :=
  E × (Rows E m × (Fin m → ℝ))

def badRows (D : E → Rows E (m + 1)) (j : Fin (m + 1))
    (p : BadParameters E m) : Rows E (m + 1) :=
  j.insertNth
    (-D p.1 j - ∑ i : Fin m, p.2.2 i • (D p.1 (j.succAbove i) + p.2.1 i))
    p.2.1

def describeBadParameters (g : E → Fin (m + 1) → ℝ) (D : E → Rows E (m + 1))
    (j : Fin (m + 1)) (p : BadParameters E m) : AffineParameters E (m + 1) :=
  (badRows D j p, fun i => -g p.1 i - badRows D j p i p.1)

theorem contDiffOn_badRows {s : Set E} {D : E → Rows E (m + 1)}
    (hD : ContDiffOn ℝ 1 D s) (j : Fin (m + 1)) :
    ContDiffOn ℝ 1 (badRows D j) (Prod.fst ⁻¹' s) := by
  have hD' : ContDiffOn ℝ 1 (fun p : BadParameters E m => D p.1) (Prod.fst ⁻¹' s) :=
    hD.comp contDiff_fst.contDiffOn (fun _ h => h)
  have hd (i : Fin (m + 1)) : ContDiffOn ℝ 1 (fun p : BadParameters E m => D p.1 i)
      (Prod.fst ⁻¹' s) := contDiffOn_pi.1 hD' i
  apply contDiffOn_pi.2
  intro i
  refine j.succAboveCases ?_ (fun a => ?_) i
  · simp only [badRows, Fin.insertNth_apply_same]
    refine (hd j).neg.sub (ContDiffOn.sum fun a _ => ?_)
    have hw : ContDiffOn ℝ 1 (fun p : BadParameters E m => p.2.2 a)
        (Prod.fst ⁻¹' s) := by fun_prop
    have ha : ContDiffOn ℝ 1 (fun p : BadParameters E m => p.2.1 a)
        (Prod.fst ⁻¹' s) := by fun_prop
    exact hw.smul ((hd (j.succAbove a)).add ha)
  · simp only [badRows, Fin.insertNth_apply_succAbove]
    fun_prop

theorem contDiffOn_describeBadParameters {s : Set E}
    {g : E → Fin (m + 1) → ℝ} {D : E → Rows E (m + 1)}
    (hg : ContDiffOn ℝ 1 g s) (hD : ContDiffOn ℝ 1 D s) (j : Fin (m + 1)) :
    ContDiffOn ℝ 1 (describeBadParameters g D j) (Prod.fst ⁻¹' s) := by
  have hB := contDiffOn_badRows hD j
  have hg' : ContDiffOn ℝ 1 (fun p : BadParameters E m => g p.1) (Prod.fst ⁻¹' s) :=
    hg.comp contDiff_fst.contDiffOn (fun _ h => h)
  refine hB.prodMk (contDiffOn_pi.2 fun i => ?_)
  change ContDiffOn ℝ 1 (fun p : BadParameters E m => -g p.1 i - badRows D j p i p.1)
    (Prod.fst ⁻¹' s)
  have hgi := contDiffOn_pi.1 hg' i
  have hBi := contDiffOn_pi.1 hB i
  exact hgi.neg.sub (hBi.clm_apply contDiff_fst.contDiffOn)

theorem finrank_rows (r : ℕ) : finrank ℝ (Rows E r) = r * finrank ℝ E := by
  have hE : finrank ℝ (E →L[ℝ] ℝ) = finrank ℝ E :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq.symm.trans
      Subspace.dual_finrank_eq
  simp [Rows, Module.finrank_pi_fintype, hE]

theorem dimension_badParameters_lt :
    finrank ℝ (BadParameters E m) < finrank ℝ (AffineParameters E (m + 1)) := by
  change finrank ℝ (E × (Rows E m × (Fin m → ℝ))) <
    finrank ℝ (Rows E (m + 1) × (Fin (m + 1) → ℝ))
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, finrank_rows, finrank_rows]
  simp only [Module.finrank_pi, Fintype.card_fin, Nat.add_mul, Nat.one_mul]
  omega

theorem image_dimH_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : Set X} (hs : IsOpen s) {f : X → Y} (hf : ContDiffOn ℝ 1 f s) :
    dimH (f '' s) ≤ finrank ℝ X := by
  obtain h := dimH_image_le_of_locally_lipschitzOn (f := f) (s := s) (fun x hx => by
    obtain ⟨C, t, ht, hL⟩ := ((hf x hx).contDiffAt (hs.mem_nhds hx)).exists_lipschitzOnWith
    exact ⟨C, t, nhdsWithin_le_nhds ht, hL⟩)
  exact h.trans (Real.dimH_univ_eq_finrank X ▸ dimH_mono (subset_univ s))

theorem badParameter_mem_image {s : Set E}
    {g : E → Fin (m + 1) → ℝ} {D : E → Rows E (m + 1)}
    {p : AffineParameters E (m + 1)} {x : E} (hx : x ∈ s)
    (hz : ∀ i, g x i + p.1 i x + p.2 i = 0)
    (hn : ¬ Surjective (ContinuousLinearMap.pi (fun i => D x i + p.1 i))) :
    p ∈ ⋃ j : Fin (m + 1), describeBadParameters g D j '' (Prod.fst ⁻¹' s) := by
  classical
  let L := ContinuousLinearMap.pi (fun i => D x i + p.1 i)
  have hL : L.range < ⊤ := lt_top_iff_ne_top.2 (fun h => hn (LinearMap.range_eq_top.1 h))
  obtain ⟨ell, hell, hker⟩ := L.range.exists_le_ker_of_lt_top hL
  let basis := Pi.basisFun ℝ (Fin (m + 1))
  let c : Fin (m + 1) → ℝ := fun i => ell (basis i)
  have hform (y : Fin (m + 1) → ℝ) : ell y = ∑ i, y i * c i := by
    conv_lhs => rw [← basis.sum_repr y]
    simp [basis, c, smul_eq_mul]
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra! h
    apply hell
    ext y
    simp [hform, h]
  let q : BadParameters E m := (x, j.removeNth p.1, fun i => c (j.succAbove i) / c j)
  have hrow : badRows D j q = p.1 := by
    refine funext fun i => j.succAboveCases ?_ (fun a => ?_) i
    · apply ContinuousLinearMap.ext
      intro z
      have hzero : ell (L z) = 0 := hker (LinearMap.mem_range_self _ z)
      rw [hform, Fin.sum_univ_succAbove _ j] at hzero
      have hd := congrArg (fun v : ℝ => v / c j) hzero
      simp only [add_div, Finset.sum_div, zero_div] at hd
      change (L z j * c j) / c j + _ = _ at hd
      rw [mul_div_cancel_right₀ _ hj] at hd
      simp only [L, ContinuousLinearMap.pi_apply, ContinuousLinearMap.add_apply] at hd
      simp only [badRows, Fin.insertNth_apply_same, q, Fin.removeNth,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.add_apply, smul_eq_mul]
      rw [show (∑ i : Fin m, c (j.succAbove i) / c j *
          ((D x (j.succAbove i)) z + (p.1 (j.succAbove i)) z)) =
          ∑ i : Fin m, (((D x (j.succAbove i)) z + (p.1 (j.succAbove i)) z) *
            c (j.succAbove i)) / c j by
        apply Finset.sum_congr rfl
        intro i _
        ring]
      linarith
    · simp [badRows, q, Fin.removeNth]
  apply mem_iUnion.2
  refine ⟨j, q, hx, ?_⟩
  refine Prod.ext hrow (funext fun i => ?_)
  change -g x i - badRows D j q i x = p.2 i
  rw [hrow]
  linarith [hz i]

theorem dense_affine_regular {s : Set E} (hs : IsOpen s)
    {g : E → Fin (m + 1) → ℝ} {D : E → Rows E (m + 1)}
    (hg : ContDiffOn ℝ 1 g s) (hD : ContDiffOn ℝ 1 D s) :
    Dense {p : AffineParameters E (m + 1) |
      ∀ x ∈ s, (∀ i, g x i + p.1 i x + p.2 i = 0) →
        Surjective (ContinuousLinearMap.pi (fun i => D x i + p.1 i))} := by
  classical
  let U := ⋃ j : Fin (m + 1), describeBadParameters g D j '' (Prod.fst ⁻¹' s)
  have hU : dimH U ≤ finrank ℝ (BadParameters E m) := by
    dsimp [U]
    rw [dimH_iUnion]
    exact iSup_le fun j => image_dimH_le (hs.preimage continuous_fst)
      (contDiffOn_describeBadParameters hg hD j)
  have hd : Dense Uᶜ := dense_compl_of_dimH_lt_finrank <|
    hU.trans_lt (Nat.cast_lt.2 dimension_badParameters_lt)
  apply hd.mono
  intro p hp x hx hz
  by_contra hn
  exact hp (badParameter_mem_image hx hz hn)

theorem dense_affine_perturbations_regular_at_zeros {s : Set E} (hs : IsOpen s)
    {g : E → Fin (m + 1) → ℝ} (hg : ContDiffOn ℝ 2 g s) :
    Dense {p : AffineParameters E (m + 1) |
      ∀ x ∈ s, (∀ i, g x i + p.1 i x + p.2 i = 0) →
        Surjective (fderiv ℝ (fun z i => g z i + p.1 i z + p.2 i) x)} := by
  let D : E → Rows E (m + 1) := fun x i => fderiv ℝ (fun z => g z i) x
  have hgi (i : Fin (m + 1)) : ContDiffOn ℝ 2 (fun z => g z i) s := contDiffOn_pi.1 hg i
  have hD : ContDiffOn ℝ 1 D s :=
    contDiffOn_pi.2 fun i => (hgi i).fderiv_of_isOpen hs (by norm_num)
  apply (dense_affine_regular hs (hg.of_le (by norm_num)) hD).mono
  intro p hp x hx hz
  have hderiv : HasFDerivAt (fun z i => g z i + p.1 i z + p.2 i)
      (ContinuousLinearMap.pi (fun i => D x i + p.1 i)) x := by
    apply hasFDerivAt_pi'.2
    intro i
    have h := (hgi i x hx).contDiffAt (hs.mem_nhds hx)
    exact ((h.differentiableAt (by norm_num)).hasFDerivAt.add (p.1 i).hasFDerivAt).add_const _
  rw [hderiv.fderiv]
  exact hp x hx hz

end ImmersionPerturbation

namespace ImmersionPerturbation

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace G N]
variable {f : M → N} {x y : M}


theorem mfderiv_injective_of_immersionAt [IsManifold (𝓘(ℝ, E)) ∞ M] [IsManifold (𝓘(ℝ, G)) ∞ N]
    (hf : IsImmersionAt (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ f x) : Injective (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) f x) := by
  let h := hf.isImmersionAtOfComplement_complement
  let c := h.domChart
  let d := h.codChart
  have hx : x ∈ c.source := h.mem_domChart_source
  have hy : f x ∈ d.source := h.mem_codChart_source
  let A : E →L[ℝ] G := h.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E hf.complement)
  have hA : Injective A := fun a b hab =>
    congrArg Prod.fst (h.equiv.injective hab)
  have heq : (d ∘ f) =ᶠ[𝓝 x] (A ∘ c) := by
    filter_upwards [c.open_source.mem_nhds hx] with p hp
    have hp' : c p ∈ (c.extend (𝓘(ℝ, E))).target := (c.extend (𝓘(ℝ, E))).map_source (by simpa only [OpenPartialHomeomorph.extend_source] using hp)
    have hw := h.writtenInCharts hp'
    change d (f (c.symm (c p))) = h.equiv (c p, 0) at hw
    change d (f p) = h.equiv (c p, 0)
    rwa [c.left_inv hp] at hw
  have hc : c.MDifferentiable (𝓘(ℝ, E)) (𝓘(ℝ, E)) := by
    refine ⟨?_, ?_⟩
    · exact (contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mdifferentiableOn (by simp)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mdifferentiableOn
        (by simp)
  have hd : MDifferentiableAt (𝓘(ℝ, G)) (𝓘(ℝ, G)) d (f x) :=
    (contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas hy).mdifferentiableAt (by simp)
  have hf' := hf.contMDiffAt.mdifferentiableAt (by simp)
  have h1 := heq.mfderiv_eq (I := (𝓘(ℝ, E))) (I' := (𝓘(ℝ, G)))
  rw [mfderiv_comp x hd hf', mfderiv_comp x A.differentiableAt.mdifferentiableAt
    (hc.mdifferentiableAt hx), A.mfderiv_eq] at h1
  have hAc : Injective (A.comp (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) c x)) := hA.comp (hc.mfderiv_injective hx)
  have hDA : Injective ((mfderiv (𝓘(ℝ, G)) (𝓘(ℝ, G)) d (f x)).comp (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) f x)) := by
    change (mfderiv (𝓘(ℝ, G)) (𝓘(ℝ, G)) d (f x)).comp (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) f x) =
      A.comp (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) c x) at h1
    exact Eq.mpr (congrArg (fun L : E →L[ℝ] G => Injective L) h1) hAc
  exact fun a b hab => hDA (congrArg (mfderiv (𝓘(ℝ, G)) (𝓘(ℝ, G)) d (f x)) hab)

theorem range_sup_eq_top_iff_surjective_sub {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (A : E →L[ℝ] G) (B : E' →L[ℝ] G) :
    A.range ⊔ B.range = ⊤ ↔ Surjective (A.coprod (-B)) := by
  change _ ↔ Surjective ((A.coprod (-B)).toLinearMap)
  rw [← LinearMap.range_eq_top, ContinuousLinearMap.coe_coprod, LinearMap.range_coprod]
  simp

theorem fderiv_writtenInCharts [IsManifold (𝓘(ℝ, E)) ∞ M] [IsManifold (𝓘(ℝ, G)) ∞ N]
    (hf : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ f x)
    {c : OpenPartialHomeomorph M E} {d : OpenPartialHomeomorph N G}
    (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M) (hd : d ∈ IsManifold.maximalAtlas (𝓘(ℝ, G)) ∞ N)
    (hx : x ∈ c.source) (hy : f x ∈ d.source) :
    fderiv ℝ (d ∘ f ∘ c.symm) (c x) =
      (mfderiv (𝓘(ℝ, G)) (𝓘(ℝ, G)) d (f x)).comp
        ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) f x).comp (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) c.symm (c x))) := by
  have hs := (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hx)).mdifferentiableAt (by simp)
  have hf' := hf.mdifferentiableAt (by simp)
  have hd' := (contMDiffAt_of_mem_maximalAtlas hd hy).mdifferentiableAt (by simp)
  have hf'' : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, G)) f (c.symm (c x)) := by simpa only [c.left_inv hx] using hf'
  have hd'' : MDifferentiableAt (𝓘(ℝ, G)) (𝓘(ℝ, G)) d ((f ∘ c.symm) (c x)) := by
    simpa only [comp_apply, c.left_inv hx] using hd'
  rw [← mfderiv_eq_fderiv, mfderiv_comp _ hd'' (hf''.comp _ hs), mfderiv_comp _ hf'' hs]
  change (mfderiv (𝓘(ℝ, G)) (𝓘(ℝ, G)) d (f (c.symm (c x)))).comp
    ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) f (c.symm (c x))).comp (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) c.symm (c x))) = _
  rw [c.left_inv hx]

theorem transverse_of_model_dimension {n k : ℕ} (hk : k = 0) {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (n + k))) N]
    [IsManifold (𝓡 (n + k)) ∞ N]
    {f : M → N} (hf : Manifold.IsImmersion (𝓡 n) (𝓡 (n + k)) ∞ f) :
    OMA.S_mo_368337.HasTransverseSelfIntersections (n := n) (k := k) f := by
  intro x y _ _
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + k)) :=
    (mfderiv (𝓡 n) (𝓡 (n + k)) f x).toLinearMap
  have hi : Injective L := mfderiv_injective_of_immersionAt (hf.isImmersionAt x)
  have hs : Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      change finrank ℝ (EuclideanSpace ℝ (Fin n)) =
        finrank ℝ (EuclideanSpace ℝ (Fin (n + k)))
      simp [finrank_euclideanSpace_fin, hk])).mp hi
  change L.range ⊔ _ = ⊤
  apply top_unique
  exact (LinearMap.range_eq_top.2 hs).symm.le.trans le_sup_left

end ImmersionPerturbation

namespace ImmersionPerturbation

section LocalGeometry

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

theorem local_smooth_inverse {f : E → G} {s : Set E} {x : E}
    (hs : IsOpen s) (hx : x ∈ s) (hf : ContDiffOn ℝ ∞ f s)
    (A : E ≃L[ℝ] G) (hA : HasFDerivAt f (A : E →L[ℝ] G) x) :
    ∃ e : OpenPartialHomeomorph E G,
      x ∈ e.source ∧ e.source ⊆ s ∧ (e : E → G) = f ∧
        ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let f' : E → E →L[ℝ] G := fderiv ℝ f
  let transport : (E →L[ℝ] G) →L[ℝ] E →L[ℝ] E :=
    ContinuousLinearMap.compL ℝ E G E A.symm
  let T := s ∩ (transport ∘ f') ⁻¹' {L | IsUnit L}
  have hc : ContinuousOn (transport ∘ f') s :=
    transport.continuous.comp_continuousOn (hf.fderiv_of_isOpen hs (m := 0) (by simp)).continuousOn
  have hT : IsOpen T := hc.isOpen_inter_preimage hs Units.isOpen
  have hxT : x ∈ T := by
    refine ⟨hx, ?_⟩
    change IsUnit (A.symm.toContinuousLinearMap.comp (fderiv ℝ f x))
    rw [hA.fderiv]
    have h : A.symm.toContinuousLinearMap.comp (A : E →L[ℝ] G) = 1 := by
      ext z
      exact A.symm_apply_apply z
    rw [h]
    exact isUnit_one
  have hfx := (hf x hx).contDiffAt (hs.mem_nhds hx)
  let e₀ := hfx.toOpenPartialHomeomorph f hA (by simp)
  let e := e₀.restrOpen T hT
  have he : (e : E → G) = f := rfl
  have heT : e.source ⊆ T := inter_subset_right
  refine ⟨e, ⟨hfx.mem_toOpenPartialHomeomorph_source hA (by simp), hxT⟩, heT.trans inter_subset_left,
    he, he ▸ hf.mono (heT.trans inter_subset_left), ?_⟩
  intro y hy
  have hz := heT (e.map_target hy)
  have hd : DifferentiableAt ℝ f (e.symm y) :=
    ((hf _ hz.1).contDiffAt (hs.mem_nhds hz.1)).differentiableAt (by simp)
  have hbij₀ : Bijective (A.symm.toContinuousLinearMap.comp (fderiv ℝ f (e.symm y))) :=
    ContinuousLinearMap.isUnit_iff_bijective.1 hz.2
  have hbij : Bijective (fderiv ℝ f (e.symm y)) := by
    refine ⟨fun u v huv => hbij₀.injective (congrArg A.symm huv), ?_⟩
    intro v
    obtain ⟨u, hu⟩ := hbij₀.surjective (A.symm v)
    exact ⟨u, A.symm.injective hu⟩
  let B := ContinuousLinearEquiv.ofBijective (fderiv ℝ f (e.symm y))
    (LinearMap.ker_eq_bot.2 hbij.injective) (LinearMap.range_eq_top.2 hbij.surjective)
  have hB : HasFDerivAt e (B : E →L[ℝ] G) (e.symm y) := by
    rw [he, ContinuousLinearEquiv.coe_ofBijective]
    exact hd.hasFDerivAt
  have hd' : ContDiffAt ℝ ∞ e (e.symm y) :=
    he ▸ ((hf _ hz.1).contDiffAt (hs.mem_nhds hz.1))
  exact (e.contDiffAt_symm hy hB hd').contDiffWithinAt

theorem local_regular_fiber_dimH {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → G} {s : Set E} {x : E}
    (hs : IsOpen s) (hx : x ∈ s) (hf : ContDiffOn ℝ ∞ f s)
    (hL : Surjective (fderiv ℝ f x)) (P : E →L[ℝ] V) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      dimH (P '' (U ∩ f ⁻¹' {f x})) ≤ (finrank ℝ E - finrank ℝ G : ℕ) := by
  let L := fderiv ℝ f x
  let K := L.ker
  have htop : L.range = ⊤ := LinearMap.range_eq_top.2 hL
  obtain ⟨B, hB⟩ := L.exists_rightInverse_of_surjective htop
  have hb (z : G) : L (B z) = z :=
    congrArg (fun T : G →L[ℝ] G => T z) hB
  let R : E →L[ℝ] K := (1 - B.comp L).codRestrict K (fun z => by
    change L (z - B (L z)) = 0
    rw [map_sub, hb, sub_self])
  have hR (z : E) : (R z : E) = z - B (L z) := rfl
  let T := R.prod L
  have hinv (z : E) : (R z : E) + B (L z) = z := by rw [hR, sub_add_cancel]
  have hT : Bijective T := by
    constructor
    · intro a b h
      have hr : R a = R b := congrArg Prod.fst h
      have hl : L a = L b := congrArg Prod.snd h
      rw [← hinv a, ← hinv b, hr, hl]
    · rintro ⟨a, b⟩
      have ha : L (a : E) = 0 := a.property
      refine ⟨(a : E) + B b, Prod.ext (Subtype.ext ?_) ?_⟩
      · change (R ((a : E) + B b) : E) = a
        rw [hR, map_add L, ha, zero_add, hb, add_sub_cancel_right]
      · change L ((a : E) + B b) = b
        rw [map_add L, ha, zero_add, hb]
  let A := ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.2 hT.injective) (LinearMap.range_eq_top.2 hT.surjective)
  let F : E → K × G := fun z => (R z, f z)
  have hF : ContDiffOn ℝ ∞ F s := R.contDiff.contDiffOn.prodMk hf
  have hF' : HasFDerivAt F (A : E →L[ℝ] K × G) x := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact R.hasFDerivAt.prodMk
      (((hf x hx).contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨e, hxe, hes, he, hesm, hinvsm⟩ := local_smooth_inverse hs hx hF A hF'
  let v : K → K × G := fun a => (a, f x)
  let D : Set K := v ⁻¹' e.target
  have hv : ContDiff ℝ ∞ v := contDiff_id.prodMk contDiff_const
  have hD : IsOpen D := e.open_target.preimage hv.continuous
  let q : K → V := P ∘ e.symm ∘ v
  have hq : ContDiffOn ℝ ∞ q D :=
    P.contDiff.comp_contDiffOn (hinvsm.comp hv.contDiffOn (fun _ h => h))
  have hsub : P '' (e.source ∩ f ⁻¹' {f x}) ⊆ q '' D := by
    rintro _ ⟨z, ⟨hz, hfz⟩, rfl⟩
    have hfz' : f z = f x := hfz
    have hval : v (R z) = e z := by
      rw [he]
      exact Prod.ext rfl hfz'.symm
    have hmem : R z ∈ D := by
      change v (R z) ∈ e.target
      rw [hval]
      exact e.map_source hz
    exact ⟨R z, hmem, by simp [q, hval, e.left_inv hz]⟩
  refine ⟨e.source, e.open_source, hxe, (dimH_mono hsub).trans ?_⟩
  have hdim : finrank ℝ G + finrank ℝ K = finrank ℝ E := by
    have h := L.toLinearMap.finrank_range_add_finrank_ker
    change L.toLinearMap.range = ⊤ at htop
    rw [htop, finrank_top] at h
    exact h
  rw [show finrank ℝ E - finrank ℝ G = finrank ℝ K by omega]
  exact image_dimH_le hD (hq.of_le (by simp))

theorem projected_regular_fiber_dimH {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → G} {s : Set E} {y : G} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (hregular : ∀ x ∈ s, f x = y → Surjective (fderiv ℝ f x)) (P : E →L[ℝ] V) :
    dimH (P '' (s ∩ f ⁻¹' {y})) ≤ (finrank ℝ E - finrank ℝ G : ℕ) := by
  let S := s ∩ f ⁻¹' {y}
  have hlocal (x : S) : ∃ U : Set E, IsOpen U ∧ (x : E) ∈ U ∧
      dimH (P '' (U ∩ f ⁻¹' {y})) ≤ (finrank ℝ E - finrank ℝ G : ℕ) := by
    have hx : f x = y := x.2.2
    rw [← hx]
    exact local_regular_fiber_dimH hs x.2.1 hf (hregular x x.2.1 hx) P
  choose U hU hm hd using hlocal
  obtain ⟨I, hI, hcover⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover U hU
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hm _⟩)
  haveI : Countable I := hI.to_subtype
  have hsub : P '' S ⊆ ⋃ i : I, P '' (U i ∩ f ⁻¹' {y}) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx⟩ := mem_iUnion.1 (hcover hz)
    obtain ⟨hi, hu⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨⟨x, hi⟩, z, ⟨hu, hz.2⟩, rfl⟩
  refine (dimH_mono hsub).trans ?_
  rw [dimH_iUnion]
  exact iSup_le fun i => hd i

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace G N]
variable {f : M → N} {x y : M}


theorem immersionAtOfComplement_of_injective
    [IsManifold (𝓘(ℝ, E)) ∞ M] [IsManifold (𝓘(ℝ, G)) ∞ N]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (hdim : finrank ℝ E + finrank ℝ H = finrank ℝ G)
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ f) (hi : Injective (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) f x)) :
    IsImmersionAtOfComplement H (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ f x := by
  let c := chartAt E x
  let d := chartAt G (f x)
  have hc := IsManifold.chart_mem_maximalAtlas (I := (𝓘(ℝ, E))) (n := ∞) x
  have hd := IsManifold.chart_mem_maximalAtlas (I := (𝓘(ℝ, G))) (n := ∞) (f x)
  have hx : x ∈ c.source := mem_chart_source _ _
  have hy : f x ∈ d.source := mem_chart_source _ _
  have hDc : c.MDifferentiable (𝓘(ℝ, E)) (𝓘(ℝ, E)) := by
    refine ⟨(contMDiffOn_of_mem_maximalAtlas hc).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hc).mdifferentiableOn (by simp)⟩
  have hDd : d.MDifferentiable (𝓘(ℝ, G)) (𝓘(ℝ, G)) := by
    refine ⟨(contMDiffOn_of_mem_maximalAtlas hd).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hd).mdifferentiableOn (by simp)⟩
  let g : E → G := d ∘ f ∘ c.symm
  let S := c.target ∩ (f ∘ c.symm) ⁻¹' d.source
  have hS : IsOpen S :=
    ((hf.continuous.comp_continuousOn c.continuousOn_symm)).isOpen_inter_preimage c.open_target d.open_source
  have hxS : c x ∈ S := ⟨c.map_source hx, by simpa only [mem_preimage, comp_apply, c.left_inv hx] using hy⟩
  have hg : ContDiffOn ℝ ∞ g S := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_of_mem_maximalAtlas hd).comp
      (hf.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono inter_subset_left))
      inter_subset_right
  let L : E →L[ℝ] G := fderiv ℝ g (c x)
  have hL : Injective L := by
    change Injective (fderiv ℝ (d ∘ f ∘ c.symm) (c x))
    rw [fderiv_writtenInCharts hf.contMDiffAt hc hd hx hy]
    exact (hDd.mfderiv_injective hy).comp (hi.comp (hDc.symm.mfderiv_injective (c.map_source hx)))
  obtain ⟨K, hK⟩ := L.range.exists_isCompl
  have hKdim : finrank ℝ H = finrank ℝ K := by
    have h := Submodule.finrank_add_eq_of_isCompl hK
    rw [LinearMap.finrank_range_of_inj hL] at h
    omega
  let B : (E × H) ≃L[ℝ] (E × K) :=
    (ContinuousLinearEquiv.refl ℝ E).prodCongr (ContinuousLinearEquiv.ofFinrankEq hKdim)
  let A : (E × K) ≃L[ℝ] G := L.coprodSubtypeLEquivOfIsCompl hK (LinearMap.ker_eq_bot.2 hL)
  have hA (q : E × K) : A q = L q.1 + (q.2 : G) := by
    simp [A, ContinuousLinearMap.coprodSubtypeLEquivOfIsCompl]
  let Q : E × K → G := fun q => g q.1 + (q.2 : G)
  have hQ : ContDiffOn ℝ ∞ Q (Prod.fst ⁻¹' S) :=
    (hg.comp contDiff_fst.contDiffOn (fun _ h => h)).add
      (K.subtypeL.contDiff.comp contDiff_snd).contDiffOn
  have hDQ : HasFDerivAt Q (A : (E × K) →L[ℝ] G) (c x, 0) := by
    have hdg : HasFDerivAt g L (c x) :=
      (((hg _ hxS).contDiffAt (hS.mem_nhds hxS)).differentiableAt (by simp)).hasFDerivAt
    have hh := (hdg.comp (c x, (0 : K)) hasFDerivAt_fst).add
      (K.subtypeL.hasFDerivAt.comp (c x, (0 : K)) hasFDerivAt_snd)
    have heq : (A : (E × K) →L[ℝ] G) =
        L.comp (ContinuousLinearMap.fst ℝ E K) + K.subtypeL.comp (ContinuousLinearMap.snd ℝ E K) := by
      exact ContinuousLinearMap.ext hA
    rw [heq]
    exact hh
  obtain ⟨e, he0, heS, heQ, hef, hei⟩ :=
    local_smooth_inverse (hS.preimage continuous_fst)
      (show (c x, (0 : K)) ∈ Prod.fst ⁻¹' S from hxS) hQ A hDQ
  let b := d.trans (e.symm.trans A.toHomeomorph.toOpenPartialHomeomorph)
  have hb_source : b.source = d.source ∩ d ⁻¹' e.target := by
    simp [b, OpenPartialHomeomorph.trans_source]
  have hfb : f x ∈ b.source := by
    rw [hb_source]
    refine ⟨hy, ?_⟩
    have hval : e (c x, 0) = d (f x) := by
      rw [heQ]
      simp [Q, g, c.left_inv hx]
    change d (f x) ∈ e.target
    rw [← hval]
    exact e.map_source he0
  have hb : b ∈ IsManifold.maximalAtlas (𝓘(ℝ, G)) ∞ N := by
    apply (IsManifold.mem_maximalAtlas_iff_contMDiffOn b).2
    constructor
    · have hde : ContMDiffOn (𝓘(ℝ, G)) (𝓘(ℝ, E × K)) ∞ (e.symm ∘ d) b.source :=
        ((contMDiffOn_iff_contDiffOn).2 hei).comp
          ((contMDiffOn_of_mem_maximalAtlas hd).mono (hb_source ▸ inter_subset_left))
          (hb_source ▸ inter_subset_right)
      exact A.contDiff.contMDiff.comp_contMDiffOn hde
    · have hba : MapsTo A.symm b.target e.source := by
        intro z hz
        have hez : z ∈ (e.symm.trans A.toHomeomorph.toOpenPartialHomeomorph).target := hz.1
        exact hez.2
      have hbe : MapsTo (e ∘ A.symm) b.target d.target := fun z hz => hz.2
      have he' : ContMDiffOn (𝓘(ℝ, G)) (𝓘(ℝ, E × K)) ∞ A.symm b.target :=
        A.symm.contDiff.contMDiff.contMDiffOn
      exact (contMDiffOn_symm_of_mem_maximalAtlas hd).comp
        (((contMDiffOn_iff_contDiffOn).2 hef).comp he' hba) hbe
  let V := c.source ∩ (fun z => (c z, (0 : K))) ⁻¹' e.source
  have hV : IsOpen V :=
    (c.continuousOn.prodMk continuousOn_const).isOpen_inter_preimage c.open_source e.open_source
  let c' := c.restrOpen V hV
  have hx' : x ∈ c'.source := ⟨hx, hx, he0⟩
  have hc' : c' ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M := by
    apply (IsManifold.mem_maximalAtlas_iff_contMDiffOn c').2
    exact ⟨(contMDiffOn_of_mem_maximalAtlas hc).mono inter_subset_left,
      (contMDiffOn_symm_of_mem_maximalAtlas hc).mono inter_subset_left⟩
  have hform {z : M} (hz : z ∈ c'.source) : (c z, (0 : K)) ∈ e.source ∧
      e (c z, 0) = d (f z) := by
    exact ⟨hz.2.2, by rw [heQ]; simp [Q, g, c.left_inv hz.1]⟩
  refine IsImmersionAtOfComplement.mk_of_charts (B.trans A) c' b hx' hfb hc' hb ?_ ?_
  · intro z hz
    rw [hb_source]
    have hz' := hform hz
    have hzS : c z ∈ S := heS hz'.1
    refine ⟨by simpa only [mem_preimage, comp_apply, c.left_inv hz.1] using hzS.2, ?_⟩
    change d (f z) ∈ e.target
    rw [← hz'.2]
    exact e.map_source hz'.1
  · intro w hw
    have hw' : w ∈ c'.target := by simpa [OpenPartialHomeomorph.extend] using hw
    let z := c'.symm w
    have hz : z ∈ c'.source := c'.map_target hw'
    have hcz : c z = w := c'.right_inv hw'
    have hz' := hform hz
    change A (e.symm (d (f z))) = A (B (w, 0))
    rw [← hz'.2, e.left_inv hz'.1, hcz]
    simp [B]


end LocalGeometry

section ParameterFamilies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable {m : ℕ}

def incidenceAt (j : Fin (m + 1)) (w : Fin m → ℝ) :
    AffineParameters E (m + 1) →L[ℝ] ((Fin (m + 1) → ℝ) × (E →L[ℝ] ℝ)) := by
  let R : AffineParameters E (m + 1) →L[ℝ] Rows E (m + 1) := ContinuousLinearMap.fst _ _ _
  let row (i : Fin (m + 1)) : AffineParameters E (m + 1) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.proj i).comp R
  exact (ContinuousLinearMap.snd _ _ _).prod (row j + ∑ i, w i • row (j.succAbove i))

theorem incidenceAt_apply (j : Fin (m + 1)) (w : Fin m → ℝ)
    (a : AffineParameters E (m + 1)) :
    incidenceAt j w a = (a.2, a.1 j + ∑ i, w i • a.1 (j.succAbove i)) := by
  simp [incidenceAt, ContinuousLinearMap.sum_apply]

theorem incidenceAt_surjective (j : Fin (m + 1)) (w : Fin m → ℝ) :
    Surjective (incidenceAt (E := E) j w) := by
  intro q
  refine ⟨(j.insertNth q.2 0, q.1), ?_⟩
  rw [incidenceAt_apply]
  simp

theorem bad_jet_family_dimH {S : Set (E × P)} (hS : IsOpen S)
    {J : E × P → AffineParameters E (m + 1)} (hJ : ContDiffOn ℝ ∞ J S)
    (hparam : ∀ q ∈ S, Surjective (fderiv ℝ (fun p => J (q.1, p)) q.2)) :
    dimH {p : P | ∃ x, (x, p) ∈ S ∧ (J (x, p)).2 = 0 ∧
      ¬ Surjective (ContinuousLinearMap.pi (J (x, p)).1)} ≤
        (finrank ℝ P - 1 : ℕ) := by
  classical
  let W := Fin m → ℝ
  let T := (Prod.fst : (E × P) × W → E × P) ⁻¹' S
  have hT : IsOpen T := hS.preimage continuous_fst
  let H (j : Fin (m + 1)) (z : (E × P) × W) := incidenceAt j z.2 (J z.1)
  have hH (j : Fin (m + 1)) : ContDiffOn ℝ ∞ (H j) T := by
    have hJ' := hJ.comp contDiff_fst.contDiffOn (s := T) (fun _ h => h)
    have hEq (z) : H j z = ((J z.1).2,
        (J z.1).1 j + ∑ i, z.2 i • (J z.1).1 (j.succAbove i)) :=
      incidenceAt_apply _ _ _
    rw [show H j = (fun z : (E × P) × W => ((J z.1).2,
        (J z.1).1 j + ∑ i, z.2 i • (J z.1).1 (j.succAbove i))) from funext hEq]
    have hr (i : Fin (m + 1)) : ContDiffOn ℝ ∞ (fun z : (E × P) × W => (J z.1).1 i) T :=
      contDiffOn_pi.1 hJ'.fst i
    have hw (i : Fin m) : ContDiffOn ℝ ∞ (fun z : (E × P) × W => z.2 i) T := by
      fun_prop
    exact hJ'.snd.prodMk ((hr j).add (ContDiffOn.sum fun i _ =>
      (hw i).smul (hr (j.succAbove i))))
  have hreg (j : Fin (m + 1)) (z : (E × P) × W) (hz : z ∈ T) :
      Surjective (fderiv ℝ (H j) z) := by
    let a : P → (E × P) × W := fun p => ((z.1.1, p), z.2)
    have ha : ContDiff ℝ ∞ a := by fun_prop
    have hdz : DifferentiableAt ℝ (H j) z :=
      (((hH j z hz).contDiffAt (hT.mem_nhds hz)).differentiableAt (by simp))
    have hD := hdz.hasFDerivAt.comp z.1.2 (ha.differentiable (by simp) z.1.2).hasFDerivAt
    have hJz : DifferentiableAt ℝ (fun p => J (z.1.1, p)) z.1.2 := by
      have hd := ((hJ _ hz).contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)
      exact hd.comp z.1.2 (by fun_prop)
    have hD' := (incidenceAt j z.2).hasFDerivAt.comp z.1.2 hJz.hasFDerivAt
    have hEQ : fderiv ℝ (H j ∘ a) z.1.2 =
        (incidenceAt (E := E) j z.2).comp (fderiv ℝ (fun p => J (z.1.1, p)) z.1.2) :=
      hD'.fderiv
    rw [hD.fderiv] at hEQ
    have hSurj : Surjective ((fderiv ℝ (H j) z).comp (fderiv ℝ a z.1.2)) := by
      rw [hEQ]
      exact (incidenceAt_surjective j z.2).comp (hparam z.1 hz)
    exact fun b => let ⟨p, hp⟩ := hSurj b; ⟨fderiv ℝ a z.1.2 p, hp⟩
  let proj : ((E × P) × W) →L[ℝ] P :=
    (ContinuousLinearMap.snd ℝ E P).comp (ContinuousLinearMap.fst _ _ _)
  let B := ⋃ j : Fin (m + 1), proj '' (T ∩ H j ⁻¹' {0})
  have hdim : (finrank ℝ ((E × P) × W) -
      finrank ℝ ((Fin (m + 1) → ℝ) × (E →L[ℝ] ℝ)) : ℕ) = finrank ℝ P - 1 := by
    have hE : finrank ℝ (E →L[ℝ] ℝ) = finrank ℝ E :=
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq.symm.trans
        Subspace.dual_finrank_eq
    simp only [Module.finrank_prod, W, Module.finrank_pi, Fintype.card_fin, hE]
    omega
  have hB : dimH B ≤ (finrank ℝ P - 1 : ℕ) := by
    dsimp [B]
    rw [dimH_iUnion]
    exact iSup_le fun j => hdim ▸ projected_regular_fiber_dimH hT (hH j)
      (fun z hz _ => hreg j z hz) proj
  refine (dimH_mono ?_).trans hB
  rintro p ⟨x, hx, hz, hn⟩
  let L := ContinuousLinearMap.pi (J (x, p)).1
  have hL : L.range < ⊤ := lt_top_iff_ne_top.2 (fun h => hn (LinearMap.range_eq_top.1 h))
  obtain ⟨ell, hell, hker⟩ := L.range.exists_le_ker_of_lt_top hL
  let basis := Pi.basisFun ℝ (Fin (m + 1))
  let c : Fin (m + 1) → ℝ := fun i => ell (basis i)
  have hform (y : Fin (m + 1) → ℝ) : ell y = ∑ i, y i * c i := by
    conv_lhs => rw [← basis.sum_repr y]
    simp [basis, c, smul_eq_mul]
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra! h
    apply hell
    ext y
    simp [hform, h]
  let w : W := fun i => c (j.succAbove i) / c j
  refine mem_iUnion.2 ⟨j, ((x, p), w), ⟨hx, ?_⟩, rfl⟩
  change H j ((x, p), w) = 0
  simp only [H, incidenceAt_apply, Prod.mk_eq_zero, hz, true_and]
  apply ContinuousLinearMap.ext
  intro u
  have hzero : ell (L u) = 0 := hker (LinearMap.mem_range_self _ u)
  rw [hform, Fin.sum_univ_succAbove _ j] at hzero
  have hd := congrArg (fun v : ℝ => v / c j) hzero
  simp only [add_div, Finset.sum_div, zero_div] at hd
  change (L u j * c j) / c j + _ = _ at hd
  rw [mul_div_cancel_right₀ _ hj] at hd
  simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, L, w, smul_eq_mul,
    ContinuousLinearMap.pi_apply,
    mul_div_assoc, mul_comm] using hd

end ParameterFamilies

end ImmersionPerturbation

namespace ImmersionPerturbation

theorem immersion_of_injective_mfderiv {n k : ℕ} {M : Type u} {N : Type v}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (n + k))) N]
    [IsManifold (𝓡 (n + k)) ∞ N]
    {f : M → N} (hf : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ f)
    (hi : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) f x)) :
    Manifold.IsImmersion (𝓡 n) (𝓡 (n + k)) ∞ f := by
  have h : IsImmersionOfComplement (EuclideanSpace ℝ (Fin k)) (𝓡 n) (𝓡 (n + k)) ∞ f :=
    fun x => immersionAtOfComplement_of_injective (by simp [finrank_euclideanSpace_fin]) hf (hi x)
  exact h.isImmersion

section CompactConditions

theorem isOpen_surjective_linear_map {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] :
    IsOpen {L : E →L[ℝ] G | Surjective L} := by
  rw [isOpen_iff_eventually]
  intro L hL
  obtain ⟨B, hB⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hL)
  let R : (E →L[ℝ] G) →L[ℝ] (G →L[ℝ] G) :=
    (ContinuousLinearMap.compL ℝ G E G).flip B
  have hRL : IsUnit (R L) := by
    change IsUnit (L.comp B)
    rw [hB]
    exact isUnit_one
  filter_upwards [(Units.isOpen.preimage R.continuous).mem_nhds hRL] with A hA
  have hsurj := (ContinuousLinearMap.isUnit_iff_bijective.1 hA).surjective
  exact fun g => let ⟨u, hu⟩ := hsurj g; ⟨B u, hu⟩

theorem isOpen_forall_of_compact {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
    [CompactSpace X] {R : X × P → Prop} (hR : IsOpen {q | R q}) :
    IsOpen {p : P | ∀ x : X, R (x, p)} := by
  have hc : IsClosed (Prod.snd '' {q : X × P | ¬ R q}) :=
    isClosedMap_snd_of_compactSpace _ hR.isClosed_compl
  convert hc.isOpen_compl using 1
  ext p
  change (∀ x, R (x, p)) ↔ ¬ ∃ q : X × P, ¬ R q ∧ q.2 = p
  simp

theorem isOpen_regular_zeros_on_compact {X P E G : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G]
    {g : X × P → G} {D : X × P → E →L[ℝ] G}
    (hg : Continuous g) (hD : Continuous D) :
    IsOpen {p : P | ∀ x : X, g (x, p) = 0 → Surjective (D (x, p))} := by
  apply isOpen_forall_of_compact (R := fun q => g q = 0 → Surjective (D q))
  simp_rw [imp_iff_not_or]
  exact (isOpen_ne_fun hg continuous_const).union (isOpen_surjective_linear_map.preimage hD)

end CompactConditions

section PatchComposition

variable {X Y : Type*} {P : ℕ → Type*}

def patchFold (updates : ∀ i, X → P i → Y → Y) (x : X) (p : ∀ i, P i) (y : Y) :
    ℕ → Y
  | 0 => y
  | i + 1 => updates i x (p i) (patchFold updates x p y i)

theorem patchFold_eq_of_bound {n m : ℕ} (hnm : n ≤ m)
    {updates : ∀ i, X → P i → Y → Y} {x : X} {p : ∀ i, P i}
    (h : ∀ i ≥ n, ∀ y, updates i x (p i) y = y) (y : Y) :
    patchFold updates x p y m = patchFold updates x p y n := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [patchFold, h m hm, ih]

variable [TopologicalSpace X] {S : ℕ → Set X}

theorem exists_patch_bound (hS : LocallyFinite S) (x : X) :
    ∃ n : ℕ, ∀ i ≥ n, x ∉ S i := by
  obtain ⟨b, hb⟩ := (hS.point_finite x).bddAbove
  exact ⟨b + 1, fun i hi hx => by have := hb hx; omega⟩

noncomputable def stablePatchFold (hS : LocallyFinite S)
    (updates : ∀ i, X → P i → Y → Y) (x : X) (p : ∀ i, P i) (y : Y) : Y :=
  letI := Classical.propDecidable
  patchFold updates x p y (Nat.find (exists_patch_bound hS x))

theorem stablePatchFold_eq_of_bound (hS : LocallyFinite S)
    {updates : ∀ i, X → P i → Y → Y}
    (h : ∀ i x, x ∉ S i → ∀ p y, updates i x p y = y)
    {x : X} {n : ℕ} (hn : ∀ i ≥ n, x ∉ S i) (p : ∀ i, P i) (y : Y) :
    stablePatchFold hS updates x p y = patchFold updates x p y n := by
  classical
  let k := Nat.find (exists_patch_bound hS x)
  have hk : ∀ i ≥ k, x ∉ S i := Nat.find_spec (exists_patch_bound hS x)
  have hn' := patchFold_eq_of_bound (le_max_left n k) (fun i hi y => h i x (hn i hi) (p i) y) y
  have hk' := patchFold_eq_of_bound (le_max_right n k) (fun i hi y => h i x (hk i hi) (p i) y) y
  exact hk'.symm.trans hn'

theorem exists_open_neighborhood_patch_bound (hS : LocallyFinite S)
    (hclosed : ∀ i, IsClosed (S i)) {K : Set X} (hK : IsCompact K) :
    ∃ n : ℕ, ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ ∀ x ∈ U, ∀ i ≥ n, x ∉ S i := by
  obtain ⟨b, hb⟩ := (hS.finite_nonempty_inter_compact hK).bddAbove
  let n := b + 1
  let I := {i : ℕ // n ≤ i}
  let U := (⋃ i : I, S i)ᶜ
  have htail : LocallyFinite (fun i : I => S i) := hS.comp_injective Subtype.val_injective
  refine ⟨n, U, (htail.isClosed_iUnion fun i => hclosed i).isOpen_compl, ?_, ?_⟩
  · intro x hx hx'
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
    have hd : (S i ∩ K).Nonempty := ⟨x, hi, hx⟩
    have hbi : (i : ℕ) ≤ b := hb hd
    have hni : b + 1 ≤ (i : ℕ) := i.property
    omega
  · intro x hx i hi hx'
    exact hx (mem_iUnion.2 ⟨⟨i, hi⟩, hx'⟩)

theorem exists_open_neighborhood_stablePatchFold_eq (hS : LocallyFinite S)
    (hclosed : ∀ i, IsClosed (S i)) {K : Set X} (hK : IsCompact K)
    {updates : ∀ i, X → P i → Y → Y}
    (h : ∀ i x, x ∉ S i → ∀ p y, updates i x p y = y) :
    ∃ n : ℕ, ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧
      ∀ x ∈ U, ∀ p y, stablePatchFold hS updates x p y = patchFold updates x p y n := by
  obtain ⟨n, U, hU, hKU, hfinite⟩ := exists_open_neighborhood_patch_bound hS hclosed hK
  exact ⟨n, U, hU, hKU, fun x hx => stablePatchFold_eq_of_bound hS h (hfinite x hx)⟩

end PatchComposition

end ImmersionPerturbation

namespace ImmersionPerturbation

section PairDerivatives

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace G N]
variable {f : M → N} {x y : M}

theorem tangent_range_transport {z w : N} (h : z = w)
    (B : E →L[ℝ] TangentSpace (𝓘(ℝ, G)) z) :
    (h ▸ B.range : Submodule ℝ (TangentSpace (𝓘(ℝ, G)) w)) = B.range := by
  subst w
  rfl

theorem surjective_sub_in_coordinates (A B : E →L[ℝ] G) (U V : E ≃L[ℝ] E)
    (W : G ≃L[ℝ] G) :
    Surjective (((W : G →L[ℝ] G).comp (A.comp (U : E →L[ℝ] E))).coprod
      (-((W : G →L[ℝ] G).comp (B.comp (V : E →L[ℝ] E))))) ↔
    Surjective (A.coprod (-B)) := by
  have heq : (fun z : E × E =>
      (((W : G →L[ℝ] G).comp (A.comp (U : E →L[ℝ] E))).coprod
        (-((W : G →L[ℝ] G).comp (B.comp (V : E →L[ℝ] E))))) z) =
      W ∘ (A.coprod (-B)) ∘ (U.prodCongr V) := by
    funext z
    simp [ContinuousLinearMap.coprod_apply, map_neg]
  change Surjective (fun z : E × E => _) ↔ _
  rw [heq]
  constructor
  · intro hs g
    obtain ⟨z, hz⟩ := hs (W g)
    exact ⟨(U.prodCongr V) z, W.injective hz⟩
  · intro hs
    exact W.surjective.comp (hs.comp (U.prodCongr V).surjective)

theorem transverse_pair_iff_surjective_chart_difference [IsManifold (𝓘(ℝ, E)) ∞ M] [IsManifold (𝓘(ℝ, G)) ∞ N]
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ f) (h : f x = f y)
    {c c' : OpenPartialHomeomorph M E} {d : OpenPartialHomeomorph N G}
    (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M) (hc' : c' ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas (𝓘(ℝ, G)) ∞ N)
    (hx : x ∈ c.source) (hy : y ∈ c'.source) (hz : f x ∈ d.source) :
    ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) f x).range ⊔ (h.symm ▸ (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) f y).range) = ⊤) ↔
      Surjective (fderiv ℝ (fun q : E × E => d (f (c.symm q.1)) - d (f (c'.symm q.2)))
        (c x, c' y)) := by
  have hzy : f y ∈ d.source := h ▸ hz
  have hsm {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M) :
      e.MDifferentiable (𝓘(ℝ, E)) (𝓘(ℝ, E)) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have hd' : d.MDifferentiable (𝓘(ℝ, G)) (𝓘(ℝ, G)) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hd).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hd).mdifferentiableOn (by simp)⟩
  let A : E →L[ℝ] G := mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) f x
  let B : E →L[ℝ] G := mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) f y
  let U : E ≃L[ℝ] E := (hsm hc).symm.mfderiv (c.map_source hx)
  let V : E ≃L[ℝ] E := (hsm hc').symm.mfderiv (c'.map_source hy)
  let W : G ≃L[ℝ] G := hd'.mfderiv hz
  have hA : fderiv ℝ (d ∘ f ∘ c.symm) (c x) = (W : G →L[ℝ] G).comp (A.comp (U : E →L[ℝ] E)) :=
    fderiv_writtenInCharts hf.contMDiffAt hc hd hx hz
  have hB : fderiv ℝ (d ∘ f ∘ c'.symm) (c' y) = (W : G →L[ℝ] G).comp (B.comp (V : E →L[ℝ] E)) := by
    rw [fderiv_writtenInCharts hf.contMDiffAt hc' hd hy hzy]
    change (mfderiv (𝓘(ℝ, G)) (𝓘(ℝ, G)) d (f y)).comp (B.comp (V : E →L[ℝ] E)) =
        (mfderiv (𝓘(ℝ, G)) (𝓘(ℝ, G)) d (f x)).comp (B.comp (V : E →L[ℝ] E))
    rw [h]
  have hdif {a : M} {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M)
      (ha : a ∈ e.source) (ha' : f a ∈ d.source) :
      DifferentiableAt ℝ (d ∘ f ∘ e.symm) (e a) := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    have h₁ := (hsm he).mdifferentiableAt_symm (e.map_source ha)
    have h₂ := hf.mdifferentiableAt (x := e.symm (e a)) (by simp)
    have h₃ : MDifferentiableAt (𝓘(ℝ, G)) (𝓘(ℝ, G)) d ((f ∘ e.symm) (e a)) :=
      hd'.mdifferentiableAt (by simpa only [comp_apply, e.left_inv ha] using ha')
    exact h₃.comp _ (h₂.comp _ h₁)
  have h₁ : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ E E) (c x, c' y) :=
    hasFDerivAt_fst
  have h₂ : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ E E) (c x, c' y) :=
    hasFDerivAt_snd
  have hdiff := ((hdif hc hx hz).hasFDerivAt.comp (c x, c' y) h₁).sub
    ((hdif hc' hy hzy).hasFDerivAt.comp (c x, c' y) h₂)
  have hF := hdiff.fderiv
  change fderiv ℝ (fun q : E × E => d (f (c.symm q.1)) - d (f (c'.symm q.2))) (c x, c' y) =
    (fderiv ℝ (d ∘ f ∘ c.symm) (c x)).comp (ContinuousLinearMap.fst ℝ E E) -
      (fderiv ℝ (d ∘ f ∘ c'.symm) (c' y)).comp (ContinuousLinearMap.snd ℝ E E) at hF
  rw [hA, hB] at hF
  have hcpr :
      ((W : G →L[ℝ] G).comp (A.comp (U : E →L[ℝ] E))).comp (ContinuousLinearMap.fst ℝ E E) -
      ((W : G →L[ℝ] G).comp (B.comp (V : E →L[ℝ] E))).comp (ContinuousLinearMap.snd ℝ E E) =
      ((W : G →L[ℝ] G).comp (A.comp (U : E →L[ℝ] E))).coprod
        (-((W : G →L[ℝ] G).comp (B.comp (V : E →L[ℝ] E)))) := by
    apply ContinuousLinearMap.ext
    intro q
    simp [ContinuousLinearMap.coprod_apply, sub_eq_add_neg]
  rw [hF, hcpr, surjective_sub_in_coordinates]
  change A.range ⊔ (h.symm ▸ B.range : Submodule ℝ (TangentSpace (𝓘(ℝ, G)) (f x))) = ⊤ ↔ _
  have htr : (h.symm ▸ B.range : Submodule ℝ (TangentSpace (𝓘(ℝ, G)) (f x))) = B.range :=
    tangent_range_transport h.symm B
  exact (congrArg (fun s : Submodule ℝ G => A.range ⊔ s = ⊤) htr).to_iff.trans
    (range_sup_eq_top_iff_surjective_sub A B)


end PairDerivatives

section CubicPerturbations

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev AffineData (E V : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] := V × (E →L[ℝ] V)

abbrev CubicData (E V : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  AffineData E V × ((E →L[ℝ] AffineData E V) × AffineData E V)

def affineEval (a : AffineData E V) (z : E) : V := a.2 z + a.1

def cubicEval (a : CubicData E V) (z : E) : V :=
  affineEval a.1 z + affineEval (a.2.1 z) z + ⟪z, z⟫ • affineEval a.2.2 z

theorem contDiff_cubicEval : ContDiff ℝ ∞ (fun q : CubicData E V × E => cubicEval q.1 q.2) := by
  let X := CubicData E V × E
  have hEval : ContDiff ℝ ∞ (fun p : AffineData E V × E => affineEval p.1 p.2) := by
    unfold affineEval
    fun_prop
  have m₁ : ContDiff ℝ ∞ (fun p : X => (p.1.1, p.2)) := by fun_prop
  have h₁ : ContDiff ℝ ∞ (fun p : X => affineEval p.1.1 p.2) := hEval.comp m₁
  have m₂ : ContDiff ℝ ∞ (fun p : X => ((p.1.2.1 p.2), p.2)) := by fun_prop
  have h₂ : ContDiff ℝ ∞ (fun p : X => affineEval (p.1.2.1 p.2) p.2) := hEval.comp m₂
  have m₃ : ContDiff ℝ ∞ (fun p : X => (p.1.2.2, p.2)) := by fun_prop
  have h₃ : ContDiff ℝ ∞ (fun p : X => affineEval p.1.2.2 p.2) := hEval.comp m₃
  have hi : ContDiff ℝ ∞ (fun p : X => ⟪p.2, p.2⟫) :=
    contDiff_snd.inner ℝ contDiff_snd
  exact (h₁.add h₂).add (hi.smul h₃)

theorem affineEval_smul (c : ℝ) (q : AffineData E V) (z : E) :
    affineEval (c • q) z = c • affineEval q z := by
  simp [affineEval, smul_add]

theorem cubicEval_exists_firstJets {x y : E} (hxy : x ≠ y) (b : V) (D : E →L[ℝ] V) :
    ∃ q : CubicData E V, cubicEval q x = b ∧ HasFDerivAt (cubicEval q) D x ∧
      cubicEval q y = 0 ∧ HasFDerivAt (cubicEval q) (0 : E →L[ℝ] V) y := by
  let f : E → ℝ := fun z => ⟪z - y, z - y⟫
  have hd : Differentiable ℝ (fun z : E => z - y) := by fun_prop
  have hf : Differentiable ℝ f := hd.inner ℝ hd
  have hfx : f x ≠ 0 := by
    change ⟪x - y, x - y⟫ ≠ 0
    simpa using sub_ne_zero.2 hxy
  let C := fderiv ℝ f x
  let v := (f x)⁻¹ • b
  let A := (f x)⁻¹ • (D - C.smulRight v)
  let a : AffineData E V := (v - A x, A)
  let q : CubicData E V :=
    (⟪y, y⟫ • a, (innerSL ℝ y).smulRight ((-2 : ℝ) • a), a)
  have hq : cubicEval q = fun z => f z • affineEval a z := by
    funext z
    have h : f z = ⟪y, y⟫ + ⟪y, z⟫ * (-2) + ⟪z, z⟫ := by
      simp only [f, inner_sub_left, inner_sub_right]
      rw [real_inner_comm z y]
      ring
    rw [h, add_smul, add_smul, mul_smul]
    simp only [cubicEval, q, ContinuousLinearMap.smulRight_apply,
      affineEval_smul, innerSL_apply_apply]
  have ha : ∀ z, HasFDerivAt (affineEval a) A z := fun z => A.hasFDerivAt.add_const _
  have hav : affineEval a x = v := by
    simp [affineEval, a, add_sub_cancel]
  have hvol : f x • v = b := by
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ hfx, one_smul]
  have hDy : HasFDerivAt f (0 : E →L[ℝ] ℝ) y := by
    have h : HasFDerivAt (fun z => z - y) (ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_id y).sub_const y
    have hzero : fderivInnerCLM ℝ (0 : E × E) = 0 :=
      ContinuousLinearMap.ext (fun p => by simp)
    have hh := h.inner ℝ h
    change HasFDerivAt f
      ((fderivInnerCLM ℝ (y - y, y - y)).comp
        ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E))) y at hh
    simpa only [sub_self, ← Prod.zero_eq_mk, hzero, ContinuousLinearMap.zero_comp] using hh
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · rw [hq]
    change f x • affineEval a x = b
    rw [hav, hvol]
  · rw [hq]
    have h := (hf x).hasFDerivAt.smul (ha x)
    change HasFDerivAt (fun z => f z • affineEval a z)
      (f x • A + C.smulRight (affineEval a x)) x at h
    rw [hav, show f x • A = D - C.smulRight v by
      dsimp [A]; rw [smul_smul, mul_inv_cancel₀ hfx, one_smul], sub_add_cancel] at h
    exact h
  · rw [hq]
    simp [f]
  · rw [hq]
    have hh := hDy.smul (ha y)
    change HasFDerivAt (fun z => f z • affineEval a z)
      (f y • A + (0 : E →L[ℝ] ℝ).smulRight (affineEval a y)) y at hh
    simpa [f] using hh

theorem affineEval_add (a b : AffineData E V) (z : E) :
    affineEval (a + b) z = affineEval a z + affineEval b z := by
  simp only [affineEval, Prod.fst_add, Prod.snd_add, ContinuousLinearMap.add_apply]
  abel

theorem cubicEval_add (a b : CubicData E V) (z : E) :
    cubicEval (a + b) z = cubicEval a z + cubicEval b z := by
  simp only [cubicEval, Prod.fst_add, Prod.snd_add, ContinuousLinearMap.add_apply,
    affineEval_add, smul_add]
  abel

theorem cubicEval_smul (t : ℝ) (p : CubicData E V) (z : E) :
    cubicEval (t • p) z = t • cubicEval p z := by
  simp only [cubicEval, Prod.smul_fst, Prod.smul_snd, ContinuousLinearMap.smul_apply,
    affineEval_smul, smul_add]
  rw [smul_comm ⟪z, z⟫ t]

theorem cubicEval_zero (z : E) : cubicEval (0 : CubicData E V) z = 0 := by
  simp [cubicEval, affineEval]

theorem cubicEval_differentiable (p : CubicData E V) :
    Differentiable ℝ (cubicEval p) :=
  (contDiff_cubicEval.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

theorem weighted_cubic_exists_firstJets {a : E → ℝ} {x y : E} (hxy : x ≠ y)
    (hx : a x ≠ 0) (hax : DifferentiableAt ℝ a x) (hay : DifferentiableAt ℝ a y)
    (b : V) (D : E →L[ℝ] V) :
    ∃ p : CubicData E V, a x • cubicEval p x = b ∧
      HasFDerivAt (fun z => a z • cubicEval p z) D x ∧
      a y • cubicEval p y = 0 ∧
      HasFDerivAt (fun z => a z • cubicEval p z) (0 : E →L[ℝ] V) y := by
  let u := (a x)⁻¹ • b
  let A := (a x)⁻¹ • (D - (fderiv ℝ a x).smulRight u)
  obtain ⟨p, hp, hpx, hpy, hpdy⟩ := cubicEval_exists_firstJets hxy u A
  refine ⟨p, ?_, ?_, by rw [hpy, smul_zero], ?_⟩
  · rw [hp, show a x • u = b by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hx, one_smul]]
  · have h := hax.hasFDerivAt.smul hpx
    rw [hp, show a x • A = D - (fderiv ℝ a x).smulRight u by
      dsimp [A]
      rw [smul_smul, mul_inv_cancel₀ hx, one_smul], sub_add_cancel] at h
    exact h
  · have h := hay.hasFDerivAt.smul hpdy
    change HasFDerivAt (fun z => a z • cubicEval p z) _ y at h
    simpa [hpy] using h

theorem weighted_cubic_firstJet_zero_of_weight_zero {a : E → ℝ} {x : E}
    (ha : ∀ z, 0 ≤ a z) (hx : a x = 0) (hd : DifferentiableAt ℝ a x)
    (p : CubicData E V) :
    a x • cubicEval p x = 0 ∧
      HasFDerivAt (fun z => a z • cubicEval p z) (0 : E →L[ℝ] V) x := by
  have hmin : IsLocalMin a x := by
    exact (show IsMinOn a univ x from fun z _ => hx ▸ ha z).isLocalMin (by simp)
  have hderiv := hmin.hasFDerivAt_eq_zero hd.hasFDerivAt
  refine ⟨by simp [hx], ?_⟩
  have h := hd.hasFDerivAt.smul (cubicEval_differentiable p x).hasFDerivAt
  rw [hx, hderiv] at h
  change HasFDerivAt (fun z => a z • cubicEval p z) _ x at h
  simpa using h

end CubicPerturbations

section ChartPerturbations

theorem exists_paired_bump_cover {n k : ℕ} {M : Type u} {N : Type v}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (n + k))) N]
    [T2Space N] [IsManifold (𝓡 (n + k)) ∞ N] {f : M → N} (hf : Continuous f) :
    ∃ (ι : Type u) (a : SmoothBumpCovering ι (𝓡 n) M)
      (b : ∀ i, SmoothBumpFunction (𝓡 (n + k)) (f (a.c i))),
      Countable ι ∧ ∀ i, MapsTo f (tsupport (a i)) (interior {z | b i z = 1}) := by
  let E := EuclideanSpace ℝ (Fin n)
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let b (x : M) : SmoothBumpFunction (𝓡 (n + k)) (f x) := Classical.choice inferInstance
  let U (x : M) := f ⁻¹' interior {z | b x z = 1}
  have hU (x : M) (_ : x ∈ (univ : Set M)) : U x ∈ 𝓝 x := by
    have hx : f x ∈ interior {z | b x z = 1} :=
      mem_interior_iff_mem_nhds.2 (b x).eventuallyEq_one
    exact (isOpen_interior.preimage hf).mem_nhds hx
  obtain ⟨ι, a, ha⟩ := SmoothBumpCovering.exists_isSubordinate (𝓡 n) isClosed_univ hU
  refine ⟨ι, a, fun i => b (a.c i), ?_, fun i => ha i⟩
  exact countable_univ_iff.1 (a.locallyFinite.countable_univ fun i => (a i).nonempty_support)


variable {G N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold (𝓘(ℝ, G)) ∞ N]

open Classical in
def chartShift (d : OpenPartialHomeomorph N G) (β : N → ℝ) (q : G × N) : N :=
  if q.2 ∈ d.source ∧ d q.2 + β q.2 • q.1 ∈ d.target then
    d.symm (d q.2 + β q.2 • q.1)
  else q.2

theorem chartShift_of_zero_weight {d : OpenPartialHomeomorph N G} {β : N → ℝ}
    (v : G) {z : N} (hz : β z = 0) : chartShift d β (v, z) = z := by
  classical
  by_cases hx : z ∈ d.source
  · have hy := d.map_source hx
    simp [chartShift, hz, hx, hy, d.left_inv hx]
  · simp [chartShift, hx]

theorem chartShift_zero {d : OpenPartialHomeomorph N G} (β : N → ℝ) (z : N) :
    chartShift d β (0, z) = z := by
  classical
  by_cases hx : z ∈ d.source
  · have hy := d.map_source hx
    simp [chartShift, hx, hy, d.left_inv hx]
  · simp [chartShift, hx]

theorem contMDiffAt_chartShift {d : OpenPartialHomeomorph N G} {β : N → ℝ}
    (hd : d ∈ IsManifold.maximalAtlas (𝓘(ℝ, G)) ∞ N)
    (hβ : ContMDiff (𝓘(ℝ, G)) (𝓘(ℝ, ℝ)) ∞ β)
    (hs : tsupport β ⊆ d.source) (q : G × N)
    (hq : q.2 ∈ d.source → d q.2 + β q.2 • q.1 ∈ d.target) :
    ContMDiffAt ((𝓘(ℝ, G)).prod (𝓘(ℝ, G))) (𝓘(ℝ, G)) ∞ (chartShift d β) q := by
  classical
  have hsnd : ContMDiff ((𝓘(ℝ, G)).prod (𝓘(ℝ, G))) (𝓘(ℝ, G)) ∞ (Prod.snd : G × N → N) :=
    contMDiff_snd
  by_cases h : q.2 ∈ d.source
  · let a : G × N → G := fun r => d r.2 + β r.2 • r.1
    have ha : ContMDiffAt ((𝓘(ℝ, G)).prod (𝓘(ℝ, G))) (𝓘(ℝ, G)) ∞ a q :=
      ((contMDiffAt_of_mem_maximalAtlas hd h).comp q hsnd.contMDiffAt).add
        ((hβ.comp hsnd).contMDiffAt.smul contMDiffAt_fst)
    apply ((contMDiffAt_symm_of_mem_maximalAtlas hd (hq h)).comp q ha).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually_mem (d.open_source.mem_nhds h),
      ha.continuousAt.eventually_mem (d.open_target.mem_nhds (hq h))] with r hr hr'
    exact if_pos ⟨hr, hr'⟩
  · apply hsnd.contMDiffAt.congr_of_eventuallyEq
    have hc : IsClosed (tsupport β) := isClosed_closure
    have hq' : q.2 ∈ (tsupport β)ᶜ := fun hh => h (hs hh)
    filter_upwards [continuous_snd.continuousAt.eventually_mem (hc.isOpen_compl.mem_nhds hq')]
      with r hr
    exact chartShift_of_zero_weight r.1 (image_eq_zero_of_notMem_tsupport hr)

theorem chartShift_writtenInChart {d : OpenPartialHomeomorph N G} {β : N → ℝ} {v : G} {z : N}
    (hz : z ∈ d.source) (hv : d z + β z • v ∈ d.target) :
    d (chartShift d β (v, z)) = d z + β z • v := by
  classical
  rw [show chartShift d β (v, z) = d.symm (d z + β z • v) from if_pos ⟨hz, hv⟩]
  exact d.right_inv hv

theorem exists_chartShift_domain {d : OpenPartialHomeomorph N G} {β : N → ℝ}
    (hc : HasCompactSupport β) (hs : tsupport β ⊆ d.source) (hb : ∀ z, ‖β z‖ ≤ 1) :
    ∃ δ > 0, ∀ (v : G), ‖v‖ < δ → ∀ z ∈ d.source, d z + β z • v ∈ d.target := by
  have hK : IsCompact (d '' tsupport β) := hc.image_of_continuousOn (d.continuousOn.mono hs)
  have hsub : d '' tsupport β ⊆ d.target := fun _ ⟨z, hz, he⟩ => he ▸ d.map_source (hs hz)
  obtain ⟨δ, hd, hδ⟩ := hK.exists_thickening_subset_open d.open_target hsub
  refine ⟨δ, hd, fun v hv z hz => ?_⟩
  by_cases hzβ : z ∈ tsupport β
  · apply hδ
    refine Metric.mem_thickening_iff.2 ⟨d z, mem_image_of_mem _ hzβ, ?_⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg v) (hb z)).trans_lt hv
  · rw [image_eq_zero_of_notMem_tsupport hzβ, zero_smul, add_zero]
    exact d.map_source hz

theorem exists_contMDiffOn_small_chartShift {d : OpenPartialHomeomorph N G} {β : N → ℝ}
    (hd : d ∈ IsManifold.maximalAtlas (𝓘(ℝ, G)) ∞ N)
    (hβ : ContMDiff (𝓘(ℝ, G)) (𝓘(ℝ, ℝ)) ∞ β) (hc : HasCompactSupport β)
    (hs : tsupport β ⊆ d.source) (hb : ∀ z, ‖β z‖ ≤ 1) :
    ∃ δ > 0, ContMDiffOn ((𝓘(ℝ, G)).prod (𝓘(ℝ, G))) (𝓘(ℝ, G)) ∞
      (chartShift d β) {q | ‖q.1‖ < δ} := by
  obtain ⟨δ, hδ, h⟩ := exists_chartShift_domain hc hs hb
  exact ⟨δ, hδ, fun q hq => (contMDiffAt_chartShift hd hβ hs q (h q.1 hq q.2)).contMDiffWithinAt⟩

end ChartPerturbations

end ImmersionPerturbation

namespace ImmersionPerturbation

variable {E P G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G]

def spatialFDeriv (f : E × P → G) (q : E × P) : E →L[ℝ] G :=
  (fderiv ℝ f q).comp (ContinuousLinearMap.inl ℝ E P)

def parameterFDeriv (f : E × P → G) (q : E × P) : P →L[ℝ] G :=
  (fderiv ℝ f q).comp (ContinuousLinearMap.inr ℝ E P)

theorem DifferentiableAt.spatialFDeriv_eq {f : E × P → G} {q : E × P}
    (hf : DifferentiableAt ℝ f q) :
    spatialFDeriv f q = fderiv ℝ (fun x => f (x, q.2)) q.1 := by
  have hi : HasFDerivAt (fun x : E => (x, q.2)) (ContinuousLinearMap.inl ℝ E P) q.1 :=
    (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
  exact (hf.hasFDerivAt.comp q.1 hi).fderiv.symm

theorem DifferentiableAt.parameterFDeriv_eq {f : E × P → G} {q : E × P}
    (hf : DifferentiableAt ℝ f q) :
    parameterFDeriv f q = fderiv ℝ (fun p => f (q.1, p)) q.2 := by
  have hi : HasFDerivAt (fun p : P => (q.1, p)) (ContinuousLinearMap.inr ℝ E P) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  exact (hf.hasFDerivAt.comp q.2 hi).fderiv.symm

theorem ContDiffOn.spatialFDeriv {f : E × P → G} {s : Set (E × P)}
    (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) : ContDiffOn ℝ ∞ (spatialFDeriv f) s :=
  ((ContinuousLinearMap.compL ℝ E (E × P) G).flip
    (ContinuousLinearMap.inl ℝ E P)).contDiff.comp_contDiffOn
      (hf.fderiv_of_isOpen hs (by simp))

theorem ContDiffOn.parameterFDeriv {f : E × P → G} {s : Set (E × P)}
    (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) : ContDiffOn ℝ ∞ (parameterFDeriv f) s :=
  ((ContinuousLinearMap.compL ℝ P (E × P) G).flip
    (ContinuousLinearMap.inr ℝ E P)).contDiff.comp_contDiffOn
      (hf.fderiv_of_isOpen hs (by simp))

variable {m : ℕ}

def firstJet (f : E × P → Fin (m + 1) → ℝ) (q : E × P) :
    (Fin (m + 1) → (E →L[ℝ] ℝ)) × (Fin (m + 1) → ℝ) :=
  (fun i => (ContinuousLinearMap.proj i).comp (spatialFDeriv f q), f q)

theorem ContDiffOn.firstJet {f : E × P → Fin (m + 1) → ℝ} {s : Set (E × P)}
    (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) : ContDiffOn ℝ ∞ (firstJet f) s := by
  refine (contDiffOn_pi.2 fun i => ?_).prodMk hf
  exact (ContinuousLinearMap.compL ℝ E (Fin (m + 1) → ℝ) ℝ
    (ContinuousLinearMap.proj i)).contDiff.comp_contDiffOn (ContDiffOn.spatialFDeriv hf hs)

theorem firstJet_pi (f : E × P → Fin (m + 1) → ℝ) (q : E × P) :
    ContinuousLinearMap.pi (firstJet f q).1 = spatialFDeriv f q := by
  ext x i
  rfl

theorem fderiv_smul_parameter {J : P → G} {p v : P} {a : G}
    (hJ : DifferentiableAt ℝ J p) (h : (fun r : ℝ => J (p + r • v)) =ᶠ[𝓝 0]
      (fun r => J p + r • a)) : fderiv ℝ J p v = a := by
  let L : ℝ →L[ℝ] P := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let A : ℝ →L[ℝ] G := (ContinuousLinearMap.id ℝ ℝ).smulRight a
  have hl : HasFDerivAt (fun r : ℝ => p + r • v) L 0 := L.hasFDerivAt.const_add p
  have ha : HasFDerivAt (fun r : ℝ => J p + r • a) A 0 := A.hasFDerivAt.const_add _
  have hJ' : HasFDerivAt J (fderiv ℝ J p) (p + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hJ.hasFDerivAt
  have hj := hJ'.comp (0 : ℝ) hl
  have he := hj.fderiv.symm.trans (ha.congr_of_eventuallyEq h).fderiv
  simpa [L, A] using congrArg (fun B : ℝ →L[ℝ] G => B 1) he

end ImmersionPerturbation

namespace ImmersionPerturbation

section SmoothFamilies

variable {E G P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold (𝓘(ℝ, G)) ∞ N]

variable {f : M × P → N} {c c' : OpenPartialHomeomorph M E} {d : OpenPartialHomeomorph N G}

theorem contMDiff_slice (hf : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, P))) (𝓘(ℝ, G)) ∞ f)
    (p : P) : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ (fun x => f (x, p)) :=
  hf.comp (contMDiff_id.prodMk contMDiff_const)

theorem contDiffAt_chartFamily {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hf : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, P))) (𝓘(ℝ, G)) ∞ f)
    (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas (𝓘(ℝ, G)) ∞ N)
    {x : Z → E} {p : Z → P} {z : Z}
    (hx : ContDiffAt ℝ ∞ x z) (hp : ContDiffAt ℝ ∞ p z)
    (hsrc : x z ∈ c.target) (htgt : f (c.symm (x z), p z) ∈ d.source) :
    ContDiffAt ℝ ∞ (fun a => d (f (c.symm (x a), p a))) z := by
  have h₁ := (contMDiffAt_symm_of_mem_maximalAtlas hc hsrc).comp z hx.contMDiffAt
  have h₂ := hf.contMDiffAt.comp z (h₁.prodMk hp.contMDiffAt)
  exact ((contMDiffAt_of_mem_maximalAtlas hd htgt).comp z h₂).contDiffAt

theorem injective_chartDerivative_iff {g : M → N}
    (hg : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ g)
    (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas (𝓘(ℝ, G)) ∞ N)
    {x : M} (hx : x ∈ c.source) (hz : g x ∈ d.source) :
    Injective (fderiv ℝ (d ∘ g ∘ c.symm) (c x)) ↔
      Injective (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) g x) := by
  have hc' : c.MDifferentiable (𝓘(ℝ, E)) (𝓘(ℝ, E)) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hc).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hc).mdifferentiableOn (by simp)⟩
  have hd' : d.MDifferentiable (𝓘(ℝ, G)) (𝓘(ℝ, G)) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hd).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hd).mdifferentiableOn (by simp)⟩
  rw [fderiv_writtenInCharts hg.contMDiffAt hc hd hx hz]
  let U : E ≃L[ℝ] E := hc'.symm.mfderiv (c.map_source hx)
  let V : G ≃L[ℝ] G := hd'.mfderiv hz
  let L := mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) g x
  change Injective (V ∘ L ∘ U) ↔ Injective L
  exact ⟨fun h => (h.of_comp).of_comp_right U.surjective,
    fun h => V.injective.comp (h.comp U.injective)⟩

def chartFamilyDomain (f : M × P → N)
    (c : OpenPartialHomeomorph M E) (d : OpenPartialHomeomorph N G) : Set (E × P) :=
  {q | q.1 ∈ c.target ∧ f (c.symm q.1, q.2) ∈ d.source}

theorem isOpen_chartFamilyDomain (hf : Continuous f) :
    IsOpen (chartFamilyDomain f c d) := by
  rw [isOpen_iff_eventually]
  intro q hq
  have hq' : ContinuousAt (fun r : E × P => f (c.symm r.1, r.2)) q :=
    hf.continuousAt.comp ((c.symm.continuousAt hq.1).comp continuous_fst.continuousAt
      |>.prodMk continuous_snd.continuousAt)
  filter_upwards [continuous_fst.continuousAt.eventually_mem (c.open_target.mem_nhds hq.1),
    hq'.eventually_mem (d.open_source.mem_nhds hq.2)] with r hr hr'
  exact ⟨hr, hr'⟩

theorem isOpen_mfderiv_slice_injective
    (hf : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, P))) (𝓘(ℝ, G)) ∞ f) :
    IsOpen {q : M × P | Injective (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) (fun x => f (x, q.2)) q.1)} := by
  rw [isOpen_iff_eventually]
  intro q hq
  let c := chartAt E q.1
  let d := chartAt G (f q)
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) q.1
  have hd := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, G)) (n := ∞) (f q)
  have hx : q.1 ∈ c.source := mem_chart_source E q.1
  have hz : f q ∈ d.source := mem_chart_source G (f q)
  let U := chartFamilyDomain f c d
  have hU : IsOpen U := isOpen_chartFamilyDomain hf.continuous
  let F : E × P → G := fun r => d (f (c.symm r.1, r.2))
  have hF : ContDiffOn ℝ ∞ F U := fun r hr =>
    (contDiffAt_chartFamily hf hc hd contDiff_fst.contDiffAt contDiff_snd.contDiffAt
      hr.1 hr.2).contDiffWithinAt
  have hD := (ContDiffOn.spatialFDeriv hF hU).continuousOn
  have hC : ContinuousAt (fun r : M × P => (c r.1, r.2)) q :=
    ((c.continuousAt hx).comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
  have hqU : (c q.1, q.2) ∈ U := ⟨c.map_source hx, by rw [c.left_inv hx]; exact hz⟩
  have hDQ : ContinuousAt (spatialFDeriv F) (c q.1, q.2) :=
    (hD _ hqU).continuousAt (hU.mem_nhds hqU)
  have hDq : ContinuousAt (fun r : M × P => spatialFDeriv F (c r.1, r.2)) q  := hDQ.comp (f := fun r : M × P => (c r.1, r.2)) (x := q) hC
  have hder (r : M × P) (hr : r.1 ∈ c.source) (hr' : f r ∈ d.source) :
      Injective (spatialFDeriv F (c r.1, r.2)) ↔
        Injective (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) (fun x => f (x, r.2)) r.1) := by
    have hrU : (c r.1, r.2) ∈ U := ⟨c.map_source hr, by rw [c.left_inv hr]; exact hr'⟩
    rw [DifferentiableAt.spatialFDeriv_eq (((hF _ hrU).contDiffAt (hU.mem_nhds hrU)).differentiableAt (by simp))]
    exact injective_chartDerivative_iff (contMDiff_slice hf r.2) hc hd hr hr'
  have hgood : Injective (spatialFDeriv F (c q.1, q.2)) := (hder q hx hz).2 hq
  have ho : IsOpen {T : E →L[ℝ] G | Injective T} := ContinuousLinearMap.isOpen_injective
  filter_upwards [continuous_fst.continuousAt.eventually_mem (c.open_source.mem_nhds hx),
    hf.continuous.continuousAt.eventually_mem (d.open_source.mem_nhds hz),
    hDq.eventually_mem (ho.mem_nhds hgood)] with r hr hr' h
  exact (hder r hr hr').1 h

end SmoothFamilies

section SmoothPairFamilies

variable {E G P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold (𝓘(ℝ, G)) ∞ N]

variable {f : M × P → N} {c c' : OpenPartialHomeomorph M E} {d : OpenPartialHomeomorph N G}

def pairFamilyDomain (f : M × P → N)
    (c c' : OpenPartialHomeomorph M E) (d : OpenPartialHomeomorph N G) : Set ((E × E) × P) :=
  {q | (q.1.1, q.2) ∈ chartFamilyDomain f c d ∧ (q.1.2, q.2) ∈ chartFamilyDomain f c' d}

def pairFamilyDifference (f : M × P → N)
    (c c' : OpenPartialHomeomorph M E) (d : OpenPartialHomeomorph N G) : (E × E) × P → G :=
  fun q => d (f (c.symm q.1.1, q.2)) - d (f (c'.symm q.1.2, q.2))

theorem isOpen_pairFamilyDomain (hf : Continuous f) :
    IsOpen (pairFamilyDomain f c c' d) :=
  ((isOpen_chartFamilyDomain hf).preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).inter
    ((isOpen_chartFamilyDomain hf).preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

theorem contDiffOn_pairFamilyDifference
    (hf : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, P))) (𝓘(ℝ, G)) ∞ f)
    (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M)
    (hc' : c' ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas (𝓘(ℝ, G)) ∞ N) :
    ContDiffOn ℝ ∞ (pairFamilyDifference f c c' d) (pairFamilyDomain f c c' d) := by
  intro q hq
  have h₁ : ContDiff ℝ ∞ (fun q : (E × E) × P => q.1.1) := contDiff_fst.comp contDiff_fst
  have h₂ : ContDiff ℝ ∞ (fun q : (E × E) × P => q.1.2) := contDiff_snd.comp contDiff_fst
  exact ((contDiffAt_chartFamily hf hc hd h₁.contDiffAt contDiff_snd.contDiffAt hq.1.1 hq.1.2).sub
    (contDiffAt_chartFamily hf hc' hd h₂.contDiffAt contDiff_snd.contDiffAt hq.2.1 hq.2.2)).contDiffWithinAt

def GoodPair (g : M → N) (x y : M) : Prop :=
  ∀ h : g x = g y,
    (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) g x).range ⊔
      (h.symm ▸ (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) g y).range) = ⊤

theorem pairFamilyDomain_of_source {x y : M} {p : P}
    (hx : x ∈ c.source) (hy : y ∈ c'.source)
    (hz : f (x, p) ∈ d.source) (hw : f (y, p) ∈ d.source) :
    ((c x, c' y), p) ∈ pairFamilyDomain f c c' d :=
  ⟨⟨c.map_source hx, by rwa [c.left_inv hx]⟩, ⟨c'.map_source hy, by rwa [c'.left_inv hy]⟩⟩

theorem pairFamilyDifference_zero_iff {x y : M} {p : P}
    (hx : x ∈ c.source) (hy : y ∈ c'.source)
    (hz : f (x, p) ∈ d.source) (hw : f (y, p) ∈ d.source) :
    pairFamilyDifference f c c' d ((c x, c' y), p) = 0 ↔ f (x, p) = f (y, p) := by
  simp only [pairFamilyDifference, c.left_inv hx, c'.left_inv hy, sub_eq_zero]
  exact ⟨fun h => d.injOn hz hw h, congrArg d⟩

theorem goodPair_iff_chartFamily {x y : M} {p : P}
    (hf : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, P))) (𝓘(ℝ, G)) ∞ f)
    (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M)
    (hc' : c' ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas (𝓘(ℝ, G)) ∞ N)
    (hx : x ∈ c.source) (hy : y ∈ c'.source)
    (hz : f (x, p) ∈ d.source) (hw : f (y, p) ∈ d.source) :
    GoodPair (E := E) (G := G) (fun x => f (x, p)) x y ↔ (pairFamilyDifference f c c' d ((c x, c' y), p) = 0 →
      Surjective (spatialFDeriv (pairFamilyDifference f c c' d) ((c x, c' y), p))) := by
  let q : (E × E) × P := ((c x, c' y), p)
  have hq : q ∈ pairFamilyDomain f c c' d := pairFamilyDomain_of_source hx hy hz hw
  have ho := isOpen_pairFamilyDomain (c := c) (c' := c') (d := d) hf.continuous
  have hD := (((contDiffOn_pairFamilyDifference hf hc hc' hd) _ hq).contDiffAt
    (ho.mem_nhds hq)).differentiableAt (by simp)
  rw [DifferentiableAt.spatialFDeriv_eq hD, pairFamilyDifference_zero_iff hx hy hz hw]
  constructor
  · intro h hxy
    exact (transverse_pair_iff_surjective_chart_difference (contMDiff_slice hf p) hxy hc hc' hd hx hy hz).1 (h hxy)
  · intro h hxy
    exact (transverse_pair_iff_surjective_chart_difference (contMDiff_slice hf p) hxy hc hc' hd hx hy hz).2 (h hxy)

theorem isOpen_family_goodPair [T2Space N]
    (hf : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, P))) (𝓘(ℝ, G)) ∞ f) :
    IsOpen {q : (M × M) × P | GoodPair (E := E) (G := G) (fun x => f (x, q.2)) q.1.1 q.1.2} := by
  rw [isOpen_iff_eventually]
  intro q hq
  have h₁ : Continuous (fun r : (M × M) × P => f (r.1.1, r.2)) :=
    hf.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have h₂ : Continuous (fun r : (M × M) × P => f (r.1.2, r.2)) :=
    hf.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  by_cases he : f (q.1.1, q.2) = f (q.1.2, q.2)
  · let c := chartAt E q.1.1
    let c' := chartAt E q.1.2
    let d := chartAt G (f (q.1.1, q.2))
    have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) q.1.1
    have hc' := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) q.1.2
    have hd := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, G)) (n := ∞) (f (q.1.1, q.2))
    have hx : q.1.1 ∈ c.source := mem_chart_source E _
    have hy : q.1.2 ∈ c'.source := mem_chart_source E _
    have hz : f (q.1.1, q.2) ∈ d.source := mem_chart_source G _
    have hw : f (q.1.2, q.2) ∈ d.source := he ▸ hz
    let C (r : (M × M) × P) : (E × E) × P := ((c r.1.1, c' r.1.2), r.2)
    have hC : ContinuousAt C q :=
      (((c.continuousAt hx).comp (f := fun r : (M × M) × P => r.1.1) (x := q)
        (continuous_fst.comp continuous_fst).continuousAt).prodMk
        ((c'.continuousAt hy).comp (f := fun r : (M × M) × P => r.1.2) (x := q)
          (continuous_snd.comp continuous_fst).continuousAt)).prodMk
          continuous_snd.continuousAt
    have hqU : C q ∈ pairFamilyDomain f c c' d := pairFamilyDomain_of_source hx hy hz hw
    have hU := isOpen_pairFamilyDomain (c := c) (c' := c') (d := d) hf.continuous
    have hD := (ContDiffOn.spatialFDeriv (contDiffOn_pairFamilyDifference hf hc hc' hd) hU).continuousOn
    have hDQ : ContinuousAt (spatialFDeriv (pairFamilyDifference f c c' d)) (C q) :=
      (hD _ hqU).continuousAt (hU.mem_nhds hqU)
    have hDq : ContinuousAt (fun r => spatialFDeriv (pairFamilyDifference f c c' d) (C r)) q :=
      hDQ.comp (f := C) (x := q) hC
    have hgood : Surjective (spatialFDeriv (pairFamilyDifference f c c' d) (C q)) :=
      (goodPair_iff_chartFamily hf hc hc' hd hx hy hz hw).1 hq
        ((pairFamilyDifference_zero_iff hx hy hz hw).2 he)
    filter_upwards [(continuous_fst.comp continuous_fst).continuousAt.eventually_mem (c.open_source.mem_nhds hx),
      (continuous_snd.comp continuous_fst).continuousAt.eventually_mem (c'.open_source.mem_nhds hy),
      h₁.continuousAt.eventually_mem (d.open_source.mem_nhds hz),
      h₂.continuousAt.eventually_mem (d.open_source.mem_nhds hw),
      hDq.eventually_mem (isOpen_surjective_linear_map.mem_nhds hgood)] with r hr hr' hs hs' ht
    exact (goodPair_iff_chartFamily hf hc hc' hd hr hr' hs hs').2 (fun _ => ht)
  · filter_upwards [(isOpen_ne_fun h₁ h₂).mem_nhds he] with r hr
    exact fun h => False.elim (hr h)

end SmoothPairFamilies

end ImmersionPerturbation

namespace ImmersionPerturbation

section FinitePatches
variable {X Y P : Type*}

variable [TopologicalSpace X] {S : ℕ → Set X}

def prefixParam [Zero P] (n : ℕ) (p : Fin n → P) (i : ℕ) : P :=
  if h : i < n then p ⟨i, h⟩ else 0

def restrictParam (n : ℕ) (p : ℕ → P) : Fin n → P := fun i => p i

@[simp] theorem prefixParam_apply [Zero P] {n : ℕ} (p : Fin n → P) (i : Fin n) :
    prefixParam n p i = p i := by
  simp [prefixParam, i.isLt]

theorem patchFold_congr {updates : ∀ i : ℕ, X → P → Y → Y} {x : X} {p p' : ℕ → P}
    {y : Y} {n : ℕ} (h : ∀ i < n, p i = p' i) :
    patchFold updates x p y n = patchFold updates x p' y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [patchFold, patchFold, h n (Nat.lt_succ_self n),
      ih (fun i hi => h i (Nat.lt.step hi))]

theorem patchFold_congr_of_support {updates : ∀ i : ℕ, X → P → Y → Y}
    (hidentity : ∀ i x, x ∉ S i → ∀ p y, updates i x p y = y)
    {x : X} {p p' : ℕ → P} {y : Y} {n : ℕ}
    (h : ∀ i < n, x ∈ S i → p i = p' i) :
    patchFold updates x p y n = patchFold updates x p' y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [patchFold, patchFold, ih (fun i hi => h i (Nat.lt.step hi))]
    by_cases hx : x ∈ S n
    · rw [h n (Nat.lt_succ_self n) hx]
    · rw [hidentity n x hx, hidentity n x hx]

theorem patchFold_zero [Zero P] {updates : ∀ i : ℕ, X → P → Y → Y}
    (hidentity : ∀ i x y, updates i x 0 y = y) (x : X) (y : Y) (n : ℕ) :
    patchFold updates x 0 y n = y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [patchFold, Pi.zero_apply, hidentity, ih]

theorem prefixParam_restrictParam [Zero P] (n : ℕ) (p : ℕ → P) {i : ℕ} (hi : i < n) :
    prefixParam n (restrictParam n p) i = p i := by
  simp [prefixParam, restrictParam, hi]

theorem patchFold_prefixParam [Zero P] {updates : ∀ i : ℕ, X → P → Y → Y}
    (x : X) (p : ℕ → P) (y : Y) {j n : ℕ} (hj : j ≤ n) :
    patchFold updates x (prefixParam n (restrictParam n p)) y j =
      patchFold updates x p y j :=
  patchFold_congr fun i hi => prefixParam_restrictParam n p (hi.trans_le hj)

theorem locallyFinite_compact_window (hS : LocallyFinite S) (hclosed : ∀ i, IsClosed (S i))
    {K : Set X} (hK : IsCompact K) :
    ∃ I : Finset ℕ, ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧
      (∀ i, i ∈ I ↔ (S i ∩ K).Nonempty) ∧ ∀ x ∈ U, ∀ i ∉ I, x ∉ S i := by
  classical
  let I := (hS.finite_nonempty_inter_compact hK).toFinset
  let J := {i : ℕ // i ∉ I}
  let U := (⋃ i : J, S i)ᶜ
  have htail : LocallyFinite (fun i : J => S i) := hS.comp_injective Subtype.val_injective
  have hI (i : ℕ) : i ∈ I ↔ (S i ∩ K).Nonempty := by simp [I]
  refine ⟨I, U, (htail.isClosed_iUnion fun i => hclosed i).isOpen_compl, ?_, hI, ?_⟩
  · intro x hx hx'
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
    exact i.2 ((hI i).2 ⟨x, hi, hx⟩)
  · intro x hx i hi hx'
    exact hx (mem_iUnion.2 ⟨⟨i, hi⟩, hx'⟩)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem contMDiff_patchFold {updates : ∀ i : ℕ, X → P → Y → Y} {f : X → Y}
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, F)) ∞ f)
    (hu : ∀ i, ContMDiff (((𝓘(ℝ, E)).prod (𝓘(ℝ, P))).prod (𝓘(ℝ, F)))
      (𝓘(ℝ, F)) ∞ (fun q : (X × P) × Y => updates i q.1.1 q.1.2 q.2))
    (n : ℕ) {Z H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {C : Type*} [TopologicalSpace C] (J : ModelWithCorners ℝ H C)
    [TopologicalSpace Z] [ChartedSpace C Z] {x : Z → X} {p : ℕ → Z → P}
    {z : Z} (hx : ContMDiffAt J (𝓘(ℝ, E)) ∞ x z)
    (hp : ∀ i < n, ContMDiffAt J (𝓘(ℝ, P)) ∞ (p i) z) :
    ContMDiffAt J (𝓘(ℝ, F)) ∞ (fun q => patchFold updates (x q) (fun i => p i q) (f (x q)) n) z := by
  induction n with
  | zero => exact hf.contMDiffAt.comp z hx
  | succ n ih =>
    exact (hu n).contMDiffAt.comp z
      ((hx.prodMk (hp n (Nat.lt_succ_self n))).prodMk
        (ih fun i hi => hp i (Nat.lt.step hi)))

end FinitePatches

section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

abbrev PatchBox (r : ℕ → ℝ) (P : Type*) [NormedAddCommGroup P] :=
  ↥(univ.pi fun i => Metric.closedBall (0 : P) (r i))

theorem PatchBox.compactSpace [FiniteDimensional ℝ P] (r : ℕ → ℝ) :
    CompactSpace (PatchBox r P) :=
  isCompact_iff_compactSpace.1 (isCompact_univ_pi fun _ => isCompact_closedBall _ _)

theorem PatchBox.nonempty {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) : Nonempty (PatchBox r P) :=
  ⟨⟨0, fun i _ => by simp [Metric.mem_closedBall, (hr i).le]⟩⟩

def restrictBoxParam (r : ℕ → ℝ) (n : ℕ) (p : PatchBox r P) : Fin n → P :=
  fun i => p.val i

def spliceBoxParam (n : ℕ) (q : Fin n → P) (p : ℕ → P) (i : ℕ) : P :=
  if h : i < n then q ⟨i, h⟩ else p i

theorem continuous_spliceBoxParam (n : ℕ) (p : ℕ → P) :
    Continuous (fun q : Fin n → P => spliceBoxParam n q p) := by
  apply continuous_pi
  intro i
  by_cases hi : i < n
  · simpa only [spliceBoxParam, dif_pos hi] using
      (continuous_apply (⟨i, hi⟩ : Fin n) : Continuous fun q : Fin n → P => q ⟨i, hi⟩)
  · simpa only [spliceBoxParam, dif_neg hi] using
      (continuous_const : Continuous fun _ : Fin n → P => p i)

theorem dense_preimage_restrictBoxParam {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    {n : ℕ} {D : Set (Fin n → P)} (hD : Dense D) :
    Dense (restrictBoxParam r n ⁻¹' D : Set (PatchBox r P)) := by
  rw [dense_iff_inter_open]
  intro O hO hne
  obtain ⟨p, hp⟩ := hne
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hO
  let q₀ := restrictBoxParam r n p
  let V := (fun q : Fin n → P => spliceBoxParam n q p.val) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_spliceBoxParam n p.val)
  have hq₀ : q₀ ∈ V := by
    change spliceBoxParam n q₀ p.val ∈ U
    have he : spliceBoxParam n q₀ p.val = p.val := by
      funext i
      by_cases hi : i < n <;> simp [spliceBoxParam, restrictBoxParam, q₀, hi]
    rw [he]
    exact hp
  let W : Set (Fin n → P) := V ∩ ⋂ i, (fun q => q i) ⁻¹' Metric.ball 0 (r i)
  have hW : IsOpen W := hV.inter (isOpen_iInter_of_finite fun i =>
    Metric.isOpen_ball.preimage (continuous_apply i))
  have hWne : W.Nonempty := by
    let A : Set ℝ := (fun t : ℝ => t • q₀) ⁻¹' V
    have hA : IsOpen A := hV.preimage (continuous_id.smul continuous_const)
    have h1 : (1 : ℝ) ∈ A := by simpa [A] using hq₀
    have hcl : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨zero_le_one, le_rfl⟩
    obtain ⟨t, htA, ht⟩ := mem_closure_iff.1 hcl A hA h1
    refine ⟨t • q₀, htA, mem_iInter.2 fun i => ?_⟩
    change dist (t • q₀ i) 0 < r i
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    have hpi : ‖q₀ i‖ ≤ r i := by
      simpa [Metric.mem_closedBall, dist_zero_right, q₀, restrictBoxParam] using p.property i (mem_univ _)
    exact (mul_le_mul_of_nonneg_left hpi ht.1.le).trans_lt (mul_lt_of_lt_one_left (hr i) ht.2)
  obtain ⟨q, hqW, hqD⟩ := dense_iff_inter_open.1 hD W hW hWne
  have hqp : spliceBoxParam n q p.val ∈ (univ.pi fun i => Metric.closedBall (0 : P) (r i)) := by
    intro i hi
    by_cases hn : i < n
    · simpa only [spliceBoxParam, dif_pos hn] using Metric.ball_subset_closedBall (mem_iInter.1 hqW.2 ⟨i, hn⟩)
    · simpa only [spliceBoxParam, dif_neg hn] using p.property i hi
  refine ⟨⟨spliceBoxParam n q p.val, hqp⟩, hqW.1, ?_⟩
  suffices hqr : restrictBoxParam r n ⟨spliceBoxParam n q p.val, hqp⟩ = q by
    change restrictBoxParam r n ⟨spliceBoxParam n q p.val, hqp⟩ ∈ D
    rwa [hqr]
  funext i
  simp [restrictBoxParam, spliceBoxParam, i.isLt]

end

section

theorem exists_compact_offDiagonal_cover {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] :
    ∃ K : ℕ → Set (X × X), (∀ i, IsCompact (K i)) ∧
      (∀ i, K i ⊆ {q | q.1 ≠ q.2}) ∧ (∀ q : X × X, q.1 ≠ q.2 → ∃ i, q ∈ K i) := by
  let S : Set (X × X) := {q | q.1 ≠ q.2}
  have hS : IsOpen S := isOpen_ne_fun continuous_fst continuous_snd
  letI : LocallyCompactSpace S := hS.locallyCompactSpace
  let K (i : ℕ) : Set (X × X) := Subtype.val '' compactCovering S i
  refine ⟨K, fun i => (isCompact_compactCovering S i).image continuous_subtype_val, ?_, ?_⟩
  · rintro i _ ⟨q, _, rfl⟩
    exact q.property
  · intro q hq
    obtain ⟨i, hi⟩ := exists_mem_compactCovering (⟨q, hq⟩ : S)
    exact ⟨i, ⟨⟨q, hq⟩, hi, rfl⟩⟩

theorem exists_of_compact_tests {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
    [BaireSpace P] [Nonempty P] (K : ℕ → Set X) {R : X → P → Prop}
    (ho : ∀ i, IsOpen {p | ∀ x ∈ K i, R x p}) (hd : ∀ i, Dense {p | ∀ x ∈ K i, R x p}) :
    ∃ p : P, ∀ x ∈ ⋃ i, K i, R x p := by
  obtain ⟨p, hp⟩ := (dense_iInter_of_isOpen_nat ho hd).nonempty
  exact ⟨p, fun x hx => let ⟨i, hi⟩ := mem_iUnion.1 hx; (mem_iInter.1 hp i) x hi⟩

theorem projected_bad_dimH_of_local {X P : Type*} [TopologicalSpace X]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [HereditarilyLindelofSpace (X × P)]
    {B : Set (X × P)} {d : ℝ≥0∞}
    (hlocal : ∀ q ∈ B, ∃ U : Set (X × P), IsOpen U ∧ q ∈ U ∧ dimH (Prod.snd '' (U ∩ B)) ≤ d) :
    dimH (Prod.snd '' B) ≤ d := by
  classical
  choose U hU hq hd using fun q : B => hlocal q q.property
  obtain ⟨I, hI, hcover⟩ := (HereditarilyLindelofSpace.isLindelof B).elim_countable_subcover U hU
    (fun q hqB => mem_iUnion.2 ⟨⟨q, hqB⟩, hq _⟩)
  haveI : Countable I := hI.to_subtype
  have hsub : Prod.snd '' B ⊆ ⋃ i : I, Prod.snd '' (U i ∩ B) := by
    rintro _ ⟨q, hqB, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover hqB)
    obtain ⟨hiI, hiU⟩ := mem_iUnion.1 hi
    exact mem_iUnion.2 ⟨⟨i, hiI⟩, ⟨q, ⟨hiU, hqB⟩, rfl⟩⟩
  exact (dimH_mono hsub).trans (by rw [dimH_iUnion]; exact iSup_le fun i => hd i)

theorem isOpen_forall_mem_compact {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
    {K : Set X} (hK : IsCompact K) {R : X × P → Prop}
    (hopen : IsOpen {q | q.1 ∈ K → R q}) :
    IsOpen {p : P | ∀ x ∈ K, R (x, p)} := by
  letI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let B : Set (K × P) := {q | ¬ R (q.1.val, q.2)}
  have hMap : Continuous (fun q : K × P => (q.1.val, q.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have he : B = (fun q : K × P => (q.1.val, q.2)) ⁻¹' {q | q.1 ∈ K → R q}ᶜ := by
    ext q
    simp [B, q.1.property]
  have hc : IsClosed (Prod.snd '' B) := isClosedMap_snd_of_compactSpace _ (he ▸ hopen.isClosed_compl.preimage hMap)
  convert hc.isOpen_compl using 1
  ext p
  change (∀ x ∈ K, R (x, p)) ↔ ¬ ∃ q : K × P, ¬ R (q.1, q.2) ∧ q.2 = p
  constructor
  · rintro h ⟨⟨x, _⟩, hbad, rfl⟩
    exact hbad (h x x.2)
  · intro h x hx
    by_contra hbad
    exact h ⟨(⟨x, hx⟩, p), hbad, rfl⟩

end

section

theorem exists_lt_finset_positive {ι : Type*} (s : Finset ι) {δ : ι → ℝ}
    (hδ : ∀ i, 0 < δ i) : ∃ r > 0, ∀ i ∈ s, r < δ i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, zero_lt_one, by simp⟩
  | insert j s hjs ih =>
    obtain ⟨r, hr, hs⟩ := ih
    refine ⟨min r (δ j / 2), lt_min hr (by linarith [hδ j]), ?_⟩
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact (min_le_right _ _).trans_lt (by linarith [hδ i])
    · exact (min_le_left _ _).trans_lt (hs i hi)

theorem exists_radii_for_compact_overlaps {X ι : Type*} [TopologicalSpace X]
    {S : ι → Set X} (hf : LocallyFinite S) (hc : ∀ i, IsCompact (S i))
    {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i) :
    ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧ ∀ i j, (S i ∩ S j).Nonempty → r i < δ j := by
  classical
  have h (i : ι) : ∃ r > 0, ∀ j, (S i ∩ S j).Nonempty → r < δ j := by
    let F := (hf.finite_nonempty_inter_compact (hc i)).toFinset
    obtain ⟨r, hr, hF⟩ := exists_lt_finset_positive F hδ
    refine ⟨r, hr, fun j hj => hF j ?_⟩
    simpa only [F, Set.Finite.mem_toFinset, Set.mem_setOf_eq, inter_comm] using hj
  choose r hr hsmall using h
  exact ⟨r, hr, hsmall⟩

variable {P : Type*} [NormedAddCommGroup P]

def maskParams (I : Finset ℕ) {n : ℕ} (p : Fin n → P) : Fin n → P :=
  fun i => if i.val ∈ I then p i else 0

theorem exists_radii_for_masked_constraints {X : Type*} [TopologicalSpace X]
    {S : ℕ → Set X} (hS : LocallyFinite S) (hcompact : ∀ i, IsCompact (S i))
    {I : ℕ → Finset ℕ} (hI : ∀ j i, i ∈ I j → (S i ∩ S j).Nonempty)
    (n : ℕ → ℕ) {A : ∀ j, Set (Fin (n j) → P)} (hA : ∀ j, A j ∈ 𝓝 0) :
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ ∀ (p : ℕ → P), (∀ i, ‖p i‖ ≤ r i) →
      ∀ j, maskParams (I j) (fun i : Fin (n j) => p i) ∈ A j := by
  classical
  have hδ (j : ℕ) : ∃ δ > 0, Metric.ball 0 δ ⊆ A j := Metric.mem_nhds_iff.1 (hA j)
  choose δ hδ hsmall using hδ
  obtain ⟨r, hr, hrt⟩ := exists_radii_for_compact_overlaps hS hcompact hδ
  refine ⟨r, hr, fun p hp j => hsmall j ?_⟩
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (hδ j)]
  intro i
  by_cases hi : i.val ∈ I j
  · simpa only [maskParams, if_pos hi] using (hp i).trans_lt (hrt i j (hI j i hi))
  · simp [maskParams, hi, hδ j]

end

section CubicPatches

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold (𝓘(ℝ, G)) ∞ N]

structure CubicPatch (E G M N : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace G N] where
  a : M → ℝ
  c : OpenPartialHomeomorph M E
  β : N → ℝ
  d : OpenPartialHomeomorph N G
  asmooth : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ a
  βsmooth : ContMDiff (𝓘(ℝ, G)) (𝓘(ℝ, ℝ)) ∞ β
  cmax : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M
  dmax : d ∈ IsManifold.maximalAtlas (𝓘(ℝ, G)) ∞ N
  acompact : HasCompactSupport a
  βcompact : HasCompactSupport β
  asupp : tsupport a ⊆ c.source
  βsupp : tsupport β ⊆ d.source
  anonneg : ∀ x, 0 ≤ a x
  βbound : ∀ y, ‖β y‖ ≤ 1

namespace CubicPatch

variable (A : CubicPatch E G M N)

def velocity (x : M) (p : CubicData E G) : G := A.a x • cubicEval p (A.c x)

theorem smooth_velocity :
    ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, CubicData E G))) (𝓘(ℝ, G)) ∞
      (fun q : M × CubicData E G => A.velocity q.1 q.2) := by
  intro q
  by_cases h : q.1 ∈ A.c.source
  · have ha : ContMDiffAt ((𝓘(ℝ, E)).prod (𝓘(ℝ, CubicData E G))) (𝓘(ℝ, ℝ)) ∞
        (fun r : M × CubicData E G => A.a r.1) q :=
      A.asmooth.contMDiffAt.comp q contMDiffAt_fst
    have hc : ContMDiffAt ((𝓘(ℝ, E)).prod (𝓘(ℝ, CubicData E G))) (𝓘(ℝ, E)) ∞
        (fun r : M × CubicData E G => A.c r.1) q :=
      (contMDiffAt_of_mem_maximalAtlas A.cmax h).comp q contMDiffAt_fst
    have hC : ContMDiff ((𝓘(ℝ, CubicData E G)).prod (𝓘(ℝ, E))) (𝓘(ℝ, G)) ∞
        (fun q : CubicData E G × E => cubicEval q.1 q.2) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact contDiff_cubicEval.contMDiff
    exact ha.smul (hC.contMDiffAt.comp q (contMDiffAt_snd.prodMk hc))
  · have hzero : ContMDiffAt ((𝓘(ℝ, E)).prod (𝓘(ℝ, CubicData E G))) (𝓘(ℝ, G)) ∞
        (fun _ : M × CubicData E G => (0 : G)) q := contMDiffAt_const
    apply hzero.congr_of_eventuallyEq
    have hh := isClosed_closure.isOpen_compl.mem_nhds (show q.1 ∉ tsupport A.a from fun hq => h (A.asupp hq))
    filter_upwards [continuous_fst.continuousAt.eventually_mem hh] with r hr
    simp [velocity, image_eq_zero_of_notMem_tsupport hr]

def radius : ℝ := Classical.choose (exists_chartShift_domain A.βcompact A.βsupp A.βbound)

theorem radius_pos : 0 < A.radius :=
  (Classical.choose_spec (exists_chartShift_domain A.βcompact A.βsupp A.βbound)).1

theorem shift_mem_target {v : G} (hv : ‖v‖ < A.radius) {z : N} (hz : z ∈ A.d.source) :
    A.d z + A.β z • v ∈ A.d.target :=
  (Classical.choose_spec (exists_chartShift_domain A.βcompact A.βsupp A.βbound)).2 v hv z hz

def clipBump : ContDiffBump (0 : G) :=
  ⟨A.radius / 4, A.radius / 2, by linarith [A.radius_pos], by linarith [A.radius_pos]⟩

def clip (v : G) : G := A.clipBump v • v

theorem smooth_clip : ContDiff ℝ ∞ A.clip := A.clipBump.contDiff.smul contDiff_id

theorem clip_norm_lt (v : G) : ‖A.clip v‖ < A.radius := by
  by_cases hv : ‖v‖ < A.clipBump.rOut
  · have hb : ‖A.clipBump v‖ ≤ 1 := by
      rw [Real.norm_of_nonneg A.clipBump.nonneg]
      exact A.clipBump.le_one
    rw [clip, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg v) hb).trans_lt
      (hv.trans (by change A.radius / 2 < A.radius; linarith [A.radius_pos]))
  · have hz : A.clipBump v = 0 := A.clipBump.zero_of_le_dist (by rwa [dist_zero_right, ← not_lt])
    simpa [clip, hz] using A.radius_pos

theorem clip_eq {v : G} (hv : ‖v‖ < A.radius / 4) : A.clip v = v := by
  rw [clip, A.clipBump.one_of_mem_closedBall ?_, one_smul]
  exact Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact hv.le)

def update (x : M) (p : CubicData E G) (z : N) : N :=
  chartShift A.d A.β (A.clip (A.velocity x p), z)

theorem smooth_update :
    ContMDiff (((𝓘(ℝ, E)).prod (𝓘(ℝ, CubicData E G))).prod (𝓘(ℝ, G)))
      (𝓘(ℝ, G)) ∞ (fun q : (M × CubicData E G) × N => A.update q.1.1 q.1.2 q.2) := by
  intro q
  have hvel : ContMDiffAt (((𝓘(ℝ, E)).prod (𝓘(ℝ, CubicData E G))).prod (𝓘(ℝ, G)))
      (𝓘(ℝ, G)) ∞ (fun r : (M × CubicData E G) × N => A.velocity r.1.1 r.1.2) q :=
    A.smooth_velocity.contMDiffAt.comp q contMDiffAt_fst
  have hV := A.smooth_clip.contMDiff.contMDiffAt.comp q hvel
  have hq := hV.prodMk (contMDiffAt_snd (p := q))
  exact (contMDiffAt_chartShift A.dmax A.βsmooth A.βsupp _ (A.shift_mem_target (A.clip_norm_lt _))).comp q hq

theorem update_zero (x : M) (z : N) : A.update x 0 z = z := by
  simp [update, velocity, cubicEval_zero, clip, chartShift_zero]

theorem update_of_off_support {x : M} (hx : x ∉ tsupport A.a) (p : CubicData E G) (z : N) :
    A.update x p z = z := by
  simp [update, velocity, image_eq_zero_of_notMem_tsupport hx, clip, chartShift_zero]

theorem update_in_chart {x : M} {p : CubicData E G} {z : N}
    (hz : z ∈ A.d.source) (hb : A.β z = 1) (hv : ‖A.velocity x p‖ < A.radius / 4) :
    A.d (A.update x p z) = A.d z + A.velocity x p := by
  have hw := A.shift_mem_target (A.clip_norm_lt (A.velocity x p)) hz
  rw [update, chartShift_writtenInChart hz hw, hb, one_smul, A.clip_eq hv]

theorem source_of_beta_one {z : N} (hz : A.β z = 1) : z ∈ A.d.source :=
  A.βsupp (subset_closure (show z ∈ Function.support A.β from by simp [Function.mem_support, hz]))

end CubicPatch
end CubicPatches

section PatchFamilies

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold (𝓘(ℝ, G)) ∞ N]

variable (A : ℕ → CubicPatch E G M N) (f : M → N)

abbrev patchSupports (i : ℕ) := tsupport (A i).a

abbrev patchUpdates (i : ℕ) := (A i).update

def finiteCubicFamily (n : ℕ) (q : M × (Fin n → CubicData E G)) : N :=
  patchFold (patchUpdates A) q.1 (prefixParam n q.2) (f q.1) n

def fullCubicFamily (hS : LocallyFinite (patchSupports A)) (x : M)
    (p : ℕ → CubicData E G) : N :=
  stablePatchFold hS (patchUpdates A) x p (f x)

theorem smooth_finiteCubicFamily (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ f) (n : ℕ) :
    ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, Fin n → CubicData E G))) (𝓘(ℝ, G)) ∞
      (finiteCubicFamily A f n) := by
  intro q
  exact contMDiff_patchFold hf (fun i => (A i).smooth_update) n _
    (x := Prod.fst) (p := fun i (q : M × (Fin n → CubicData E G)) => prefixParam n q.2 i)
    contMDiffAt_fst (fun i hi => by
      have h := (contDiff_apply ℝ (CubicData E G) (n := ∞) (⟨i, hi⟩ : Fin n)).contMDiff
      simpa only [prefixParam, dif_pos hi, Function.comp_def] using h.contMDiffAt.comp q contMDiffAt_snd)

theorem smooth_prefixCubicFamily (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ f) (n j : ℕ) :
    ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, Fin n → CubicData E G))) (𝓘(ℝ, G)) ∞
      (fun q : M × (Fin n → CubicData E G) => patchFold (patchUpdates A) q.1
        (prefixParam n q.2) (f q.1) j) := by
  intro q
  refine contMDiff_patchFold hf (fun i => (A i).smooth_update) j _
    (x := Prod.fst) (p := fun i (q : M × (Fin n → CubicData E G)) => prefixParam n q.2 i)
    contMDiffAt_fst (fun i _ => ?_)
  by_cases hi : i < n
  · have h := (contDiff_apply ℝ (CubicData E G) (n := ∞) (⟨i, hi⟩ : Fin n)).contMDiff
    simpa only [prefixParam, dif_pos hi, Function.comp_def] using h.contMDiffAt.comp q contMDiffAt_snd
  · simp only [prefixParam, dif_neg hi]
    exact contMDiffAt_const

theorem fullCubicFamily_eq_finite (hS : LocallyFinite (patchSupports A))
    {x : M} {n : ℕ} (h : ∀ i ≥ n, x ∉ patchSupports A i) (p : ℕ → CubicData E G) :
    fullCubicFamily A f hS x p = finiteCubicFamily A f n (x, restrictParam n p) := by
  rw [fullCubicFamily, stablePatchFold_eq_of_bound hS
    (fun i _ hx p z => (A i).update_of_off_support hx p z) h, finiteCubicFamily]
  exact (patchFold_prefixParam x p (f x) le_rfl).symm

theorem finiteCubicFamily_zero (n : ℕ) (x : M) :
    finiteCubicFamily A f n (x, 0) = f x := by
  have he : prefixParam n (0 : Fin n → CubicData E G) = 0 := by
    funext i
    by_cases hi : i < n <;> simp [prefixParam, hi]
  simpa only [finiteCubicFamily, he] using patchFold_zero (fun i => (A i).update_zero) x (f x) n

theorem fullCubicFamily_zero (hS : LocallyFinite (patchSupports A)) (x : M) :
    fullCubicFamily A f hS x 0 = f x := by
  obtain ⟨n, hn⟩ := exists_patch_bound hS x
  rw [fullCubicFamily_eq_finite A f hS hn, show restrictParam n (0 : ℕ → CubicData E G) = 0 from rfl]
  exact finiteCubicFamily_zero A f n x

theorem smooth_fullCubicHomotopy (hS : LocallyFinite (patchSupports A))
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ f) (p : ℕ → CubicData E G) :
    ContMDiff ((𝓘(ℝ, E)).prod (𝓡∂ 1)) (𝓘(ℝ, G)) ∞
      (fun q : M × Icc (0 : ℝ) 1 => fullCubicFamily A f hS q.1 (q.2.val • p)) := by
  intro q
  obtain ⟨n, U, hU, hqU, hh⟩ := exists_open_neighborhood_patch_bound hS
    (fun _ => isClosed_closure) (K := {q.1}) isCompact_singleton
  let Q (r : M × Icc (0 : ℝ) 1) : M × (Fin n → CubicData E G) :=
    (r.1, r.2.val • restrictParam n p)
  have ht : ContMDiff (𝓡∂ 1) (𝓘(ℝ, ℝ)) ∞ (fun t : Icc (0 : ℝ) 1 => t.val) :=
    contMDiff_subtypeVal_Icc
  have hQ : ContMDiff ((𝓘(ℝ, E)).prod (𝓡∂ 1))
      ((𝓘(ℝ, E)).prod (𝓘(ℝ, Fin n → CubicData E G))) ∞ Q :=
    contMDiff_fst.prodMk ((ht.comp contMDiff_snd).smul contMDiff_const)
  apply ((smooth_finiteCubicFamily A f hf n).comp hQ).contMDiffAt.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually_mem (hU.mem_nhds (hqU (by simp)))] with r hr
  exact fullCubicFamily_eq_finite A f hS (hh _ hr) (r.2.val • p)

end PatchFamilies

theorem exists_nat_cubicCover {n k : ℕ} {M : Type u} {N : Type v}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [Nonempty M]
    [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (n + k))) N]
    [T2Space N] [IsManifold (𝓡 (n + k)) ∞ N] {f : M → N} (hf : Continuous f) :
    ∃ A : ℕ → CubicPatch (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin (n + k))) M N,
      LocallyFinite (patchSupports A) ∧ (∀ x, ∃ i, 0 < (A i).a x) ∧
        ∀ i, MapsTo f (patchSupports A i) (interior {z | (A i).β z = 1}) := by
  classical
  obtain ⟨ι, a, b, hι, hsub⟩ := exists_paired_bump_cover (n := n) (k := k) hf
  let E := EuclideanSpace ℝ (Fin n)
  let G := EuclideanSpace ℝ (Fin (n + k))
  let x₀ : M := Classical.choice inferInstance
  let dummy : CubicPatch E G M N :=
    ⟨0, chartAt E x₀, 0, chartAt G (f x₀), contMDiff_const, contMDiff_const,
      IsManifold.chart_mem_maximalAtlas _, IsManifold.chart_mem_maximalAtlas _,
      (by change IsCompact (tsupport (fun _ : M => (0 : ℝ))); simp),
      (by change IsCompact (tsupport (fun _ : N => (0 : ℝ))); simp),
      by simp, by simp, by simp, by simp⟩
  let B (i : ι) : CubicPatch E G M N :=
    ⟨a i, chartAt E (a.c i), b i, chartAt G (f (a.c i)), (a i).contMDiff, (b i).contMDiff,
      IsManifold.chart_mem_maximalAtlas _, IsManifold.chart_mem_maximalAtlas _,
      (a i).hasCompactSupport, (b i).hasCompactSupport,
      (a i).tsupport_subset_chartAt_source, (b i).tsupport_subset_chartAt_source,
      fun _ => (a i).nonneg, fun z => by rw [Real.norm_of_nonneg (b i).nonneg]; exact (b i).le_one⟩
  letI : Countable ι := hι
  letI : Encodable ι := Encodable.ofCountable ι
  let A (j : ℕ) : CubicPatch E G M N := (Encodable.decode₂ ι j).elim dummy B
  have hA (i : ι) : A (Encodable.encode i) = B i := by simp [A, Encodable.decode₂_encode]
  refine ⟨A, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨U, hU, hfin⟩ := a.locallyFinite.closure x
    refine ⟨U, hU, (hfin.image Encodable.encode).subset ?_⟩
    intro j hj
    cases h : Encodable.decode₂ ι j with
    | none =>
      simpa [patchSupports, A, h, dummy] using hj
    | some i =>
      have hbi : (tsupport (a i) ∩ U).Nonempty := by
        simpa [patchSupports, A, h, B] using hj
      exact ⟨i, hbi, (Encodable.decode₂_eq_some (n := j) (a := i)).1 h⟩
  · intro x
    let i := a.ind x (mem_univ x)
    have he : a i x = 1 := (a.eventuallyEq_one x (mem_univ x)).eq_of_nhds
    exact ⟨Encodable.encode i, by rw [hA]; change 0 < a i x; rw [he]; norm_num⟩
  · intro j
    cases h : Encodable.decode₂ ι j with
    | none => simp [patchSupports, A, h, dummy]
    | some i => simpa [patchSupports, A, h, B] using hsub i



section CubicFamilyStability

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold (𝓘(ℝ, G)) ∞ N]

variable (A : ℕ → CubicPatch E G M N) {f : M → N}

theorem isOpen_forall_mem_compact_of_open {X P : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace P] {K : Set X} (hK : IsCompact K) {R : X × P → Prop}
    (hR : IsOpen {q | R q}) : IsOpen {p : P | ∀ x ∈ K, R (x, p)} := by
  apply isOpen_forall_mem_compact hK
  have he : {q : X × P | q.1 ∈ K → R q} = Prod.fst ⁻¹' Kᶜ ∪ {q | R q} := by
    ext q
    simp [imp_iff_not_or]
  rw [he]
  exact (hK.isClosed.isOpen_compl.preimage continuous_fst).union hR

def CubicWindowGood (A : ℕ → CubicPatch E G M N) (f : M → N)
    (j n : ℕ) (p : Fin n → CubicData E G) : Prop :=
  ∀ x ∈ patchSupports A j,
    Injective (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) (fun y => finiteCubicFamily A f n (y,p)) x) ∧
      patchFold (patchUpdates A) x (prefixParam n p) (f x) j ∈ interior {z | (A j).β z = 1} ∧
      ‖(A j).velocity x (prefixParam n p j)‖ < (A j).radius / 4

theorem cubicWindowGood_mem_nhds
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ f)
    (hinj : ∀ x, Injective (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) f x))
    (hβ : ∀ j, MapsTo f (patchSupports A j) (interior {z | (A j).β z = 1}))
    {j n : ℕ} (hj : j < n) : {p | CubicWindowGood A f j n p} ∈ 𝓝 0 := by
  let P := Fin n → CubicData E G
  have hi := isOpen_mfderiv_slice_injective (smooth_finiteCubicFamily A f hf n)
  have hβo := (isOpen_interior (s := {z : N | (A j).β z = 1})).preimage (smooth_prefixCubicFamily A f hf n j).continuous
  have hvel : Continuous (fun q : M × P => (A j).velocity q.1 (prefixParam n q.2 j)) := by
    have hc : Continuous (fun q : M × P => q.2 ⟨j, hj⟩) := by
      exact (continuous_apply (⟨j, hj⟩ : Fin n)).comp continuous_snd
    simpa only [prefixParam, dif_pos hj, Function.comp_def] using
      (A j).smooth_velocity.continuous.comp (continuous_fst.prodMk hc)
  have hvo := isOpen_lt (continuous_norm.comp hvel)
    (continuous_const (y := (A j).radius / 4))
  have ho : IsOpen {q : M × P |
      Injective (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) (fun y => finiteCubicFamily A f n (y, q.2)) q.1) ∧
      patchFold (patchUpdates A) q.1 (prefixParam n q.2) (f q.1) j ∈ interior {z | (A j).β z = 1} ∧
      ‖(A j).velocity q.1 (prefixParam n q.2 j)‖ < (A j).radius / 4} :=
    hi.inter (hβo.inter hvo)
  refine (isOpen_forall_mem_compact_of_open ((A j).acompact) ho).mem_nhds ?_
  intro x hx
  have he : prefixParam n (0 : P) = 0 := by
    change prefixParam n (0 : Fin n → CubicData E G) = 0
    funext i
    by_cases hi : i < n <;> simp [prefixParam, hi]
  refine ⟨?_, ?_, ?_⟩
  · have hz : (fun y => finiteCubicFamily A f n (y, (0 : P))) = f :=
      funext (finiteCubicFamily_zero A f n)
    rw [hz]
    exact hinj x
  · rw [he, patchFold_zero (fun i => (A i).update_zero)]
    exact hβ j hx
  · simp only [he, Pi.zero_apply, CubicPatch.velocity, cubicEval_zero, smul_zero, norm_zero]
    linarith [(A j).radius_pos]

theorem exists_stable_cubicBox
    (hS : LocallyFinite (patchSupports A)) (hcover : ∀ x, ∃ i, 0 < (A i).a x)
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ f)
    (hinj : ∀ x, Injective (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) f x))
    (hβ : ∀ j, MapsTo f (patchSupports A j) (interior {z | (A j).β z = 1})) :
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧
      ∀ (p : ℕ → CubicData E G), (∀ i, ‖p i‖ ≤ r i) →
        (∀ x, Injective (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) (fun y => fullCubicFamily A f hS y p) x)) ∧
          ∀ j x, x ∈ patchSupports A j →
            patchFold (patchUpdates A) x p (f x) j ∈ interior {z | (A j).β z = 1} ∧
              ‖(A j).velocity x (p j)‖ < (A j).radius / 4 := by
  classical
  have hc : ∀ j, IsCompact (patchSupports A j) := fun j => (A j).acompact
  choose I U hU hSU hI hoff using fun j =>
    locallyFinite_compact_window hS (fun _ => isClosed_closure) (hc j)
  let n (j : ℕ) := max ((I j).sup (fun i : ℕ => i)) j + 1
  have hj (j : ℕ) : j < n j := Nat.lt_succ_of_le (le_max_right _ _)
  have hin {j i : ℕ} (hi : i ∈ I j) : i < n j :=
    Nat.lt_succ_of_le ((Finset.le_sup (f := fun i : ℕ => i) hi).trans (le_max_left _ _))
  obtain ⟨r, hr, hsmall⟩ := exists_radii_for_masked_constraints (P := CubicData E G) hS hc
    (fun j i hi => (hI j i).1 hi) n
    (A := fun j => {p | CubicWindowGood A f j (n j) p})
    (fun j => cubicWindowGood_mem_nhds A hf hinj hβ (hj j))
  refine ⟨r, hr, fun p hp => ?_⟩
  let b (j : ℕ) := maskParams (I j) (restrictParam (n j) p)
  have hb (j : ℕ) : CubicWindowGood A f j (n j) (b j) := hsmall p hp j
  have he {j x} (hx : x ∈ U j) {s : ℕ} (hs : s ≤ n j) :
      patchFold (patchUpdates A) x p (f x) s =
      patchFold (patchUpdates A) x (prefixParam (n j) (b j)) (f x) s := by
    apply patchFold_congr_of_support (S := patchSupports A)
      (fun i _ h p z => (A i).update_of_off_support h p z)
    intro i hi hxS
    have hiI : i ∈ I j := by
      by_contra hni
      exact hoff j x hx i hni hxS
    simp [prefixParam, hi.trans_le hs, b, maskParams, hiI, restrictParam]
  refine ⟨fun x => ?_, fun j x hx => ?_⟩
  · obtain ⟨j, hjx⟩ := hcover x
    have hx : x ∈ patchSupports A j := subset_closure (ne_of_gt hjx)
    have hloc : (fun y => fullCubicFamily A f hS y p) =ᶠ[𝓝 x]
        fun y => finiteCubicFamily A f (n j) (y, b j) := by
      filter_upwards [(hU j).mem_nhds (hSU j hx)] with y hy
      rw [fullCubicFamily, stablePatchFold_eq_of_bound hS
        (fun i _ h p z => (A i).update_of_off_support h p z)
        (fun i hi => hoff j y hy i (fun hiI => (not_lt_of_ge hi) (hin hiI)))]
      exact he hy le_rfl
    rw [Filter.EventuallyEq.mfderiv_eq hloc]
    exact (hb j x hx).1
  · have hjI : j ∈ I j := (hI j j).2 ⟨x, hx, hx⟩
    have hparam : prefixParam (n j) (b j) j = p j := by
      simp [prefixParam, hj j, b, maskParams, hjI, restrictParam]
    rw [he (hSU j hx) (hj j).le, ← hparam]
    exact (hb j x hx).2

end CubicFamilyStability

section FinitePairDensity

open scoped ENNReal

variable {m : ℕ} {E P G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [SecondCountableTopology M] [TopologicalSpace N] [ChartedSpace G N] [IsManifold (𝓘(ℝ, G)) ∞ N]
  {f : M × P → N} (e : G ≃L[ℝ] (Fin (m + 1) → ℝ))

def PairJetRegular (f : M × P → N) (x y : M) (p : P) : Prop :=
  ∃ (c c' : OpenPartialHomeomorph M E) (d : OpenPartialHomeomorph N G),
    c ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M ∧
    c' ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M ∧
    d ∈ IsManifold.maximalAtlas (𝓘(ℝ, G)) ∞ N ∧
    x ∈ c.source ∧ y ∈ c'.source ∧
    f (x, p) ∈ d.source ∧ f (y, p) ∈ d.source ∧
    Surjective (parameterFDeriv (firstJet (e ∘ pairFamilyDifference f c c' d)) ((c x, c' y), p))

theorem dimH_badPair_projection
    (hf : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, P))) (𝓘(ℝ, G)) ∞ f)
    {B : Set ((M × M) × P)}
    (hbad : ∀ q ∈ B, ¬ GoodPair (E := E) (G := G) (fun x => f (x, q.2)) q.1.1 q.1.2)
    (hreg : ∀ q ∈ B, PairJetRegular (E := E) e f q.1.1 q.1.2 q.2) :
    dimH (Prod.snd '' B) ≤ (finrank ℝ P - 1 : ℕ) := by
  apply projected_bad_dimH_of_local
  intro q hq
  obtain ⟨c, c', d, hc, hc', hd, hx, hy, hz, hw, hsurj⟩ := hreg q hq
  let Ω := pairFamilyDomain f c c' d
  let g := e ∘ pairFamilyDifference f c c' d
  let J := firstJet g
  have hΩ : IsOpen Ω := isOpen_pairFamilyDomain hf.continuous
  have hg : ContDiffOn ℝ ∞ g Ω :=
    e.contDiff.comp_contDiffOn (contDiffOn_pairFamilyDifference hf hc hc' hd)
  have hJ : ContDiffOn ℝ ∞ J Ω := ContDiffOn.firstJet hg hΩ
  let S := Ω ∩ {r | Surjective (parameterFDeriv J r)}
  have hS : IsOpen S :=
    (ContDiffOn.parameterFDeriv hJ hΩ).continuousOn.isOpen_inter_preimage hΩ
      isOpen_surjective_linear_map
  let C (r : (M × M) × P) : (E × E) × P := ((c r.1.1, c' r.1.2), r.2)
  let V := {r : (M × M) × P | r.1.1 ∈ c.source ∧ r.1.2 ∈ c'.source}
  have hV : IsOpen V :=
    (c.open_source.preimage (continuous_fst.comp continuous_fst)).inter
      (c'.open_source.preimage (continuous_snd.comp continuous_fst))
  have hC : ContinuousOn C V :=
    ((c.continuousOn.comp (continuous_fst.comp continuous_fst).continuousOn (fun _ hr => hr.1)).prodMk
      (c'.continuousOn.comp (continuous_snd.comp continuous_fst).continuousOn (fun _ hr => hr.2))).prodMk
      continuous_snd.continuousOn
  let U := V ∩ C ⁻¹' S
  have hU := hC.isOpen_inter_preimage hV hS
  have hqS : C q ∈ S := ⟨pairFamilyDomain_of_source hx hy hz hw, hsurj⟩
  refine ⟨U, hU, ⟨⟨hx, hy⟩, hqS⟩, ?_⟩
  have hJsurj (r : (E × E) × P) (hr : r ∈ S) :
      Surjective (fderiv ℝ (fun p => J (r.1, p)) r.2) := by
    rw [← DifferentiableAt.parameterFDeriv_eq
      (((hJ _ hr.1).contDiffAt (hΩ.mem_nhds hr.1)).differentiableAt (by simp))]
    exact hr.2
  refine (dimH_mono ?_).trans (bad_jet_family_dimH hS (hJ.mono inter_subset_left) hJsurj)
  rintro _ ⟨r, ⟨hr, hb⟩, rfl⟩
  have hrx : r.1.1 ∈ c.source := hr.1.1
  have hry : r.1.2 ∈ c'.source := hr.1.2
  have hrΩ : C r ∈ Ω := hr.2.1
  have hrz : f (r.1.1, r.2) ∈ d.source := by
    simpa only [C, c.left_inv hrx] using hrΩ.1.2
  have hrw : f (r.1.2, r.2) ∈ d.source := by
    simpa only [C, c'.left_inv hry] using hrΩ.2.2
  have hfailure : ¬ (pairFamilyDifference f c c' d (C r) = 0 →
      Surjective (spatialFDeriv (pairFamilyDifference f c c' d) (C r))) :=
    fun h => hbad r hb ((goodPair_iff_chartFamily hf hc hc' hd hrx hry hrz hrw).2 h)
  obtain ⟨hzero, hfail⟩ := Classical.not_imp.mp hfailure
  have hdf := ((((contDiffOn_pairFamilyDifference hf hc hc' hd) _ hrΩ).contDiffAt
    (hΩ.mem_nhds hrΩ)).differentiableAt (by simp))
  have hchain : spatialFDeriv g (C r) =
      (e : G →L[ℝ] (Fin (m + 1) → ℝ)).comp (spatialFDeriv (pairFamilyDifference f c c' d) (C r)) := by
    change (fderiv ℝ g (C r)).comp _ = _
    rw [show fderiv ℝ g (C r) = (e : G →L[ℝ] (Fin (m+1) → ℝ)).comp _ from
      (e.hasFDerivAt.comp (C r) hdf.hasFDerivAt).fderiv]
    rfl
  refine ⟨(c r.1.1, c' r.1.2), hr.2, ?_, ?_⟩
  · change e (pairFamilyDifference f c c' d (C r)) = 0
    rw [hzero, map_zero]
  · rw [show J (C r) = firstJet g (C r) from rfl, firstJet_pi, hchain]
    exact fun h => hfail (fun z => let ⟨w, he⟩ := h (e z); ⟨w, e.injective he⟩)

end FinitePairDensity

section StageJets

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold (𝓘(ℝ, G)) ∞ N]

theorem CubicPatch.smooth_velocity_slice (A : CubicPatch E G M N) (p : CubicData E G) :
    ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ (fun x => A.velocity x p) :=
  contMDiff_slice A.smooth_velocity p

theorem CubicPatch.velocity_add_smul (A : CubicPatch E G M N) (x : M)
    (p q : CubicData E G) (r : ℝ) :
    A.velocity x (p + r • q) = A.velocity x p + r • A.velocity x q := by
  simp only [CubicPatch.velocity, cubicEval_add, cubicEval_smul, smul_add, smul_comm (A.a x) r]

theorem CubicPatch.zero_velocity_source_jet (A : CubicPatch E G M N)
    {c : OpenPartialHomeomorph M E} (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M)
    {x : M} (hx : x ∈ c.source) (h : A.a x = 0) (p : CubicData E G) :
    HasFDerivAt (fun u => A.velocity (c.symm u) p) (0 : E →L[ℝ] G) (c x) := by
  have hca := contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hx)
  by_cases hxA : x ∈ A.c.source
  · let a : E → ℝ := A.a ∘ c.symm
    let b : E → E := A.c ∘ c.symm
    have ha : DifferentiableAt ℝ a (c x) :=
      ((A.asmooth.contMDiffAt.comp (c x) hca).contDiffAt).differentiableAt (by simp)
    have hb : DifferentiableAt ℝ b (c x) := by
      have hxc : c.symm (c x) ∈ A.c.source := by rwa [c.left_inv hx]
      exact ((contMDiffAt_of_mem_maximalAtlas A.cmax hxc).comp (c x) hca).contDiffAt.differentiableAt (by simp)
    have hav : a (c x) = 0 := by simpa [a, c.left_inv hx] using h
    have hl : IsLocalMin a (c x) := (show IsMinOn a univ (c x) from fun u _ => hav ▸ A.anonneg _).isLocalMin (by simp)
    have hda := hl.hasFDerivAt_eq_zero ha.hasFDerivAt
    have hv := ha.hasFDerivAt.smul ((cubicEval_differentiable p (b (c x))).hasFDerivAt.comp (c x) hb.hasFDerivAt)
    rw [hda, hav] at hv
    change HasFDerivAt (fun u => A.velocity (c.symm u) p) _ (c x) at hv
    simpa using hv
  · have hu : c.symm (c x) ∈ (tsupport A.a)ᶜ := by
      rw [c.left_inv hx]
      exact fun hS => hxA (A.asupp hS)
    have hcl := isClosed_closure.isOpen_compl.mem_nhds hu
    apply (hasFDerivAt_const (0 : G) (c x)).congr_of_eventuallyEq
    filter_upwards [(c.continuousAt_symm (c.map_source hx)).eventually_mem hcl] with u hu
    simp [CubicPatch.velocity, image_eq_zero_of_notMem_tsupport hu]

theorem CubicPatch.update_jet_eq (A : CubicPatch E G M N)
    {s : E → M} {z z' : E → N} {u : E} {p p' : CubicData E G}
    {D : E →L[ℝ] G} {L : E →L[ℝ] G}
    (hv : HasFDerivAt (fun t => A.velocity (s t) p) D u)
    (hv' : HasFDerivAt (fun t => A.velocity (s t) p') D u)
    (he : A.velocity (s u) p = A.velocity (s u) p')
    (hz : HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, G)) z u L)
    (hz' : HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, G)) z' u L) (hzz : z u = z' u) :
    A.update (s u) p (z u) = A.update (s u) p' (z' u) ∧
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) (fun t => A.update (s t) p (z t)) u =
      mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) (fun t => A.update (s t) p' (z' t)) u := by
  let B : G × N → N := fun t => chartShift A.d A.β (A.clip t.1, t.2)
  let w : E → G × N := fun t => (A.velocity (s t) p, z t)
  let w' : E → G × N := fun t => (A.velocity (s t) p', z' t)
  have hB (v : G × N) : ContMDiffAt ((𝓘(ℝ, G)).prod (𝓘(ℝ, G))) (𝓘(ℝ, G)) ∞ B v :=
    (contMDiffAt_chartShift A.dmax A.βsmooth A.βsupp _ (A.shift_mem_target (A.clip_norm_lt v.1))).comp v
      ((A.smooth_clip.contMDiff.contMDiffAt.comp v contMDiffAt_fst).prodMk contMDiffAt_snd)
  have hw : HasMFDerivAt (𝓘(ℝ, E)) ((𝓘(ℝ, G)).prod (𝓘(ℝ, G))) w u (D.prod L) :=
    hv.hasMFDerivAt.prodMk hz
  have hw' : HasMFDerivAt (𝓘(ℝ, E)) ((𝓘(ℝ, G)).prod (𝓘(ℝ, G))) w' u (D.prod L) :=
    hv'.hasMFDerivAt.prodMk hz'
  have hwe : w u = w' u := Prod.ext he hzz
  refine ⟨congrArg B hwe, ?_⟩
  change mfderiv _ _ (B ∘ w) u = mfderiv _ _ (B ∘ w') u
  rw [((hB _).mdifferentiableAt (by simp)).hasMFDerivAt.comp u hw |>.mfderiv,
    ((hB _).mdifferentiableAt (by simp)).hasMFDerivAt.comp u hw' |>.mfderiv, hwe]

theorem CubicPatch.update_jet_id (A : CubicPatch E G M N)
    {s : E → M} {z : E → N} {u : E} {p : CubicData E G} {L : E →L[ℝ] G}
    (hv : HasFDerivAt (fun t => A.velocity (s t) p) (0 : E →L[ℝ] G) u)
    (he : A.velocity (s u) p = 0)
    (hz : HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, G)) z u L) :
    A.update (s u) p (z u) = z u ∧
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) (fun t => A.update (s t) p (z t)) u = L := by
  have hzero : (fun t => A.velocity (s t) (0 : CubicData E G)) = fun _ => (0 : G) := by
    funext t
    simp [CubicPatch.velocity, cubicEval_zero]
  have hv' : HasFDerivAt (fun t => A.velocity (s t) (0 : CubicData E G)) (0 : E →L[ℝ] G) u := by
    rw [hzero]
    exact hasFDerivAt_const _ _
  obtain ⟨hval, hder⟩ := A.update_jet_eq hv hv' (he.trans (show A.velocity (s u) 0 = 0 from congrFun hzero u).symm)
    hz hz rfl
  have hfun : (fun t => A.update (s t) (0 : CubicData E G) (z t)) = z :=
    funext fun t => A.update_zero (s t) (z t)
  rw [hfun, hz.mfderiv] at hder
  exact ⟨hval.trans (A.update_zero _ _), hder⟩

end StageJets

end ImmersionPerturbation

namespace ImmersionPerturbation

section PerturbStage

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold (𝓘(ℝ, G)) ∞ N]

variable (A : ℕ → CubicPatch E G M N) {f : M → N}

abbrev cubicStage (A : ℕ → CubicPatch E G M N) (f : M → N)
    (j : ℕ) (p : ℕ → CubicData E G) (x : M) : N :=
  patchFold (patchUpdates A) x p (f x) j

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem cubicStage_succ (i : ℕ) (p : ℕ → CubicData E G) :
    cubicStage A f (i + 1) p = fun x => (A i).update x (p i) (cubicStage A f i p x) := rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem smooth_cubicStage_slice (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ f)
    (j : ℕ) (p : ℕ → CubicData E G) :
    ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ (cubicStage A f j p) := by
  have he : cubicStage A f j p = fun x => finiteCubicFamily A f j (x, restrictParam j p) := by
    funext x
    exact (patchFold_prefixParam x p (f x) le_rfl).symm
  rw [he]
  exact contMDiff_slice (smooth_finiteCubicFamily A f hf j) _

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem cubicStage_jet_after_zeroes
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ f)
    {c : OpenPartialHomeomorph M E} (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M)
    {x : M} (hx : x ∈ c.source) {j n : ℕ} (hjn : j ≤ n)
    (hzero : ∀ i, j ≤ i → i < n → (A i).a x = 0) (p : ℕ → CubicData E G) :
    cubicStage A f n p x = cubicStage A f j p x ∧
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) (cubicStage A f n p ∘ c.symm) (c x) =
      mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) (cubicStage A f j p ∘ c.symm) (c x) := by
  induction n, hjn using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ i hji ih =>
    have hx0 := hzero i hji (Nat.lt_succ_self i)
    have hvel := (A i).zero_velocity_source_jet hc hx hx0 (p i)
    have hv : (A i).velocity (c.symm (c x)) (p i) = 0 := by
      simp [c.left_inv hx, CubicPatch.velocity, hx0]
    have hz := (((smooth_cubicStage_slice A hf i p).contMDiffAt.comp (c x)
      (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hx))).mdifferentiableAt
        (by simp)).hasMFDerivAt
    obtain ⟨hval, hder⟩ := (A i).update_jet_id hvel hv hz
    obtain ⟨he, hd⟩ := ih (fun k hk hj => hzero k hk (Nat.lt_succ_of_lt hj))
    have hval' : cubicStage A f (i + 1) p x = cubicStage A f i p x := by
      rw [cubicStage_succ A (f := f)]
      simpa only [Function.comp_apply, c.left_inv hx] using hval
    exact ⟨hval'.trans he, hder.trans hd⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem cubicStage_jet_eq_after
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ f)
    {c : OpenPartialHomeomorph M E} (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M)
    {x : M} (hx : x ∈ c.source) {j n : ℕ} (hjn : j ≤ n)
    {p q : ℕ → CubicData E G} (hpq : ∀ i ≥ j, p i = q i)
    (he : cubicStage A f j p x = cubicStage A f j q x)
    (hd : mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) (cubicStage A f j p ∘ c.symm) (c x) =
      mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) (cubicStage A f j q ∘ c.symm) (c x)) :
    cubicStage A f n p x = cubicStage A f n q x ∧
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) (cubicStage A f n p ∘ c.symm) (c x) =
      mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) (cubicStage A f n q ∘ c.symm) (c x) := by
  induction n, hjn using Nat.le_induction with
  | base => exact ⟨he, hd⟩
  | succ i hji ih =>
    obtain ⟨hi, hdi⟩ := ih
    have hs := contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hx)
    have hz := (((smooth_cubicStage_slice A hf i p).contMDiffAt.comp (c x) hs).mdifferentiableAt
      (by simp)).hasMFDerivAt
    have hz' := (((smooth_cubicStage_slice A hf i q).contMDiffAt.comp (c x) hs).mdifferentiableAt
      (by simp)).hasMFDerivAt
    rw [← hdi] at hz'
    have hv := (((A i).smooth_velocity_slice (p i)).contMDiffAt.comp (c x) hs).contDiffAt
    have hv' := (hv.differentiableAt (by simp)).hasFDerivAt
    have hy : (cubicStage A f i p ∘ c.symm) (c x) = (cubicStage A f i q ∘ c.symm) (c x) := by
      simpa only [Function.comp_apply, c.left_inv hx] using hi
    have h := (A i).update_jet_eq hv' hv' rfl hz hz' hy
    have hp' := cubicStage_succ A (f := f) i p
    have hq' : cubicStage A f (i + 1) q = fun x => (A i).update x (p i) (cubicStage A f i q x) := by
      rw [cubicStage_succ A (f := f), ← hpq i hji]
    refine ⟨?_, ?_⟩
    · rw [hp', hq']
      simpa only [Function.comp_apply, c.left_inv hx] using h.1
    · let D (g : M → N) : E →L[ℝ] G :=
        mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) (g ∘ c.symm) (c x)
      exact (congrArg D hp').trans (h.2.trans (congrArg D hq').symm)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem cubicStage_jet_update_one
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ f)
    {c : OpenPartialHomeomorph M E} (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M)
    {x : M} (hx : x ∈ c.source) {j n : ℕ} (hjn : j < n)
    {p q : ℕ → CubicData E G}
    (hbefore : ∀ i < j, p i = q i) (hafter : ∀ i > j, p i = q i)
    {D : E →L[ℝ] G}
    (hv : HasFDerivAt (fun u => (A j).velocity (c.symm u) (p j)) D (c x))
    (hv' : HasFDerivAt (fun u => (A j).velocity (c.symm u) (q j)) D (c x))
    (he : (A j).velocity x (p j) = (A j).velocity x (q j)) :
    cubicStage A f n p x = cubicStage A f n q x ∧
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) (cubicStage A f n p ∘ c.symm) (c x) =
      mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) (cubicStage A f n q ∘ c.symm) (c x) := by
  have hq : cubicStage A f j p = cubicStage A f j q := by
    funext y
    exact patchFold_congr hbefore
  have hs := contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hx)
  have hz := (((smooth_cubicStage_slice A hf j p).contMDiffAt.comp (c x) hs).mdifferentiableAt
    (by simp)).hasMFDerivAt
  let L : E →L[ℝ] G := mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) (cubicStage A f j p ∘ c.symm) (c x)
  have hz' : HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, G)) (cubicStage A f j q ∘ c.symm) (c x) L := by
    have hEq : (cubicStage A f j q ∘ c.symm) =ᶠ[𝓝 (c x)] (cubicStage A f j p ∘ c.symm) :=
      Filter.Eventually.of_forall fun u => (congrFun hq (c.symm u)).symm
    exact hz.congr_of_eventuallyEq hEq
  have hval : (A j).velocity (c.symm (c x)) (p j) = (A j).velocity (c.symm (c x)) (q j) := by
    rwa [c.left_inv hx]
  obtain ⟨h₁, h₂⟩ := (A j).update_jet_eq hv hv' hval (L := L) hz hz' (congrFun (congrArg (· ∘ c.symm) hq) _)
  exact cubicStage_jet_eq_after A hf hc hx hjn (fun i hi => hafter i hi)
    (by
      rw [cubicStage_succ A (f := f) j p, cubicStage_succ A (f := f) j q]
      simpa only [Function.comp_apply, c.left_inv hx] using h₁) h₂

end PerturbStage
section ActiveStage

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold (𝓘(ℝ, G)) ∞ N]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem CubicPatch.update_mem_source (A : CubicPatch E G M N)
    {x : M} {p : CubicData E G} {z : N} (hz : z ∈ A.d.source) :
    A.update x p z ∈ A.d.source := by
  have hw := A.shift_mem_target (A.clip_norm_lt (A.velocity x p)) hz
  simpa only [CubicPatch.update, chartShift, if_pos (And.intro hz hw)] using A.d.map_target hw

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem CubicPatch.eventually_update_in_chart (A : CubicPatch E G M N)
    {s : E → M} {z : E → N} {u : E} {p : CubicData E G}
    (hz : ContinuousAt z u) (hs : ContinuousAt s u)
    (hβ : z u ∈ interior {z | A.β z = 1})
    (hv : ‖A.velocity (s u) p‖ < A.radius / 4) :
    (fun v => A.d (A.update (s v) p (z v))) =ᶠ[𝓝 u]
      (fun v => A.d (z v) + A.velocity (s v) p) := by
  have hvc : ContinuousAt (fun v => A.velocity (s v) p) u :=
    (A.smooth_velocity_slice p).continuous.continuousAt.comp hs
  filter_upwards [hz.eventually_mem (isOpen_interior.mem_nhds hβ),
    hvc.norm.eventually_lt continuousAt_const hv] with v hvβ hv'
  have hb : A.β (z v) = 1 := (interior_subset (s := {z : N | A.β z = 1})) hvβ
  exact A.update_in_chart (A.source_of_beta_one hb) hb hv'

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem CubicPatch.exists_velocity_source_jets (A : CubicPatch E G M N)
    {c : OpenPartialHomeomorph M E} (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M)
    {x y : M} (hx : 0 < A.a x) (hy : y ∈ c.source) (hxy : x ≠ y)
    (b : G) (D : E →L[ℝ] G) :
    ∃ p : CubicData E G, A.velocity x p = b ∧
      HasFDerivAt (fun u => A.velocity (A.c.symm u) p) D (A.c x) ∧
      A.velocity y p = 0 ∧ HasFDerivAt (fun u => A.velocity (c.symm u) p) (0 : E →L[ℝ] G) (c y) := by
  have hxs : x ∈ A.c.source := A.asupp (subset_closure (ne_of_gt hx))
  let a : E → ℝ := A.a ∘ A.c.symm
  have ha {z : M} (hz : z ∈ A.c.source) : DifferentiableAt ℝ a (A.c z) :=
    ((A.asmooth.contMDiffAt.comp (A.c z)
      (contMDiffAt_symm_of_mem_maximalAtlas A.cmax (A.c.map_source hz))).contDiffAt).differentiableAt (by simp)
  have hax : a (A.c x) ≠ 0 := by simpa [a, A.c.left_inv hxs] using ne_of_gt hx
  have hchart {p : CubicData E G} {z : M} (hz : z ∈ A.c.source) :
      (fun u => A.velocity (A.c.symm u) p) =ᶠ[𝓝 (A.c z)] fun u => a u • cubicEval p u := by
    filter_upwards [A.c.open_target.mem_nhds (A.c.map_source hz)] with u hu
    simp [CubicPatch.velocity, a, A.c.right_inv hu]
  by_cases hys : y ∈ A.c.source
  · obtain ⟨p, hv, hd, hv', hd'⟩ := weighted_cubic_exists_firstJets
        (fun he => hxy (A.c.injOn hxs hys he)) hax (ha hxs) (ha hys) b D
    refine ⟨p, by simpa [CubicPatch.velocity, a, A.c.left_inv hxs] using hv,
      hd.congr_of_eventuallyEq (hchart hxs),
      by simpa [CubicPatch.velocity, a, A.c.left_inv hys] using hv', ?_⟩
    let T : E → E := A.c ∘ c.symm
    have hcs := contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hy)
    have hys' : c.symm (c y) ∈ A.c.source := by rwa [c.left_inv hy]
    have hT : DifferentiableAt ℝ T (c y) :=
      ((contMDiffAt_of_mem_maximalAtlas A.cmax hys').comp (c y) hcs).contDiffAt.differentiableAt (by simp)
    have hz : HasFDerivAt (fun u => A.velocity (A.c.symm u) p) (0 : E →L[ℝ] G) (T (c y)) := by
      simpa [T, c.left_inv hy] using hd'.congr_of_eventuallyEq (hchart hys)
    have hzz := hz.comp (c y) hT.hasFDerivAt
    rw [ContinuousLinearMap.zero_comp] at hzz
    apply hzz.congr_of_eventuallyEq
    filter_upwards [hcs.continuousAt.eventually_mem (A.c.open_source.mem_nhds hys')] with u hu
    simp [T, A.c.left_inv hu]
  · let L : E →L[ℝ] G := (a (A.c x))⁻¹ • (D - (fderiv ℝ a (A.c x)).smulRight ((a (A.c x))⁻¹ • b))
    let B : G := (a (A.c x))⁻¹ • b
    let p : CubicData E G := ((B - L (A.c x), L), 0, 0)
    have hp (u : E) : cubicEval p u = (B - L (A.c x)) + L u := by
      simp [p, cubicEval, affineEval, add_comm]
    have hp0 : cubicEval p (A.c x) = B := by rw [hp, sub_add_cancel]
    have hpD : HasFDerivAt (cubicEval p) L (A.c x) := by
      exact (L.hasFDerivAt (x := A.c x)).const_add (B - L (A.c x)) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u => hp u)
    have hB : a (A.c x) • B = b := by
      simp [B, smul_smul, mul_inv_cancel₀ hax]
    have hL : a (A.c x) • L = D - (fderiv ℝ a (A.c x)).smulRight B := by
      simp [L, B, smul_smul, mul_inv_cancel₀ hax]
    have hder := (ha hxs).hasFDerivAt.smul hpD
    rw [hp0, hL, sub_add_cancel] at hder
    have hoy : y ∉ tsupport A.a := fun h => hys (A.asupp h)
    have hay : A.a y = 0 := image_eq_zero_of_notMem_tsupport hoy
    refine ⟨p, ?_, hder.congr_of_eventuallyEq (hchart hxs), by simp [CubicPatch.velocity, hay],
      A.zero_velocity_source_jet hc hy hay p⟩
    simpa [CubicPatch.velocity, a, A.c.left_inv hxs] using
      (show a (A.c x) • cubicEval p (A.c x) = b by rwa [hp0])

end ActiveStage
section ActiveLine

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold (𝓘(ℝ, G)) ∞ N]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem CubicPatch.eventually_active_line (A : CubicPatch E G M N)
    {x : M} (hx : x ∈ A.c.source) {z : E → N}
    (hz : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ z (A.c x))
    (hβ : z (A.c x) ∈ interior {z | A.β z = 1})
    {p q : CubicData E G} (hv : ‖A.velocity x p‖ < A.radius / 4)
    {b : G} {D : E →L[ℝ] G} (hval : A.velocity x q = b)
    (hder : HasFDerivAt (fun u => A.velocity (A.c.symm u) q) D (A.c x)) :
    ∀ᶠ r : ℝ in 𝓝 0,
      (A.update x (p + r • q) (z (A.c x))) ∈ A.d.source ∧
      A.d (A.update x (p + r • q) (z (A.c x))) =
        A.d (A.update x p (z (A.c x))) + r • b ∧
      fderiv ℝ (fun u => A.d (A.update (A.c.symm u) (p + r • q) (z u))) (A.c x) =
        fderiv ℝ (fun u => A.d (A.update (A.c.symm u) p (z u))) (A.c x) + r • D := by
  have hb : A.β (z (A.c x)) = 1 := (interior_subset (s := {z : N | A.β z = 1})) hβ
  have hzs := A.source_of_beta_one hb
  have hs := contMDiffAt_symm_of_mem_maximalAtlas A.cmax (A.c.map_source hx)
  have hvp : DifferentiableAt ℝ (fun u => A.velocity (A.c.symm u) p) (A.c x) :=
    ((A.smooth_velocity_slice p).contMDiffAt.comp (A.c x) hs).contDiffAt.differentiableAt (by simp)
  have hdz : DifferentiableAt ℝ (A.d ∘ z) (A.c x) :=
    ((contMDiffAt_of_mem_maximalAtlas A.dmax hzs).comp (A.c x) hz).contDiffAt.differentiableAt (by simp)
  have hsmall : ∀ᶠ r : ℝ in 𝓝 0, ‖A.velocity x (p + r • q)‖ < A.radius / 4 := by
    have hc : Continuous (fun r : ℝ => A.velocity x (p + r • q)) := by
      simp only [A.velocity_add_smul]
      fun_prop
    have h0 : ‖A.velocity x (p + (0 : ℝ) • q)‖ < A.radius / 4 := by
      rw [A.velocity_add_smul, zero_smul, add_zero]
      exact hv
    exact hc.continuousAt.norm.eventually_lt continuousAt_const h0
  have h₀ := A.eventually_update_in_chart (p := p) hz.continuousAt hs.continuousAt hβ (by rwa [A.c.left_inv hx])
  filter_upwards [hsmall] with r hr
  have h₁ := A.eventually_update_in_chart (p := p + r • q) hz.continuousAt hs.continuousAt hβ (by rwa [A.c.left_inv hx])
  refine ⟨A.update_mem_source hzs, ?_, ?_⟩
  · rw [A.update_in_chart hzs hb hr, A.update_in_chart hzs hb hv, A.velocity_add_smul, hval, add_assoc]
  · rw [h₁.fderiv_eq, h₀.fderiv_eq]
    simp only [A.velocity_add_smul]
    have h := hdz.hasFDerivAt.add (hvp.hasFDerivAt.add (hder.const_smul r))
    have h' := hdz.hasFDerivAt.add hvp.hasFDerivAt
    have he : fderiv ℝ (fun v => A.d (z v) + A.velocity (A.c.symm v) p) (A.c x) =
        fderiv ℝ (A.d ∘ z) (A.c x) +
          fderiv ℝ (fun v => A.velocity (A.c.symm v) p) (A.c x) := h'.fderiv
    exact h.fderiv.trans (by rw [he, add_assoc])

end ActiveLine
section JetFormula

variable {m : ℕ} {E P G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold (𝓘(ℝ, G)) ∞ N]
  {f : M × P → N} (e : G ≃L[ℝ] (Fin (m + 1) → ℝ))
  {c c' : OpenPartialHomeomorph M E} {d : OpenPartialHomeomorph N G}

def PairJetFromSlices (e : G ≃L[ℝ] (Fin (m + 1) → ℝ))
    (L₁ L₂ : E →L[ℝ] G) (v₁ v₂ : G) : AffineParameters (E × E) (m + 1) :=
  (fun i : Fin (m + 1) => (ContinuousLinearMap.proj i).comp ((e : G →L[ℝ] (Fin (m + 1) → ℝ)).comp
    (L₁.comp (ContinuousLinearMap.fst ℝ E E) - L₂.comp (ContinuousLinearMap.snd ℝ E E))),
    e (v₁ - v₂))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem firstJet_pairFamily [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    {p : P} {x y : M} (hx : x ∈ c.source) (hy : y ∈ c'.source)
    (hF : ContDiffOn ℝ ∞ (e ∘ pairFamilyDifference f c c' d) (pairFamilyDomain f c c' d))
    (hopen : IsOpen (pairFamilyDomain f c c' d))
    (hz : f (x, p) ∈ d.source) (hw : f (y, p) ∈ d.source)
    {L₁ L₂ : E →L[ℝ] G}
    (h₁ : HasFDerivAt (fun u => d (f (c.symm u, p))) L₁ (c x))
    (h₂ : HasFDerivAt (fun u => d (f (c'.symm u, p))) L₂ (c' y)) :
    firstJet (e ∘ pairFamilyDifference f c c' d) ((c x, c' y), p) =
      PairJetFromSlices e L₁ L₂ (d (f (x,p))) (d (f (y,p))) := by
  have hq := pairFamilyDomain_of_source hx hy hz hw
  have hD := (((hF _ hq).contDiffAt (hopen.mem_nhds hq)).differentiableAt (by simp))
  have h := e.hasFDerivAt.comp (c x, c' y)
    ((h₁.comp (c x, c' y) hasFDerivAt_fst).sub (h₂.comp (c x, c' y) hasFDerivAt_snd))
  have he :
      spatialFDeriv (e ∘ pairFamilyDifference f c c' d) ((c x, c' y), p) =
        (e : G →L[ℝ] (Fin (m + 1) → ℝ)).comp
          (L₁.comp (ContinuousLinearMap.fst ℝ E E) - L₂.comp (ContinuousLinearMap.snd ℝ E E)) :=
    (DifferentiableAt.spatialFDeriv_eq hD).trans h.fderiv
  apply Prod.ext
  · exact congrArg (fun L : E × E →L[ℝ] (Fin (m + 1) → ℝ) =>
      fun i => (ContinuousLinearMap.proj i).comp L) he
  · simp only [firstJet, PairJetFromSlices, comp_apply, pairFamilyDifference, c.left_inv hx, c'.left_inv hy]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem pairJetFromSlices_add_smul (L₁ L₂ D : E →L[ℝ] G) (v₁ v₂ b : G) (r : ℝ) :
    PairJetFromSlices e (L₁ + r • D) L₂ (v₁ + r • b) v₂ =
      PairJetFromSlices e L₁ L₂ v₁ v₂ + r • PairJetFromSlices e D 0 b 0 := by
  apply Prod.ext
  · funext i
    apply ContinuousLinearMap.ext
    intro z
    change e ((L₁ + r • D) z.1 - L₂ z.2) i =
      e (L₁ z.1 - L₂ z.2) i + r • e (D z.1 - 0) i
    simp only [add_apply, smul_apply, sub_zero,
      map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · change e ((v₁ + r • b) - v₂) = e (v₁ - v₂) + r • e (b - 0)
    simp only [sub_zero, map_add, map_sub, map_smul]
    abel

end JetFormula

section PairJetSpanning

variable {m : ℕ} {E G P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup P] [NormedSpace ℝ P]
  (e : G ≃L[ℝ] (Fin (m + 1) → ℝ))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem surjective_of_pairJet_directions
    {D : P →L[ℝ] AffineParameters (E × E) (m + 1)}
    (hx : ∀ (L : E →L[ℝ] G) (b : G), ∃ p, D p = PairJetFromSlices e L 0 b 0)
    (hy : ∀ L : E →L[ℝ] G, ∃ p, D p = PairJetFromSlices e 0 L 0 0) :
    Surjective D := by
  intro J
  let L : (E × E) →L[ℝ] G :=
    (e.symm : (Fin (m + 1) → ℝ) →L[ℝ] G).comp (ContinuousLinearMap.pi J.1)
  let Lx := L.comp (ContinuousLinearMap.inl ℝ E E)
  let Ly := L.comp (ContinuousLinearMap.inr ℝ E E)
  obtain ⟨px, hpx⟩ := hx Lx (e.symm J.2)
  obtain ⟨py, hpy⟩ := hy (-Ly)
  refine ⟨px + py, ?_⟩
  rw [map_add, hpx, hpy]
  apply Prod.ext
  · funext i
    apply ContinuousLinearMap.ext
    intro z
    have he : (z.1, (0 : E)) + ((0 : E), z.2) = z := by
      ext <;> simp
    have hL : Lx z.1 + Ly z.2 = L z := by
      simpa only [Lx, Ly, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply] using (map_add L (z.1, 0) (0, z.2)).symm.trans (congrArg L he)
    simp only [PairJetFromSlices, Prod.fst_add, Pi.add_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, sub_apply,
      zero_apply,
      sub_zero, neg_apply, zero_sub, neg_neg, ContinuousLinearEquiv.coe_coe]
    change e (Lx z.1) i + e (Ly z.2) i = J.1 i z
    rw [← Pi.add_apply, ← map_add, hL]
    simp [L]
  · simp [PairJetFromSlices]
end PairJetSpanning

section FamilyJets

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold (𝓘(ℝ, G)) ∞ N]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem chart_hasFDerivAt_of_hasMFDerivAt {z : E → N}
    {d : OpenPartialHomeomorph N G} (hd : d ∈ IsManifold.maximalAtlas (𝓘(ℝ, G)) ∞ N)
    {u : E} (hz : z u ∈ d.source) {D : E →L[ℝ] G}
    (hD : HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, G)) z u D) :
    HasFDerivAt (d ∘ z) ((mfderiv (𝓘(ℝ, G)) (𝓘(ℝ, G)) d (z u)).comp D) u := by
  have hs := ((contMDiffAt_of_mem_maximalAtlas hd hz).mdifferentiableAt (by simp)).hasMFDerivAt
  exact (hs.comp u hD).hasFDerivAt

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem chart_fderiv_eq_of_jet_eq
    {d : OpenPartialHomeomorph N G} (hd : d ∈ IsManifold.maximalAtlas (𝓘(ℝ, G)) ∞ N)
    {u : E} {z z' : E → N} (he : z u = z' u) (hz : z u ∈ d.source)
    (hs : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, G)) z u)
    (hs' : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, G)) z' u)
    (hD : mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) z u = mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) z' u) :
    fderiv ℝ (d ∘ z) u = fderiv ℝ (d ∘ z') u := by
  have hz' : z' u ∈ d.source := he ▸ hz
  let W (y : N) : G →L[ℝ] G := mfderiv (𝓘(ℝ, G)) (𝓘(ℝ, G)) d y
  let L : E →L[ℝ] G := mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) z u
  let L' : E →L[ℝ] G := mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) z' u
  have h₁ : HasFDerivAt (d ∘ z) ((W (z u)).comp L) u :=
    chart_hasFDerivAt_of_hasMFDerivAt (d := d) (z := z) hd hz hs.hasMFDerivAt
  have h₂ : HasFDerivAt (d ∘ z') ((W (z' u)).comp L') u :=
    chart_hasFDerivAt_of_hasMFDerivAt (d := d) (z := z') hd hz' hs'.hasMFDerivAt
  calc
    _ = (W (z u)).comp L := h₁.fderiv
    _ = (W (z' u)).comp L' := congrArg₂
      (fun w (l : E →L[ℝ] G) => ContinuousLinearMap.comp w l) (congrArg W he) hD
    _ = _ := h₂.fderiv.symm

variable (A : ℕ → CubicPatch E G M N) {f : M → N}

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem cubicStage_chart_mdifferentiableAt
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ f)
    {c : OpenPartialHomeomorph M E} (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M)
    {x : M} (hx : x ∈ c.source) (n : ℕ) (p : ℕ → CubicData E G) :
    MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, G)) (cubicStage A f n p ∘ c.symm) (c x) :=
  ((smooth_cubicStage_slice A hf n p).contMDiffAt.comp (c x)
    (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hx))).mdifferentiableAt (by simp)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem fderiv_chart_cubicStage_eq_of_jet_eq
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ f)
    {c : OpenPartialHomeomorph M E} (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M)
    {d : OpenPartialHomeomorph N G} (hd : d ∈ IsManifold.maximalAtlas (𝓘(ℝ, G)) ∞ N)
    {x : M} (hx : x ∈ c.source) {n n' : ℕ} {p p' : ℕ → CubicData E G}
    (he : cubicStage A f n p x = cubicStage A f n' p' x)
    (hz : cubicStage A f n p x ∈ d.source)
    (hD : mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) (cubicStage A f n p ∘ c.symm) (c x) =
      mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) (cubicStage A f n' p' ∘ c.symm) (c x)) :
    fderiv ℝ (d ∘ cubicStage A f n p ∘ c.symm) (c x) =
      fderiv ℝ (d ∘ cubicStage A f n' p' ∘ c.symm) (c x) := by
  apply chart_fderiv_eq_of_jet_eq hd _ _ (cubicStage_chart_mdifferentiableAt A hf hc hx n p)
    (cubicStage_chart_mdifferentiableAt A hf hc hx n' p') hD
  · simpa only [Function.comp_apply, c.left_inv hx] using he
  · simpa only [Function.comp_apply, c.left_inv hx] using hz

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem prefixParam_add_single {n : ℕ} (p : Fin n → CubicData E G) (j : Fin n)
    (v : CubicData E G) (r : ℝ) (i : ℕ) :
    prefixParam n (p + r • (Pi.single j v : Fin n → CubicData E G)) i =
      prefixParam n p i + r • (if i = j.val then v else 0) := by
  by_cases hi : i < n
  · by_cases he : i = j.val
    · subst i
      simp [prefixParam, j.isLt]
    · have hne : (⟨i, hi⟩ : Fin n) ≠ j := fun h => he (congrArg Fin.val h)
      simp [prefixParam, hi, he, Pi.single_eq_of_ne hne]
  · have he : i ≠ j.val := fun h => hi (h.symm ▸ j.isLt)
    have hzero : r • (0 : CubicData E G) = 0 := smul_zero (A := CubicData E G) r
    simp [prefixParam, hi, he, hzero]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem finiteCubicFamily_line_jet_eq
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ f)
    {c : OpenPartialHomeomorph M E} (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M)
    {d : OpenPartialHomeomorph N G} (hd : d ∈ IsManifold.maximalAtlas (𝓘(ℝ, G)) ∞ N)
    {x : M} (hx : x ∈ c.source) {n : ℕ} (j : Fin n)
    (p : Fin n → CubicData E G) (v : CubicData E G)
    (hz : finiteCubicFamily A f n (x, p) ∈ d.source)
    (hv : (A j).velocity x v = 0)
    (hD : HasFDerivAt (fun u => (A j).velocity (c.symm u) v) (0 : E →L[ℝ] G) (c x))
    (r : ℝ) :
    let q := p + r • (Pi.single j v : Fin n → CubicData E G)
    finiteCubicFamily A f n (x, q) = finiteCubicFamily A f n (x, p) ∧
      fderiv ℝ (fun u => d (finiteCubicFamily A f n (c.symm u, q))) (c x) =
        fderiv ℝ (fun u => d (finiteCubicFamily A f n (c.symm u, p))) (c x) := by
  intro q
  have hq (i : ℕ) := prefixParam_add_single p j v r i
  have hs := contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hx)
  have hbase : DifferentiableAt ℝ (fun u => (A j).velocity (c.symm u) (prefixParam n p j)) (c x) :=
    (((A j).smooth_velocity_slice _).contMDiffAt.comp _ hs).contDiffAt.differentiableAt (by simp)
  have hr0 : r • (0 : CubicData E G) = 0 := smul_zero (A := CubicData E G) r
  have hval : (A j).velocity x (prefixParam n q j) = (A j).velocity x (prefixParam n p j) := by
    rw [hq j, if_pos rfl, CubicPatch.velocity_add_smul, hv, smul_zero, add_zero]
  have hder : HasFDerivAt (fun u => (A j).velocity (c.symm u) (prefixParam n q j))
      (fderiv ℝ (fun u => (A j).velocity (c.symm u) (prefixParam n p j)) (c x)) (c x) := by
    have he : (fun u => (A j).velocity (c.symm u) (prefixParam n q j)) =
        ((fun u : E => (A j).velocity (c.symm u) (prefixParam n p j)) +
          r • (fun u : E => (A j).velocity (c.symm u) v)) := by
      funext u
      change (A j).velocity (c.symm u) (prefixParam n q j) =
        (A j).velocity (c.symm u) (prefixParam n p j) + r • (A j).velocity (c.symm u) v
      rw [hq j, if_pos rfl, CubicPatch.velocity_add_smul]
    rw [he]
    have hz : r • (0 : E →L[ℝ] G) = 0 := smul_zero (A := E →L[ℝ] G) r
    simpa only [hz, add_zero] using hbase.hasFDerivAt.add (hD.const_smul r)
  obtain ⟨he, hD'⟩ := cubicStage_jet_update_one A hf hc hx j.isLt
    (p := prefixParam n q) (q := prefixParam n p)
    (fun i hi => by rw [hq i, if_neg hi.ne, hr0, add_zero])
    (fun i hi => by rw [hq i, if_neg hi.ne', hr0, add_zero]) hder hbase.hasFDerivAt hval
  exact ⟨he, fderiv_chart_cubicStage_eq_of_jet_eq A hf hc hd hx he (he.symm ▸ hz) hD'⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem finiteCubicFamily_active_line
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ f)
    {x : M} {n : ℕ} (j : Fin n) (p : Fin n → CubicData E G) (v : CubicData E G)
    (hx : 0 < (A j).a x) (hlast : ∀ i, j.val < i → i < n → (A i).a x = 0)
    (hβ : cubicStage A f j (prefixParam n p) x ∈ interior {z | (A j).β z = 1})
    (hv : ‖(A j).velocity x (p j)‖ < (A j).radius / 4)
    {b : G} {D : E →L[ℝ] G} (hval : (A j).velocity x v = b)
    (hder : HasFDerivAt (fun u => (A j).velocity ((A j).c.symm u) v) D ((A j).c x)) :
    let c := (A j).c
    let d := (A j).d
    ∀ᶠ r : ℝ in 𝓝 0,
      let q := p + r • (Pi.single j v : Fin n → CubicData E G)
      finiteCubicFamily A f n (x, q) ∈ d.source ∧
      d (finiteCubicFamily A f n (x, q)) = d (finiteCubicFamily A f n (x, p)) + r • b ∧
      fderiv ℝ (fun u => d (finiteCubicFamily A f n (c.symm u, q))) (c x) =
        fderiv ℝ (fun u => d (finiteCubicFamily A f n (c.symm u, p))) (c x) + r • D := by
  intro c d
  have hxs : x ∈ c.source := (A j).asupp (subset_closure (ne_of_gt hx))
  let z := cubicStage A f j (prefixParam n p) ∘ c.symm
  have hsm : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ z (c x) :=
    (smooth_cubicStage_slice A hf j _).contMDiffAt.comp _
      (contMDiffAt_symm_of_mem_maximalAtlas (A j).cmax (c.map_source hxs))
  have hβ' : z (c x) ∈ interior {z | (A j).β z = 1} := by
    simpa only [z, Function.comp_apply, c.left_inv hxs] using hβ
  have hbase : cubicStage A f (j.val + 1) (prefixParam n p) x ∈ d.source := by
    rw [cubicStage_succ A (f := f)]
    apply (A j).update_mem_source
    exact (A j).source_of_beta_one (interior_subset (s := {w : N | (A j).β w = 1}) hβ)
  obtain ⟨he, hD⟩ := cubicStage_jet_after_zeroes A hf (A j).cmax hxs j.isLt
    (fun i hi hin => hlast i hi hin) (prefixParam n p)
  have hD₀ := fderiv_chart_cubicStage_eq_of_jet_eq A hf (A j).cmax (A j).dmax hxs he
    (he.symm ▸ hbase) hD
  have hinv : c.symm ((A j).c x) = x := c.left_inv hxs
  filter_upwards [(A j).eventually_active_line hxs hsm hβ' hv hval hder] with r hr
  let q := p + r • (Pi.single j v : Fin n → CubicData E G)
  have hq (i : ℕ) := prefixParam_add_single p j v r i
  have hr0 : r • (0 : CubicData E G) = 0 := smul_zero (A := CubicData E G) r
  have hprefix : cubicStage A f j (prefixParam n q) = cubicStage A f j (prefixParam n p) := by
    funext y
    apply patchFold_congr
    intro i hi
    rw [hq i, if_neg hi.ne, hr0, add_zero]
  have hstep : cubicStage A f (j.val + 1) (prefixParam n q) =
      fun y => (A j).update y (p j + r • v) (cubicStage A f j (prefixParam n p) y) := by
    funext y
    rw [cubicStage_succ A (f := f)]
    change (A j).update y (prefixParam n q j) (cubicStage A f j (prefixParam n q) y) = _
    rw [hprefix, hq j, if_pos rfl]
    simp [prefixParam, j.isLt]
  have hstep₀ : cubicStage A f (j.val + 1) (prefixParam n p) =
      fun y => (A j).update y (p j) (cubicStage A f j (prefixParam n p) y) := by
    funext y
    rw [cubicStage_succ A (f := f)]
    change (A j).update y (prefixParam n p j) (cubicStage A f j (prefixParam n p) y) = _
    simp [prefixParam, j.isLt]
  obtain ⟨he', hD'⟩ := cubicStage_jet_after_zeroes A hf (A j).cmax hxs j.isLt
    (fun i hi hin => hlast i hi hin) (prefixParam n q)
  have hbase' : cubicStage A f (j.val + 1) (prefixParam n q) x ∈ d.source := by
    rw [hstep]
    simpa only [z, Function.comp_apply, hinv] using hr.1
  have hD₁ := fderiv_chart_cubicStage_eq_of_jet_eq A hf (A j).cmax (A j).dmax hxs he'
    (he'.symm ▸ hbase') hD'
  change cubicStage A f n (prefixParam n q) x ∈ d.source ∧
    d (cubicStage A f n (prefixParam n q) x) =
      d (cubicStage A f n (prefixParam n p) x) + r • b ∧
    fderiv ℝ (d ∘ cubicStage A f n (prefixParam n q) ∘ c.symm) (c x) =
      fderiv ℝ (d ∘ cubicStage A f n (prefixParam n p) ∘ c.symm) (c x) + r • D
  rw [he', he, hD₁, hD₀, hstep, hstep₀]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [z, Function.comp_apply, hinv] using hr.1
  · simpa only [z, Function.comp_apply, hinv, d] using hr.2.1
  · simpa only [z, c, Function.comp_def] using hr.2.2

end FamilyJets

section CubicPairRegularity

variable {m : ℕ} {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold (𝓘(ℝ, G)) ∞ N]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem hasFDerivAt_chart_transition
    {d d' : OpenPartialHomeomorph N G}
    (hd : d ∈ IsManifold.maximalAtlas (𝓘(ℝ, G)) ∞ N)
    (hd' : d' ∈ IsManifold.maximalAtlas (𝓘(ℝ, G)) ∞ N)
    {z : N} (hz : z ∈ d.source) (hz' : z ∈ d'.source) :
    ∃ W : G ≃L[ℝ] G, HasFDerivAt (d ∘ d'.symm) (W : G →L[ℝ] G) (d' z) := by
  have hs (c : OpenPartialHomeomorph N G) (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, G)) ∞ N) :
      c.MDifferentiable (𝓘(ℝ, G)) (𝓘(ℝ, G)) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hc).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hc).mdifferentiableOn (by simp)⟩
  let U : G ≃L[ℝ] G := (hs d' hd').symm.mfderiv (d'.map_source hz')
  let V : G ≃L[ℝ] G := (hs d hd).mfderiv hz
  refine ⟨U.trans V, ?_⟩
  have h₁ : HasMFDerivAt (𝓘(ℝ, G)) (𝓘(ℝ, G)) d'.symm (d' z) (U : G →L[ℝ] G) :=
    ((hs d' hd').mdifferentiableAt_symm (d'.map_source hz')).hasMFDerivAt
  let R (w : N) : Prop := HasMFDerivAt (𝓘(ℝ, G)) (𝓘(ℝ, G)) d w (V : G →L[ℝ] G)
  have h₂z : R z := ((hs d hd).mdifferentiableAt hz).hasMFDerivAt
  have h₂ : R (d'.symm (d' z)) := (congrArg R (d'.left_inv hz')).mpr h₂z
  exact (h₂.comp _ h₁).hasFDerivAt

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem hasFDerivAt_change_target_chart
    {d d' : OpenPartialHomeomorph N G} {z : N} (hz' : z ∈ d'.source)
    {u : E} {g : E → N} {L : E →L[ℝ] G} {W : G →L[ℝ] G}
    (he : g u = z) (hg : ContinuousAt g u) (hL : HasFDerivAt (d' ∘ g) L u)
    (hW : HasFDerivAt (d ∘ d'.symm) W (d' z)) :
    HasFDerivAt (d ∘ g) (W.comp L) u := by
  have hW' : HasFDerivAt (d ∘ d'.symm) W ((d' ∘ g) u) := by simpa only [comp_apply, he] using hW
  apply (hW'.comp u hL).congr_of_eventuallyEq
  have hg' : g u ∈ d'.source := he.symm ▸ hz'
  filter_upwards [hg.eventually_mem (d'.open_source.mem_nhds hg')] with w hw
  simp [d'.left_inv hw]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem exists_last_positive (A : ℕ → CubicPatch E G M N)
    {n : ℕ} {x : M} (h : ∃ i < n, 0 < (A i).a x) :
    ∃ j : Fin n, 0 < (A j).a x ∧ ∀ i, j.val < i → i < n → (A i).a x = 0 := by
  classical
  let S := (Finset.range n).filter fun i => 0 < (A i).a x
  have hS : S.Nonempty := by
    obtain ⟨i, hi, hix⟩ := h
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hix⟩⟩
  let j := S.max' hS
  have hj : j ∈ S := S.max'_mem hS
  obtain ⟨hjn, hjx⟩ := Finset.mem_filter.1 hj
  refine ⟨⟨j, Finset.mem_range.1 hjn⟩, hjx, fun i hji hin => ?_⟩
  refine le_antisymm (le_of_not_gt fun hi => ?_) ((A i).anonneg x)
  exact (not_le_of_gt hji) (S.le_max' i (Finset.mem_filter.2 ⟨Finset.mem_range.2 hin, hi⟩))

variable (A : ℕ → CubicPatch E G M N) {f : M → N}

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem finiteCubicFamily_mem_last_target
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ f)
    {n : ℕ} {x : M} (j : Fin n) (p : Fin n → CubicData E G)
    (hx : 0 < (A j).a x) (hlast : ∀ i, j.val < i → i < n → (A i).a x = 0)
    (hβ : cubicStage A f j (prefixParam n p) x ∈ interior {z | (A j).β z = 1}) :
    finiteCubicFamily A f n (x, p) ∈ (A j).d.source := by
  have hxs : x ∈ (A j).c.source := (A j).asupp (subset_closure (ne_of_gt hx))
  obtain ⟨he, _⟩ := cubicStage_jet_after_zeroes A hf (A j).cmax hxs j.isLt
    (fun i hi hin => hlast i hi hin) (prefixParam n p)
  change cubicStage A f n (prefixParam n p) x ∈ _
  rw [he]
  rw [cubicStage_succ A (f := f)]
  apply (A j).update_mem_source
  exact (A j).source_of_beta_one (interior_subset (s := {w : N | (A j).β w = 1}) hβ)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem pairJetFromSlices_add_smul_right (e : G ≃L[ℝ] (Fin (m + 1) → ℝ))
    (L₁ L₂ D : E →L[ℝ] G) (v₁ v₂ : G) (r : ℝ) :
    PairJetFromSlices e L₁ (L₂ + r • D) v₁ v₂ =
      PairJetFromSlices e L₁ L₂ v₁ v₂ + r • PairJetFromSlices e 0 D 0 0 := by
  apply Prod.ext
  · funext i
    apply ContinuousLinearMap.ext
    intro z
    change e (L₁ z.1 - (L₂ + r • D) z.2) i =
      e (L₁ z.1 - L₂ z.2) i + r • e (0 - D z.2) i
    simp only [add_apply, smul_apply,
      map_add, map_sub, map_smul, map_zero, Pi.zero_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · change e (v₁ - v₂) = e (v₁ - v₂) + r • e (0 - 0)
    rw [sub_self, map_zero, smul_zero, add_zero]

section ParameterJet

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {F : M × P → N} {x y : M} {p : P}
  {c c' : OpenPartialHomeomorph M E} {d : OpenPartialHomeomorph N G}

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem pairJetRegular_of_affine_lines
    (e : G ≃L[ℝ] (Fin (m + 1) → ℝ))
    (hs : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, P))) (𝓘(ℝ, G)) ∞ F)
    (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M)
    (hc' : c' ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas (𝓘(ℝ, G)) ∞ N)
    (hxc : x ∈ c.source) (hyc : y ∈ c'.source) (hxd : F (x, p) ∈ d.source)
    (hyd : F (y, p) ∈ d.source)
    (hleft : ∀ (D : E →L[ℝ] G) (b : G), ∃ v : P, ∀ᶠ r : ℝ in 𝓝 0,
      let q := p + r • v
      F (x, q) ∈ d.source ∧ d (F (x, q)) = d (F (x, p)) + r • b ∧
      F (y, q) = F (y, p) ∧
      fderiv ℝ (fun u => d (F (c.symm u, q))) (c x) =
        fderiv ℝ (fun u => d (F (c.symm u, p))) (c x) + r • D ∧
      fderiv ℝ (fun u => d (F (c'.symm u, q))) (c' y) =
        fderiv ℝ (fun u => d (F (c'.symm u, p))) (c' y))
    (hright : ∀ (D : E →L[ℝ] G), ∃ v : P, ∀ᶠ r : ℝ in 𝓝 0,
      let q := p + r • v
      F (x, q) = F (x, p) ∧ F (y, q) = F (y, p) ∧
      fderiv ℝ (fun u => d (F (c.symm u, q))) (c x) =
        fderiv ℝ (fun u => d (F (c.symm u, p))) (c x) ∧
      fderiv ℝ (fun u => d (F (c'.symm u, q))) (c' y) =
        fderiv ℝ (fun u => d (F (c'.symm u, p))) (c' y) + r • D) :
    PairJetRegular (E := E) e F x y p := by
  refine ⟨c, c', d, hc, hc', hd, hxc, hyc, hxd, hyd, ?_⟩
  let g : (E × E) × P → Fin (m + 1) → ℝ := e ∘ pairFamilyDifference F c c' d
  let J : (E × E) × P → AffineParameters (E × E) (m + 1) := firstJet g
  let Jp (q : P) := J ((c x, c' y), q)
  let Ω : Set ((E × E) × P) := pairFamilyDomain F c c' d
  have hΩ : IsOpen Ω := isOpen_pairFamilyDomain hs.continuous
  have hg : ContDiffOn ℝ ∞ g Ω := e.contDiff.comp_contDiffOn
    (contDiffOn_pairFamilyDifference hs hc hc' hd)
  have hpΩ : ((c x, c' y), p) ∈ Ω := pairFamilyDomain_of_source hxc hyc hxd hyd
  have hJ := ContDiffOn.firstJet hg hΩ
  have hJd : DifferentiableAt ℝ J ((c x, c' y), p) :=
    ((hJ _ hpΩ).contDiffAt (hΩ.mem_nhds hpΩ)).differentiableAt (by simp)
  have hinclude : HasFDerivAt (fun q : P => ((c x, c' y), q))
      (ContinuousLinearMap.inr ℝ (E × E) P) p :=
    (hasFDerivAt_const (c x, c' y) p).prodMk (hasFDerivAt_id p)
  have hJp : DifferentiableAt ℝ Jp p := hJd.comp p hinclude.differentiableAt
  let X (q : P) (u : E) := F (c.symm u, q)
  let Y (q : P) (u : E) := F (c'.symm u, q)
  have hX (q : P) : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, G)) (X q) (c x) :=
    (((contMDiff_slice hs q).contMDiffAt.comp (c x)
      (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hxc)))).mdifferentiableAt (by simp)
  have hY (q : P) : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, G)) (Y q) (c' y) :=
    (((contMDiff_slice hs q).contMDiffAt.comp (c' y)
      (contMDiffAt_symm_of_mem_maximalAtlas hc' (c'.map_source hyc)))).mdifferentiableAt (by simp)
  have hXv (q : P) : X q (c x) = F (x, q) := by simp [X, c.left_inv hxc]
  have hYv (q : P) : Y q (c' y) = F (y, q) := by simp [Y, c'.left_inv hyc]
  let Lx (q : P) := fderiv ℝ (d ∘ X q) (c x)
  let Ly (q : P) := fderiv ℝ (d ∘ Y q) (c' y)
  have hformula (q : P) (hq₁ : F (x, q) ∈ d.source) (hq₂ : F (y, q) ∈ d.source) :
      Jp q = PairJetFromSlices e (Lx q) (Ly q) (d (F (x, q))) (d (F (y, q))) := by
    have hqX : X q (c x) ∈ d.source := by rwa [hXv q]
    have hqY : Y q (c' y) ∈ d.source := by rwa [hYv q]
    have hDX : HasFDerivAt (d ∘ X q) (Lx q) (c x) :=
      (chart_hasFDerivAt_of_hasMFDerivAt (d := d) (z := X q) hd
        hqX (hX q).hasMFDerivAt).differentiableAt.hasFDerivAt
    have hDY : HasFDerivAt (d ∘ Y q) (Ly q) (c' y) :=
      (chart_hasFDerivAt_of_hasMFDerivAt (d := d) (z := Y q) hd
        hqY (hY q).hasMFDerivAt).differentiableAt.hasFDerivAt
    exact firstJet_pairFamily e hxc hyc hg hΩ hq₁ hq₂ hDX hDY
  change Surjective (parameterFDeriv J ((c x, c' y), p))
  have hDeq : parameterFDeriv J ((c x, c' y), p) = fderiv ℝ Jp p :=
    DifferentiableAt.parameterFDeriv_eq hJd
  rw [hDeq]
  refine surjective_of_pairJet_directions (D := fderiv ℝ Jp p) e ?_ ?_
  · intro D b
    obtain ⟨v, hv⟩ := hleft D b
    refine ⟨v, fderiv_smul_parameter hJp ?_⟩
    filter_upwards [hv] with r hr
    let q := p + r • v
    obtain ⟨hqx, hvx, hvy, hdx, hdy⟩ := hr
    have hqy : F (y, q) ∈ d.source := hvy.symm ▸ hyd
    change Jp q = Jp p + r • PairJetFromSlices e D 0 b 0
    rw [hformula q hqx hqy, hformula p hxd hyd]
    rw [show Lx q = Lx p + r • D from hdx, show Ly q = Ly p from hdy,
      show F (y, q) = F (y, p) from hvy, hvx, pairJetFromSlices_add_smul]
  · intro D
    obtain ⟨v, hv⟩ := hright D
    refine ⟨v, fderiv_smul_parameter hJp ?_⟩
    filter_upwards [hv] with r hr
    let q := p + r • v
    obtain ⟨hvx, hvy, hdx, hdy⟩ := hr
    have hqx : F (x, q) ∈ d.source := hvx.symm ▸ hxd
    have hqy : F (y, q) ∈ d.source := hvy.symm ▸ hyd
    change Jp q = Jp p + r • PairJetFromSlices e 0 D 0 0
    rw [hformula q hqx hqy, hformula p hxd hyd]
    rw [show Lx q = Lx p from hdx, show Ly q = Ly p + r • D from hdy,
      show F (x, q) = F (x, p) from hvx, show F (y, q) = F (y, p) from hvy,
      pairJetFromSlices_add_smul_right]

end ParameterJet

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem finiteCubicFamily_pairJetRegular
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ f)
    (e : G ≃L[ℝ] (Fin (m + 1) → ℝ))
    {n : ℕ} (p : Fin n → CubicData E G)
    (hsmall : ∀ (i : Fin n) z, z ∈ patchSupports A i →
      cubicStage A f i (prefixParam n p) z ∈ interior {w | (A i).β w = 1} ∧
      ‖(A i).velocity z (p i)‖ < (A i).radius / 4)
    {x y : M} (hxy : x ≠ y)
    (hx : ∃ i < n, 0 < (A i).a x) (hy : ∃ i < n, 0 < (A i).a y)
    (hcoll : finiteCubicFamily A f n (x, p) = finiteCubicFamily A f n (y, p)) :
    PairJetRegular (E := E) e (finiteCubicFamily A f n) x y p := by
  obtain ⟨i, hi, hix⟩ := exists_last_positive A hx
  obtain ⟨j, hj, hjy⟩ := exists_last_positive A hy
  let c := (A i).c
  let c' := (A j).c
  let d := (A i).d
  let d' := (A j).d
  have hxs : x ∈ patchSupports A i := subset_closure (ne_of_gt hi)
  have hys : y ∈ patchSupports A j := subset_closure (ne_of_gt hj)
  have hxc : x ∈ c.source := (A i).asupp hxs
  have hyc : y ∈ c'.source := (A j).asupp hys
  let P := Fin n → CubicData E G
  let F := finiteCubicFamily A f n
  have hxd : F (x, p) ∈ d.source :=
    finiteCubicFamily_mem_last_target A hf i p hi hix (hsmall i x hxs).1
  have hyd' : F (y, p) ∈ d'.source :=
    finiteCubicFamily_mem_last_target A hf j p hj hjy (hsmall j y hys).1
  have hcoll' : F (x, p) = F (y, p) := hcoll
  have hyd : F (y, p) ∈ d.source := hcoll' ▸ hxd
  have hs := smooth_finiteCubicFamily A f hf n
  refine pairJetRegular_of_affine_lines (c := c) (c' := c') (d := d)
    e hs (A i).cmax (A j).cmax (A i).dmax hxc hyc hxd hyd ?_ ?_
  · intro D b
    obtain ⟨v, hval, hvis, hnull, hnull'⟩ :=
      (A i).exists_velocity_source_jets (A j).cmax hi hyc hxy b D
    refine ⟨Pi.single i v, ?_⟩
    filter_upwards [finiteCubicFamily_active_line A hf i p v hi hix (hsmall i x hxs).1
      (hsmall i x hxs).2 hval hvis] with r hr
    let q := p + r • (Pi.single i v : P)
    obtain ⟨he, hLy⟩ := finiteCubicFamily_line_jet_eq A hf (A j).cmax (A i).dmax
      hyc i p v hyd hnull hnull' r
    exact ⟨hr.1, hr.2.1, he, hr.2.2, hLy⟩
  · intro D
    obtain ⟨W, hW⟩ := hasFDerivAt_chart_transition (A i).dmax (A j).dmax hyd hyd'
    let D' := (W.symm : G →L[ℝ] G).comp D
    obtain ⟨v, hval, hvis, hnull, hnull'⟩ :=
      (A j).exists_velocity_source_jets (A i).cmax hj hxc hxy.symm 0 D'
    let Y (q : P) (u : E) := F (c'.symm u, q)
    let Ly (q : P) := fderiv ℝ (d ∘ Y q) (c' y)
    let Ly' (q : P) := fderiv ℝ (d' ∘ Y q) (c' y)
    have hY (q : P) : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, G)) (Y q) (c' y) :=
      cubicStage_chart_mdifferentiableAt A hf (A j).cmax hyc n (prefixParam n q)
    have hYv (q : P) : Y q (c' y) = F (y, q) := by simp [Y, c'.left_inv hyc]
    have htransfer (q : P) (hq : F (y, q) = F (y, p)) : Ly q = (W : G →L[ℝ] G).comp (Ly' q) := by
      have he : Y q (c' y) = F (y, p) := (hYv q).trans hq
      have hz : Y q (c' y) ∈ d'.source := he.symm ▸ hyd'
      have hL : HasFDerivAt (d' ∘ Y q) (Ly' q) (c' y) :=
        (chart_hasFDerivAt_of_hasMFDerivAt (d := d') (z := Y q) (A j).dmax
          hz (hY q).hasMFDerivAt).differentiableAt.hasFDerivAt
      exact (hasFDerivAt_change_target_chart (d := d) hyd' he (hY q).continuousAt hL hW).fderiv
    refine ⟨Pi.single j v, ?_⟩
    filter_upwards [finiteCubicFamily_active_line A hf j p v hj hjy (hsmall j y hys).1
      (hsmall j y hys).2 hval hvis] with r hr
    let q := p + r • (Pi.single j v : P)
    obtain ⟨he, hLx⟩ := finiteCubicFamily_line_jet_eq A hf (A i).cmax (A i).dmax
      hxc j p v hxd hnull hnull' r
    have heX : F (x, q) = F (x, p) := he
    have he' : F (y, q) = F (y, p) :=
      d'.injOn hr.1 hyd' (by simpa only [smul_zero, add_zero] using hr.2.1)
    have hLy : Ly q = Ly p + r • D := by
      rw [htransfer q he', htransfer p rfl, show Ly' q = Ly' p + r • D' from hr.2.2]
      ext u
      change W (Ly' p u + r • W.symm (D u)) = W (Ly' p u) + r • D u
      simp
    exact ⟨he, he', hLx, hLy⟩

end CubicPairRegularity

section CubicBoxTests

open scoped ENNReal

variable {m : ℕ} {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [SecondCountableTopology M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [TopologicalSpace N] [T2Space N] [ChartedSpace G N]
  [IsManifold (𝓘(ℝ, G)) ∞ N]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem goodPair_iff_range_sup {g : M → N} {x y : M} :
    GoodPair (E := E) (G := G) g x y ↔
      (g x = g y → (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) g x).range ⊔
        (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) g y).range = ⊤) := by
  let A : E →L[ℝ] G := mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) g x
  let B : E →L[ℝ] G := mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, G)) g y
  have hiff (h : g x = g y) :
      (A.range ⊔ (h.symm ▸ B.range : Submodule ℝ (TangentSpace (𝓘(ℝ, G)) (g x))) = ⊤) ↔
        A.range ⊔ B.range = ⊤ :=
    (congrArg (fun s : Submodule ℝ G => A.range ⊔ s = ⊤) (tangent_range_transport h.symm B)).to_iff
  exact ⟨fun H h => (hiff h).1 (H h), fun H h => (hiff h).2 (H h)⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem goodPair_congr_of_eventuallyEq {g g' : M → N} {x y : M}
    (hx : g =ᶠ[𝓝 x] g') (hy : g =ᶠ[𝓝 y] g') :
    GoodPair (E := E) (G := G) g x y ↔ GoodPair (E := E) (G := G) g' x y := by
  rw [goodPair_iff_range_sup, goodPair_iff_range_sup,
    hx.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, G)),
    hy.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, G)), hx.eq_of_nhds, hy.eq_of_nhds]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem exists_goodPair_cubicBox
    (A : ℕ → CubicPatch E G M N) {f : M → N}
    (hS : LocallyFinite (patchSupports A))
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, G)) ∞ f)
    (e : G ≃L[ℝ] (Fin (m + 1) → ℝ))
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    (hreg : ∀ (n : ℕ) (p : Fin n → CubicData E G), (∀ i, ‖p i‖ ≤ r i) →
      ∀ (x y : M), x ≠ y → (∃ i < n, 0 < (A i).a x) → (∃ i < n, 0 < (A i).a y) →
      finiteCubicFamily A f n (x, p) = finiteCubicFamily A f n (y, p) →
      PairJetRegular (E := E) e (finiteCubicFamily A f n) x y p)
    (hcover : ∀ x, ∃ i, 0 < (A i).a x) :
    ∃ p : ℕ → CubicData E G, (∀ i, ‖p i‖ ≤ r i) ∧
      ∀ x y, x ≠ y → GoodPair (E := E) (G := G) (fun z => fullCubicFamily A f hS z p) x y := by
  classical
  let W := CubicData E G
  let Q := PatchBox r W
  letI : CompactSpace Q := PatchBox.compactSpace r
  letI : Nonempty Q := PatchBox.nonempty hr
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  letI : Nontrivial G := e.symm.injective.nontrivial
  obtain ⟨K, hK, hdiag, hcov⟩ := exists_compact_offDiagonal_cover (X := M)
  let R (xy : M × M) (p : Q) :=
    GoodPair (E := E) (G := G) (fun z => fullCubicFamily A f hS z p.val) xy.1 xy.2
  have htest (j : ℕ) : ∃ n : ℕ, 0 < n ∧
      (∀ xy ∈ K j, (∃ i < n, 0 < (A i).a xy.1) ∧ (∃ i < n, 0 < (A i).a xy.2)) ∧
      ∀ xy ∈ K j, ∀ p : Q, R xy p ↔
        GoodPair (E := E) (G := G) (fun z => finiteCubicFamily A f n (z, restrictBoxParam r n p))
          xy.1 xy.2 := by
    let C := Prod.fst '' K j ∪ Prod.snd '' K j
    have hC : IsCompact C := ((hK j).image continuous_fst).union ((hK j).image continuous_snd)
    obtain ⟨l, U, hU, hCU, hoff⟩ := exists_open_neighborhood_patch_bound hS
      (fun _ => isClosed_closure) hC
    let n := l + 1
    have hloc (z : M) (hz : z ∈ U) (p : Q) :
        (fun w => fullCubicFamily A f hS w p.val) =ᶠ[𝓝 z]
          fun w => finiteCubicFamily A f n (w, restrictBoxParam r n p) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact fullCubicFamily_eq_finite A f hS
        (fun i hi => hoff w hw i (Nat.le_of_succ_le hi)) p.val
    refine ⟨n, Nat.succ_pos l, ?_, ?_⟩
    · have hactive (z : M) (hz : z ∈ U) : ∃ i < n, 0 < (A i).a z := by
        obtain ⟨i, hi⟩ := hcover z
        have hmem : z ∈ patchSupports A i := subset_closure (ne_of_gt hi)
        exact ⟨i, lt_of_not_ge (fun hn => hoff _ hz i (Nat.le_of_succ_le hn) hmem), hi⟩
      intro xy hxy
      exact ⟨hactive _ (hCU (Or.inl (mem_image_of_mem _ hxy))),
        hactive _ (hCU (Or.inr (mem_image_of_mem _ hxy)))⟩
    · intro xy hxy p
      have h₁ := hloc xy.1 (hCU (Or.inl (mem_image_of_mem _ hxy))) p
      have h₂ := hloc xy.2 (hCU (Or.inr (mem_image_of_mem _ hxy))) p
      exact goodPair_congr_of_eventuallyEq h₁ h₂
  have htest' (j : ℕ) : let O : Set Q := {p | ∀ xy ∈ K j, R xy p}
      IsOpen O ∧ Dense O := by
    obtain ⟨n, hn, hc, he⟩ := htest j
    let P := Fin n → W
    let F := finiteCubicFamily A f n
    let D : Set P := {p | ∀ xy ∈ K j, GoodPair (E := E) (G := G) (fun z => F (z, p)) xy.1 xy.2}
    have heq : {p : Q | ∀ xy ∈ K j, R xy p} = restrictBoxParam r n ⁻¹' D := by
      ext p
      exact forall₂_congr (fun xy hxy => he xy hxy p)
    intro O
    change IsOpen {p : Q | ∀ xy ∈ K j, R xy p} ∧ Dense {p : Q | ∀ xy ∈ K j, R xy p}
    rw [heq]
    have hsm := smooth_finiteCubicFamily A f hf n
    refine ⟨(isOpen_forall_mem_compact_of_open (hK j) (isOpen_family_goodPair hsm)).preimage
      (continuous_pi fun i => (continuous_apply i.val).comp continuous_subtype_val), ?_⟩
    let B : Set ((M × M) × P) := {q | q.1 ∈ K j ∧ (∀ i, ‖q.2 i‖ ≤ r i) ∧
      ¬ GoodPair (E := E) (G := G) (fun z => F (z, q.2)) q.1.1 q.1.2}
    have hd : dimH (Prod.snd '' B) ≤ ((finrank ℝ P - 1 : ℕ) : ℝ≥0∞) :=
      dimH_badPair_projection (P := P) (f := F) e hsm (B := B) (fun _ h => h.2.2) (fun q h => by
      have hne : q.1.1 ≠ q.1.2 := hdiag j h.1
      have hcoll : F (q.1.1, q.2) = F (q.1.2, q.2) := by
        by_contra hn
        exact h.2.2 fun he => (hn he).elim
      exact hreg n q.2 h.2.1 _ _ hne (hc _ h.1).1 (hc _ h.1).2 hcoll)
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hfin : 0 < finrank ℝ P := (Module.finrank_pos_iff_of_free ℝ P).2 inferInstance
    have hlt : (finrank ℝ P - 1 : ℕ) < finrank ℝ P := Nat.sub_lt hfin Nat.one_pos
    have hlt' : ((finrank ℝ P - 1 : ℕ) : ℝ≥0∞) < (finrank ℝ P : ℝ≥0∞) := by
      exact_mod_cast hlt
    have hdim : dimH (Prod.snd '' B) < (finrank ℝ P : ℝ≥0∞) := lt_of_le_of_lt hd hlt'
    have hdense : Dense (Prod.snd '' B)ᶜ :=
      dense_compl_of_dimH_lt_finrank (E := P) hdim
    have hpre : Dense (restrictBoxParam r n ⁻¹' (Prod.snd '' B)ᶜ : Set Q) :=
      dense_preimage_restrictBoxParam (P := W) (n := n) (D := (Prod.snd '' B)ᶜ) hr hdense
    refine hpre.mono ?_
    intro p hp xy hxy
    by_contra hb
    have hpn (i : Fin n) : ‖restrictBoxParam r n p i‖ ≤ r i := by
      simpa [restrictBoxParam, Metric.mem_closedBall, dist_zero_right] using p.property i.val (mem_univ _)
    exact hp ⟨(xy, restrictBoxParam r n p), ⟨hxy, hpn, hb⟩, rfl⟩
  obtain ⟨p, hp⟩ := exists_of_compact_tests K (R := R) (fun j => (htest' j).1) (fun j => (htest' j).2)
  exact ⟨p.val, fun i => by simpa [Metric.mem_closedBall, dist_zero_right] using p.property i (mem_univ _),
    fun x y hxy => hp (x, y) (mem_iUnion.2 (hcov (x, y) hxy))⟩

end CubicBoxTests

end ImmersionPerturbation

private theorem constantHomotopy {n k : ℕ} {M : Type u} {N : Type v}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (n + k))) N]
    {f : M → N} (hf : Manifold.IsImmersion (𝓡 n) (𝓡 (n + k)) ∞ f)
    (ht : OMA.S_mo_368337.HasTransverseSelfIntersections (n := n) (k := k) f) :
    ∃ F : M × Set.Icc (0 : ℝ) 1 → N,
      ContMDiff ((𝓡 n).prod (𝓡∂ 1)) (𝓡 (n + k)) ∞ F ∧
      (fun p : M ↦ F (p, ⊥)) = f ∧
      (∀ t, Manifold.IsImmersion (𝓡 n) (𝓡 (n + k)) ∞ (fun p : M ↦ F (p, t))) ∧
      OMA.S_mo_368337.HasTransverseSelfIntersections (n := n) (k := k)
        (fun p : M ↦ F (p, ⊤)) := by
  exact ⟨fun p => f p.1, hf.contMDiff.comp contMDiff_fst, rfl, fun _ => hf, ht⟩

private theorem bounded_prefixParam {W : Type*} [NormedAddCommGroup W]
    {r : ℕ → ℝ} {l : ℕ} {p : Fin l → W} (hr : ∀ i, 0 ≤ r i)
    (hp : ∀ i, ‖p i‖ ≤ r i) (i : ℕ) :
    ‖ImmersionPerturbation.prefixParam l p i‖ ≤ r i := by
  by_cases hi : i < l
  · simpa only [ImmersionPerturbation.prefixParam, dif_pos hi] using hp ⟨i, hi⟩
  · simpa only [ImmersionPerturbation.prefixParam, dif_neg hi, norm_zero] using hr i

private theorem bounded_scaledParam {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {r : ℕ → ℝ} {p : ℕ → W} (hp : ∀ i, ‖p i‖ ≤ r i)
    (t : Set.Icc (0 : ℝ) 1) (i : ℕ) : ‖(t.val • p) i‖ ≤ r i := by
  change ‖t.val • p i‖ ≤ r i
  rw [norm_smul, Real.norm_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans (hp i)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem OMA.solution : type_of% @OMA.S_mo_368337.main := by
  classical
  intro n k M N _ _ _ _ _ _ _ _ _ _ f hf
  by_cases hk : k = 0
  · exact constantHomotopy hf (ImmersionPerturbation.transverse_of_model_dimension hk hf)
  by_cases ht : OMA.S_mo_368337.HasTransverseSelfIntersections (n := n) (k := k) f
  · exact constantHomotopy hf ht
  have hM : Nonempty M := by
    by_contra h
    haveI : IsEmpty M := not_nonempty_iff.1 h
    exact ht (fun {x} => isEmptyElim x)
  letI := hM
  let E := EuclideanSpace ℝ (Fin n)
  let G := EuclideanSpace ℝ (Fin (n + k))
  let W := ImmersionPerturbation.CubicData E G
  let m := n + k - 1
  have hm : n + k = m + 1 := by omega
  let e : G ≃L[ℝ] (Fin (m + 1) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [G, hm])
  obtain ⟨A, hS, hcover, hβ⟩ :=
    ImmersionPerturbation.exists_nat_cubicCover (n := n) (k := k) hf.contMDiff.continuous
  have hinj (x : M) : Injective (mfderiv (𝓡 n) (𝓡 (n + k)) f x) :=
    ImmersionPerturbation.mfderiv_injective_of_immersionAt (hf.isImmersionAt x)
  obtain ⟨r, hr, hstable⟩ :=
    ImmersionPerturbation.exists_stable_cubicBox A hS hcover hf.contMDiff hinj hβ
  have hreg (l : ℕ) (p : Fin l → W)
      (hp : ∀ i, ‖p i‖ ≤ r i) (x y : M) (hxy : x ≠ y)
      (hx : ∃ i < l, 0 < (A i).a x) (hy : ∃ i < l, 0 < (A i).a y)
      (hc : ImmersionPerturbation.finiteCubicFamily A f l (x, p) =
        ImmersionPerturbation.finiteCubicFamily A f l (y, p)) :
      ImmersionPerturbation.PairJetRegular (E := E) e
        (ImmersionPerturbation.finiteCubicFamily A f l) x y p := by
    have hbound := bounded_prefixParam (W := W) (fun i => (hr i).le) hp
    apply ImmersionPerturbation.finiteCubicFamily_pairJetRegular A hf.contMDiff e p _ hxy hx hy hc
    intro i z hz
    obtain ⟨h₁, h₂⟩ := (hstable _ hbound).2 i z hz
    exact ⟨h₁, by simpa only [ImmersionPerturbation.prefixParam, dif_pos i.isLt] using h₂⟩
  obtain ⟨p, hp, htrans⟩ :=
    ImmersionPerturbation.exists_goodPair_cubicBox A hS hf.contMDiff e hr hreg hcover
  let p₀ : ℕ → W := p
  have hp₀ : ∀ i, ‖p₀ i‖ ≤ r i := hp
  let F (q : M × Icc (0 : ℝ) 1) :=
    ImmersionPerturbation.fullCubicFamily A f hS q.1 (q.2.val • p₀)
  have hF : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) (𝓡 (n + k)) ∞ F :=
    ImmersionPerturbation.smooth_fullCubicHomotopy A f hS hf.contMDiff p
  have h₀ : ((⊥ : Icc (0 : ℝ) 1) : ℝ) = 0 := rfl
  have h₁ : ((⊤ : Icc (0 : ℝ) 1) : ℝ) = 1 := rfl
  have hzero : (0 : ℝ) • p₀ = 0 := zero_smul ℝ p₀
  have hone : (1 : ℝ) • p₀ = p₀ := one_smul ℝ p₀
  refine ⟨F, hF, funext fun x => ?_, fun t => ?_, ?_⟩
  · simpa only [F, h₀, hzero] using ImmersionPerturbation.fullCubicFamily_zero A f hS x
  · have htBound := bounded_scaledParam (W := W) hp₀ t
    have hs : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ (fun x => F (x, t)) :=
      hF.comp (contMDiff_id.prodMk contMDiff_const)
    exact ImmersionPerturbation.immersion_of_injective_mfderiv hs (hstable _ htBound).1
  · have hEnd : (fun x => F (x, ⊤)) = fun x =>
        ImmersionPerturbation.fullCubicFamily A f hS x p₀ := by
      funext x
      simp only [F, h₁, hone]
    rw [hEnd]
    intro x y hxy
    exact htrans x y hxy
