import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
PL chart gluing, the `H3` step of the reduction
`PoincareConjecture.poincare_conjecture.R1.H3.R2.H1.R1.H1.R1.H1.R1`: if every homeomorphism between
second-countable PL 3-manifolds can be approximated arbitrarily closely by homeomorphisms that are
piecewise affine in charts, then every compact connected topological 3-manifold has an atlas whose
transition maps are piecewise affine.

The gluing argument follows `DifferentialGeometry/Topology/PiecewiseLinear/ChartGluing.lean` of
liao9yuan/differential-geometry-mathdb at 9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568
(Apache-2.0, Copyright (c) 2026 DifferentialGeometry contributors), restated for the site's
`isHPoly` / `isPA` / `isPAAt` predicates:
* Take finitely many charts covering the manifold and glue their atlases one at a time.
* To glue an atlas `A` on an open set `U` to an atlas `B` on `V`, view `O = U ∩ V` as a PL manifold
  in two ways (charts of `A`, charts of `B`) and approximate the identity of `O` by a homeomorphism
  `f` that is piecewise affine in these charts, within half the distance to the complement of `O`.
  Extended by the identity outside `O`, `f` is a homeomorphism `F` of the whole space fixing `U`;
  the charts of `A` precomposed with `F⁻¹` are then compatible with those of `B`.

New here: the closure properties of the site's predicates (cubes as `H`-polyhedra, composition of
maps piecewise affine near a point, and the inverse of a piecewise-affine homeomorphism of open
sets, where pieces with empty interior are dropped and the others are inverted as affine
equivalences).
-/

open Set Topology Filter

namespace OMAChartGluing


/-- A set cut out by finitely many linear inequalities. -/
def IsHSet (C : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ (k : ℕ) (l : Fin k → (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ) (c : Fin k → ℝ), C = {x | ∀ i, l i x ≤ c i}

/-- A compact polyhedron given by finitely many linear inequalities (the site's `isHPoly`). -/
def IsHPoly (C : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  IsCompact C ∧ ∃ (k : ℕ) (l : Fin k → (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ) (c : Fin k → ℝ), C = {x | ∀ i, l i x ≤ c i}

/-- The site's `isPA`. -/
def IsPA (f : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (s : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ x ∈ s, ∃ (m : ℕ) (C : Fin m → Set (EuclideanSpace ℝ (Fin 3))) (A : Fin m → (EuclideanSpace ℝ (Fin 3)) →ᵃ[ℝ] (EuclideanSpace ℝ (Fin 3))),
    (∀ i, IsHPoly (C i) ∧ C i ⊆ s ∧ EqOn f (A i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x

/-- The site's `isPAAt`. -/
def IsPAAt (f : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (y : (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ (m : ℕ) (C : Fin m → Set (EuclideanSpace ℝ (Fin 3))) (A : Fin m → (EuclideanSpace ℝ (Fin 3)) →ᵃ[ℝ] (EuclideanSpace ℝ (Fin 3))),
    (∀ i, IsHPoly (C i) ∧ EqOn f (A i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝 y

/-! ### Polyhedra cut out by linear inequalities -/

theorem IsHSet.isClosed {C : Set (EuclideanSpace ℝ (Fin 3))} (h : IsHSet C) : IsClosed C := by
  obtain ⟨k, l, c, rfl⟩ := h
  have : {x : (EuclideanSpace ℝ (Fin 3)) | ∀ i, l i x ≤ c i} = ⋂ i, {x | l i x ≤ c i} := by ext; simp
  rw [this]
  exact isClosed_iInter fun i =>
    isClosed_le (LinearMap.continuous_of_finiteDimensional (l i)) continuous_const

theorem IsHSet.inter {C D : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsHSet C) (hD : IsHSet D) : IsHSet (C ∩ D) := by
  obtain ⟨k, l, c, rfl⟩ := hC
  obtain ⟨k', l', c', rfl⟩ := hD
  refine ⟨k + k', Fin.append l l', Fin.append c c', ?_⟩
  ext x
  simp only [mem_inter_iff, mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩ i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [Fin.append_left] using h1 j
    · simpa [Fin.append_right] using h2 j
  · intro h
    exact ⟨fun j => by simpa [Fin.append_left] using h (Fin.castAdd k' j),
      fun j => by simpa [Fin.append_right] using h (Fin.natAdd k j)⟩

theorem affine_apply_eq (B : (EuclideanSpace ℝ (Fin 3)) →ᵃ[ℝ] (EuclideanSpace ℝ (Fin 3))) (x : (EuclideanSpace ℝ (Fin 3))) : B x = B.linear x + B 0 := by
  have h := B.linearMap_vsub x 0
  rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at h
  rw [h, sub_add_cancel]

theorem IsHSet.preimage {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsHSet C) (B : (EuclideanSpace ℝ (Fin 3)) →ᵃ[ℝ] (EuclideanSpace ℝ (Fin 3))) :
    IsHSet (B ⁻¹' C) := by
  obtain ⟨k, l, c, rfl⟩ := hC
  refine ⟨k, fun i => (l i).comp B.linear, fun i => c i - l i (B 0), ?_⟩
  ext x
  simp only [mem_preimage, mem_setOf_eq, LinearMap.comp_apply]
  refine forall_congr' fun i => ?_
  rw [affine_apply_eq B x, map_add]
  constructor <;> intro h <;> linarith

theorem IsHPoly.isHSet {C : Set (EuclideanSpace ℝ (Fin 3))} (h : IsHPoly C) : IsHSet C := h.2

theorem IsHPoly.inter {C D : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsHPoly C) (hD : IsHSet D) : IsHPoly (C ∩ D) :=
  ⟨hC.1.inter_right hD.isClosed, hC.isHSet.inter hD⟩

theorem isHPoly_empty : IsHPoly (∅ : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨isCompact_empty, 1, fun _ => 0, fun _ => -1, ?_⟩
  ext x
  simp only [mem_empty_iff_false, mem_setOf_eq, LinearMap.zero_apply, false_iff, not_forall,
    not_le]
  exact ⟨0, by norm_num⟩

theorem abs_apply_le_norm (v : (EuclideanSpace ℝ (Fin 3))) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  have h := EuclideanSpace.norm_sq_eq v
  have hle : ‖v i‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i)
  rw [← h, Real.norm_eq_abs] at hle
  exact (abs_le_of_sq_le_sq' hle (norm_nonneg v)).2

theorem norm_le_of_abs_apply_le (v : (EuclideanSpace ℝ (Fin 3))) (r : ℝ) (h : ∀ i, |v i| ≤ r) : ‖v‖ ≤ 2 * r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans (h 0)
  have hsq := EuclideanSpace.norm_sq_eq v
  have hsum : ∑ j, ‖v j‖ ^ 2 ≤ ∑ _j : Fin 3, r ^ 2 := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn := norm_nonneg v
  have h3 : ‖v‖ ^ 2 ≤ 3 * r ^ 2 := by
    rw [hsq]; push_cast at hsum; linarith
  nlinarith

/-- Every point has arbitrarily small neighbourhoods that are compact `H`-polyhedra (cubes). -/
theorem exists_isHPoly_nhds (x : (EuclideanSpace ℝ (Fin 3))) {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : U ∈ 𝓝 x) :
    ∃ Q, IsHPoly Q ∧ Q ⊆ U ∧ Q ∈ 𝓝 x := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  set r := ε / 4 with hr
  have hr0 : 0 < r := by positivity
  let l : Fin (3 + 3) → (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ :=
    Fin.append (fun i => (EuclideanSpace.proj i : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ).toLinearMap)
      (fun i => -(EuclideanSpace.proj i : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ).toLinearMap)
  let c : Fin (3 + 3) → ℝ := Fin.append (fun i => x i + r) (fun i => r - x i)
  set Q : Set (EuclideanSpace ℝ (Fin 3)) := {p | ∀ j, l j p ≤ c j} with hQ
  have hmem : ∀ p, p ∈ Q ↔ ∀ i, |(p - x) i| ≤ r := by
    intro p
    simp only [hQ, mem_setOf_eq]
    constructor
    · intro h i
      have h1 := h (Fin.castAdd 3 i)
      have h2 := h (Fin.natAdd 3 i)
      simp only [l, c, Fin.append_left, Fin.append_right, LinearMap.neg_apply,
        ContinuousLinearMap.coe_coe, PiLp.proj_apply] at h1 h2
      rw [abs_le]
      simp only [PiLp.sub_apply]
      constructor <;> linarith
    · intro h j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · have := (abs_le.mp (h i))
        simp only [PiLp.sub_apply] at this
        simp only [l, c, Fin.append_left, ContinuousLinearMap.coe_coe,
          PiLp.proj_apply]
        linarith [this.2]
      · have := (abs_le.mp (h i))
        simp only [PiLp.sub_apply] at this
        simp only [l, c, Fin.append_right, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
          PiLp.proj_apply]
        linarith [this.1]
  have hsub : Q ⊆ Metric.closedBall x (ε / 2) := by
    intro p hp
    rw [Metric.mem_closedBall, dist_eq_norm]
    have := norm_le_of_abs_apply_le (p - x) r ((hmem p).mp hp)
    linarith
  refine ⟨Q, ⟨?_, 3 + 3, l, c, rfl⟩, ?_, ?_⟩
  · refine Metric.isCompact_of_isClosed_isBounded ?_ (Metric.isBounded_closedBall.subset hsub)
    exact IsHSet.isClosed ⟨3 + 3, l, c, rfl⟩
  · exact hsub.trans ((Metric.closedBall_subset_ball (by linarith)).trans hεU)
  · refine Filter.mem_of_superset (Metric.ball_mem_nhds x hr0) fun p hp => (hmem p).mpr ?_
    intro i
    rw [Metric.mem_ball, dist_eq_norm] at hp
    exact (abs_apply_le_norm _ i).trans hp.le

/-! ### Local piecewise-affine maps -/

theorem IsPAAt.shrink {f : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))} {y : (EuclideanSpace ℝ (Fin 3))} (h : IsPAAt f y) {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : U ∈ 𝓝 y) :
    ∃ (m : ℕ) (C : Fin m → Set (EuclideanSpace ℝ (Fin 3))) (A : Fin m → (EuclideanSpace ℝ (Fin 3)) →ᵃ[ℝ] (EuclideanSpace ℝ (Fin 3))),
      (∀ i, IsHPoly (C i) ∧ C i ⊆ U ∧ EqOn f (A i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝 y := by
  obtain ⟨m, C, A, hCA, hN⟩ := h
  obtain ⟨Q, hQ, hQU, hQy⟩ := exists_isHPoly_nhds y hU
  refine ⟨m, fun i => C i ∩ Q, A, fun i => ⟨(hCA i).1.inter hQ.isHSet,
    inter_subset_right.trans hQU, (hCA i).2.mono inter_subset_left⟩, ?_⟩
  rw [← iUnion_inter]
  exact inter_mem hN hQy

theorem IsPAAt.congr {f g : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))} {y : (EuclideanSpace ℝ (Fin 3))} (h : IsPAAt f y) (hfg : f =ᶠ[𝓝 y] g) :
    IsPAAt g y := by
  obtain ⟨m, C, A, hCA, hN⟩ := h.shrink hfg
  exact ⟨m, C, A, fun i => ⟨(hCA i).1, fun x hx => ((hCA i).2.1 hx).symm.trans
    ((hCA i).2.2 hx)⟩, hN⟩

theorem isPAAt_affine (B : (EuclideanSpace ℝ (Fin 3)) →ᵃ[ℝ] (EuclideanSpace ℝ (Fin 3))) (y : (EuclideanSpace ℝ (Fin 3))) : IsPAAt B y := by
  obtain ⟨Q, hQ, -, hQy⟩ := exists_isHPoly_nhds y (univ_mem (f := 𝓝 y))
  exact ⟨1, fun _ => Q, fun _ => B, fun _ => ⟨hQ, fun _ _ => rfl⟩, by rw [iUnion_const]; exact hQy⟩

theorem isPAAt_id (y : (EuclideanSpace ℝ (Fin 3))) : IsPAAt id y := by
  simpa using isPAAt_affine (AffineMap.id ℝ (EuclideanSpace ℝ (Fin 3))) y

theorem isPA_of_forall_isPAAt {f : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))} {s : Set (EuclideanSpace ℝ (Fin 3))} (hs : IsOpen s)
    (h : ∀ x ∈ s, IsPAAt f x) : IsPA f s := by
  intro x hx
  obtain ⟨m, C, A, hCA, hN⟩ := (h x hx).shrink (hs.mem_nhds hx)
  exact ⟨m, C, A, hCA, mem_nhdsWithin_of_mem_nhds hN⟩

theorem IsPA.isPAAt {f : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))} {s : Set (EuclideanSpace ℝ (Fin 3))} (hs : IsOpen s) (h : IsPA f s) {x : (EuclideanSpace ℝ (Fin 3))}
    (hx : x ∈ s) : IsPAAt f x := by
  obtain ⟨m, C, A, hCA, hN⟩ := h x hx
  exact ⟨m, C, A, fun i => ⟨(hCA i).1, (hCA i).2.2⟩, by rwa [hs.nhdsWithin_eq hx] at hN⟩

theorem IsPA.congr {f g : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))} {s : Set (EuclideanSpace ℝ (Fin 3))} (h : IsPA f s) (hfg : EqOn f g s) :
    IsPA g s := by
  intro x hx
  obtain ⟨m, C, A, hCA, hN⟩ := h x hx
  exact ⟨m, C, A, fun i => ⟨(hCA i).1, (hCA i).2.1, fun y hy =>
    (hfg ((hCA i).2.1 hy)).symm.trans ((hCA i).2.2 hy)⟩, hN⟩

theorem IsPA.mono {f : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))} {s t : Set (EuclideanSpace ℝ (Fin 3))} (hs : IsOpen s) (ht : IsOpen t) (h : IsPA f s)
    (hts : t ⊆ s) : IsPA f t :=
  isPA_of_forall_isPAAt ht fun _ hx => h.isPAAt hs (hts hx)

theorem isPA_empty (f : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) : IsPA f ∅ := fun _ hx => absurd hx (notMem_empty _)

/-- Composition of maps that are piecewise affine near the relevant points. -/
theorem IsPAAt.comp {f g : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))} {y z : (EuclideanSpace ℝ (Fin 3))} (hg : IsPAAt g z) (hf : IsPAAt f y)
    (hfc : ContinuousAt f y) (hyz : f y = z) : IsPAAt (g ∘ f) y := by
  subst hyz
  obtain ⟨m, C, A, hCA, hN⟩ := hf
  obtain ⟨m', D, B, hDB, hN'⟩ := hg
  let e := (finProdFinEquiv (m := m) (n := m')).symm
  refine ⟨m * m', fun k => C (e k).1 ∩ (A (e k).1) ⁻¹' D (e k).2,
    fun k => (B (e k).2).comp (A (e k).1), fun k => ?_, ?_⟩
  · refine ⟨(hCA (e k).1).1.inter ((hDB (e k).2).1.isHSet.preimage (A (e k).1)), ?_⟩
    rintro x ⟨hxC, hxD⟩
    simp only [Function.comp_apply, AffineMap.coe_comp]
    rw [(hCA _).2 hxC, (hDB _).2 hxD]
  · have h2 : f ⁻¹' (⋃ j, D j) ∈ 𝓝 y := hfc.preimage_mem_nhds hN'
    filter_upwards [hN, h2] with x hx1 hx2
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx1
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx2
    refine mem_iUnion.mpr ⟨finProdFinEquiv (i, j), ?_⟩
    simp only [e, Equiv.symm_apply_apply]
    refine ⟨hi, ?_⟩
    show A i x ∈ D j
    rw [← (hCA i).2 hi]
    exact hj

/-! ### Inverses of piecewise-affine homeomorphisms -/

theorem affine_injective_of_injOn (A : (EuclideanSpace ℝ (Fin 3)) →ᵃ[ℝ] (EuclideanSpace ℝ (Fin 3))) {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : (interior S).Nonempty)
    (h : InjOn A S) : Function.Injective A := by
  rw [← AffineMap.linear_injective_iff, injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨p, hp⟩ := hS
  have hcont : Continuous fun t : ℝ => t • v +ᵥ p := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t • v +ᵥ p ∈ interior S := by
    refine hcont.continuousAt.preimage_mem_nhds ?_
    simpa using isOpen_interior.mem_nhds hp
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    self_mem_nhdsWithin).exists (f := 𝓝[≠] (0 : ℝ))
  have hA : A (t • v +ᵥ p) = A p := by
    rw [AffineMap.map_vadd, map_smul, hv, smul_zero, zero_vadd]
  have := h (interior_subset ht) (interior_subset hp) hA
  rw [vadd_eq_add, add_eq_right, smul_eq_zero] at this
  exact this.resolve_left ht0

theorem interior_biUnion_eq_empty {ι : Type*} (F : Finset ι) (C : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (hc : ∀ i ∈ F, IsClosed (C i)) (he : ∀ i ∈ F, interior (C i) = ∅) :
    interior (⋃ i ∈ F, C i) = ∅ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [Finset.set_biUnion_insert, interior_union_isClosed_of_interior_empty
      (hc a (Finset.mem_insert_self a F))
      (ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
        (fun i hi => he i (Finset.mem_insert_of_mem hi)))]
    exact he a (Finset.mem_insert_self a F)

/-- The inverse of a partial homeomorphism that is piecewise affine near every point of its source
is piecewise affine near every point of its target. -/
theorem isPAAt_symm (T : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) (hT : ∀ x ∈ T.source, IsPAAt T x)
    {z : (EuclideanSpace ℝ (Fin 3))} (hz : z ∈ T.target) : IsPAAt T.symm z := by
  classical
  set y := T.symm z with hy_def
  have hy : y ∈ T.source := T.map_target hz
  obtain ⟨m, C, A, hCA, hN⟩ := (hT y hy).shrink (T.open_source.mem_nhds hy)
  -- the affine pieces on polyhedra with nonempty interior are invertible
  have hinj : ∀ i, (interior (C i)).Nonempty → Function.Injective (A i) := by
    intro i hi
    refine affine_injective_of_injOn (A i) hi ?_
    intro a ha b hb hab
    have h1 := (hCA i).2.2 ha
    have h2 := (hCA i).2.2 hb
    exact T.injOn ((hCA i).2.1 ha) ((hCA i).2.1 hb) (by rw [h1, h2]; exact hab)
  have hbij : ∀ i, (interior (C i)).Nonempty → Function.Bijective (A i) := by
    intro i hi
    refine ⟨hinj i hi, ?_⟩
    rw [← AffineMap.linear_surjective_iff]
    exact LinearMap.injective_iff_surjective.mp
      ((AffineMap.linear_injective_iff (A i)).mpr (hinj i hi))
  let Ae : ∀ i, (interior (C i)).Nonempty → (EuclideanSpace ℝ (Fin 3)) ≃ᵃ[ℝ] (EuclideanSpace ℝ (Fin 3)) := fun i hi =>
    AffineEquiv.ofBijective (hbij i hi)
  have hAe : ∀ i hi x, Ae i hi x = A i x := fun _ _ _ => rfl
  let D : Fin m → Set (EuclideanSpace ℝ (Fin 3)) := fun i =>
    if hi : (interior (C i)).Nonempty then (Ae i hi).symm ⁻¹' C i else ∅
  let B : Fin m → (EuclideanSpace ℝ (Fin 3)) →ᵃ[ℝ] (EuclideanSpace ℝ (Fin 3)) := fun i =>
    if hi : (interior (C i)).Nonempty then ((Ae i hi).symm : (EuclideanSpace ℝ (Fin 3)) →ᵃ[ℝ] (EuclideanSpace ℝ (Fin 3))) else AffineMap.id ℝ (EuclideanSpace ℝ (Fin 3))
  refine ⟨m, D, B, fun i => ?_, ?_⟩
  · by_cases hi : (interior (C i)).Nonempty
    · have hD : D i = (Ae i hi).symm ⁻¹' C i := dif_pos hi
      have hB : B i = ((Ae i hi).symm : (EuclideanSpace ℝ (Fin 3)) →ᵃ[ℝ] (EuclideanSpace ℝ (Fin 3))) := dif_pos hi
      have himg : (Ae i hi).symm ⁻¹' C i = A i '' C i := by
        ext w
        constructor
        · intro hw
          exact ⟨(Ae i hi).symm w, hw, by rw [← hAe i hi, AffineEquiv.apply_symm_apply]⟩
        · rintro ⟨x, hx, rfl⟩
          show (Ae i hi).symm (A i x) ∈ C i
          rw [← hAe i hi, AffineEquiv.symm_apply_apply]
          exact hx
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hD, himg]
        exact (hCA i).1.1.image (AffineMap.continuous_of_finiteDimensional (A i))
      · rw [hD]
        exact (hCA i).1.isHSet.preimage ((Ae i hi).symm : (EuclideanSpace ℝ (Fin 3)) →ᵃ[ℝ] (EuclideanSpace ℝ (Fin 3)))
      · rw [hD, hB]
        intro w hw
        have hx : (Ae i hi).symm w ∈ T.source := (hCA i).2.1 hw
        have hTw : T ((Ae i hi).symm w) = w := by
          rw [(hCA i).2.2 hw, ← hAe i hi, AffineEquiv.apply_symm_apply]
        simp only [AffineEquiv.coe_toAffineMap]
        conv_lhs => rw [← hTw]
        exact T.left_inv hx
    · have hD : D i = ∅ := dif_neg hi
      rw [hD]
      exact ⟨isHPoly_empty, fun _ h => absurd h (notMem_empty _)⟩
  · -- every point of `interior (⋃ C i)` lies in a piece with nonempty interior
    set N := ⋃ i, C i with hN_def
    have hfull : ∀ x ∈ interior N, ∃ i, (interior (C i)).Nonempty ∧ x ∈ C i := by
      intro x hx
      by_contra hno
      push Not at hno
      set G := ⋃ i ∈ Finset.univ.filter (fun i => (interior (C i)).Nonempty), C i
      have hG : IsClosed G := isClosed_biUnion_finset fun i _ => (hCA i).1.1.isClosed
      set W := interior N ∩ Gᶜ
      have hW : IsOpen W := isOpen_interior.inter hG.isOpen_compl
      have hxW : x ∈ W := by
        refine ⟨hx, fun hxG => ?_⟩
        simp only [G, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hxG
        obtain ⟨i, hi, hxi⟩ := hxG
        exact hno i hi hxi
      have hWsub : W ⊆ ⋃ i ∈ Finset.univ.filter (fun i => ¬ (interior (C i)).Nonempty), C i := by
        rintro w ⟨hw, hwG⟩
        obtain ⟨i, hi⟩ := mem_iUnion.mp (interior_subset hw)
        simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨i, fun hne => hwG ?_, hi⟩
        simp only [G, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, hne, hi⟩
      have hempty := interior_biUnion_eq_empty
        (Finset.univ.filter (fun i => ¬ (interior (C i)).Nonempty)) C
        (fun i _ => (hCA i).1.1.isClosed)
        (fun i hi => not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hi).2)
      have := interior_maximal hWsub hW hxW
      rw [hempty] at this
      exact this
    have himg : T '' interior N ∈ 𝓝 z := by
      have := T.image_mem_nhds hy (interior_mem_nhds.mpr hN)
      rwa [T.right_inv hz] at this
    refine Filter.mem_of_superset himg ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi, hxi⟩ := hfull x hx
    refine mem_iUnion.mpr ⟨i, ?_⟩
    show T x ∈ D i
    rw [show D i = (Ae i hi).symm ⁻¹' C i from dif_pos hi, mem_preimage, (hCA i).2.2 hxi,
      ← hAe i hi, AffineEquiv.symm_apply_apply]
    exact hxi

end OMAChartGluing

open Set Topology Filter

namespace OMAChartGluing


/-- The hypothesis of the step: PL homeomorphism approximation (the site's premise of `H3`). -/
def PLApprox : Prop :=
  ∀ (M₁ M₂ : Type) [TopologicalSpace M₁] [T2Space M₁] [SecondCountableTopology M₁]
    [MetricSpace M₂] [SecondCountableTopology M₂]
    (a₁ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁) (a₂ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂),
    (∀ e ∈ a₁.atlas, ∀ e' ∈ a₁.atlas, IsPA (e.symm.trans e') (e.symm.trans e').source) →
    (∀ e ∈ a₂.atlas, ∀ e' ∈ a₂.atlas, IsPA (e.symm.trans e') (e.symm.trans e').source) →
    ∀ (h : M₁ ≃ₜ M₂) (φ : M₁ → ℝ), Continuous φ → (∀ x : M₁, 0 < φ x) →
      ∃ f : M₁ ≃ₜ M₂,
        (∀ x : M₁, IsPAAt (a₂.chartAt (f x) ∘ f ∘ (a₁.chartAt x).symm) (a₁.chartAt x x)) ∧
        ∀ x : M₁, dist (f x) (h x) < φ x

theorem isPA_of_eqOnSource {T T' : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} (h : T ≈ T')
    (hT : IsPA T T.source) : IsPA T' T'.source := by
  rw [← h.source_eq]
  exact hT.congr h.eqOn

section Atlas

variable {X : Type} [TopologicalSpace X]

/-- A family of charts with piecewise-affine transition maps covering an open set `U`. -/
structure AtlasOn (U : Set X) where
  charts : Set (OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)))
  source_subset : ∀ e ∈ charts, e.source ⊆ U
  covers : ∀ x ∈ U, ∃ e ∈ charts, x ∈ e.source
  compat : ∀ e ∈ charts, ∀ e' ∈ charts, IsPA (e.symm.trans e') (e.symm.trans e').source

theorem isPA_symm_trans_self (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3))) :
    IsPA (e.symm.trans e) (e.symm.trans e).source := by
  refine (isPA_of_forall_isPAAt (e.symm.trans e).open_source fun x _ => isPAAt_id x).congr ?_
  intro x hx
  rw [OpenPartialHomeomorph.trans_source] at hx
  simp only [id, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
  exact (e.right_inv hx.1).symm

/-- The atlas made of one chart. -/
def AtlasOn.single (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3))) : AtlasOn e.source where
  charts := {e}
  source_subset := by rintro _ rfl; exact subset_rfl
  covers := fun x hx => ⟨e, rfl, hx⟩
  compat := by
    intro a ha b hb
    rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb]
    exact isPA_symm_trans_self e

/-- The empty atlas. -/
def AtlasOn.empty : AtlasOn (∅ : Set X) where
  charts := ∅
  source_subset := fun _ h => absurd h (notMem_empty _)
  covers := fun _ h => absurd h (notMem_empty _)
  compat := fun _ h => absurd h (notMem_empty _)

/-- Change the covered set along an equality. -/
def AtlasOn.congr {U V : Set X} (A : AtlasOn U) (h : U = V) : AtlasOn V where
  charts := A.charts
  source_subset := by subst h; exact A.source_subset
  covers := by subst h; exact A.covers
  compat := A.compat

/-- Union of two atlases whose charts are compatible. -/
def AtlasOn.union {U V : Set X} (A : AtlasOn U) (B : AtlasOn V)
    (h : ∀ e ∈ A.charts, ∀ e' ∈ B.charts, IsPA (e.symm.trans e') (e.symm.trans e').source ∧
      IsPA (e'.symm.trans e) (e'.symm.trans e).source) :
    AtlasOn (U ∪ V) where
  charts := A.charts ∪ B.charts
  source_subset := by
    rintro e (he | he)
    · exact (A.source_subset e he).trans subset_union_left
    · exact (B.source_subset e he).trans subset_union_right
  covers := by
    rintro x (hx | hx)
    · obtain ⟨e, he, hxe⟩ := A.covers x hx
      exact ⟨e, Or.inl he, hxe⟩
    · obtain ⟨e, he, hxe⟩ := B.covers x hx
      exact ⟨e, Or.inr he, hxe⟩
  compat := by
    rintro e (he | he) e' (he' | he')
    · exact A.compat e he e' he'
    · exact (h e he e' he').1
    · exact (h e' he' e he).2
    · exact B.compat e he e' he'

/-- Precompose every chart with the inverse of a homeomorphism preserving `U`. -/
def AtlasOn.transport {U : Set X} (A : AtlasOn U) (F : X ≃ₜ X) (hF : F '' U = U) :
    AtlasOn U where
  charts := (fun e => F.symm.transOpenPartialHomeomorph e) '' A.charts
  source_subset := by
    rintro _ ⟨e, he, rfl⟩ x hx
    simp only [Homeomorph.transOpenPartialHomeomorph_source, mem_preimage] at hx
    have : F.symm x ∈ U := A.source_subset e he hx
    rw [← hF]
    exact ⟨F.symm x, this, F.apply_symm_apply x⟩
  covers := by
    intro x hx
    have : F.symm x ∈ U := by
      rw [← hF] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      simpa using hu
    obtain ⟨e, he, hxe⟩ := A.covers _ this
    exact ⟨_, ⟨e, he, rfl⟩, by
      simp only [Homeomorph.transOpenPartialHomeomorph_source, mem_preimage]
      exact hxe⟩
  compat := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
    refine isPA_of_eqOnSource ?_ (A.compat e he e' he')
    constructor
    · ext y
      simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        Homeomorph.transOpenPartialHomeomorph_source, Homeomorph.transOpenPartialHomeomorph_target,
        mem_inter_iff, mem_preimage]
      simp [Homeomorph.transOpenPartialHomeomorph_symm_apply]
    · intro y _
      simp [OpenPartialHomeomorph.coe_trans, Homeomorph.transOpenPartialHomeomorph_symm_apply,
        Homeomorph.transOpenPartialHomeomorph_apply]

/-- The charted space made of an atlas covering everything. -/
noncomputable def AtlasOn.toChartedSpace (A : AtlasOn (univ : Set X)) : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X where
  atlas := A.charts
  chartAt x := Classical.choose (A.covers x (mem_univ x))
  mem_chart_source x := (Classical.choose_spec (A.covers x (mem_univ x))).2
  chart_mem_atlas x := (Classical.choose_spec (A.covers x (mem_univ x))).1

/-- A chart of the atlas around a point of `U`. -/
noncomputable def AtlasOn.chartFor {U : Set X} (A : AtlasOn U) (x : X) (hx : x ∈ U) :
    OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)) :=
  Classical.choose (A.covers x hx)

theorem AtlasOn.chartFor_mem {U : Set X} (A : AtlasOn U) (x : X) (hx : x ∈ U) :
    A.chartFor x hx ∈ A.charts :=
  (Classical.choose_spec (A.covers x hx)).1

theorem AtlasOn.mem_chartFor_source {U : Set X} (A : AtlasOn U) (x : X) (hx : x ∈ U) :
    x ∈ (A.chartFor x hx).source :=
  (Classical.choose_spec (A.covers x hx)).2

/-- The charted space on an open subset `O ⊆ U` given by restricting the charts of `A`. -/
noncomputable def AtlasOn.subtypeChartedSpace {U : Set X} (A : AtlasOn U)
    (O : TopologicalSpace.Opens X) (hOU : (O : Set X) ⊆ U) (hne : Nonempty O) :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) O where
  atlas := (fun e => e.subtypeRestr hne) '' A.charts
  chartAt x := (A.chartFor x (hOU x.2)).subtypeRestr hne
  mem_chart_source x := by
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact A.mem_chartFor_source x (hOU x.2)
  chart_mem_atlas x := ⟨_, A.chartFor_mem x (hOU x.2), rfl⟩

theorem AtlasOn.subtype_compat {U : Set X} (A : AtlasOn U)
    (O : TopologicalSpace.Opens X) (hOU : (O : Set X) ⊆ U) (hne : Nonempty O) :
    ∀ e ∈ (A.subtypeChartedSpace O hOU hne).atlas, ∀ e' ∈ (A.subtypeChartedSpace O hOU hne).atlas,
      IsPA (e.symm.trans e') (e.symm.trans e').source := by
  rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
  have h := OpenPartialHomeomorph.subtypeRestr_symm_trans_subtypeRestr hne e e'
  refine isPA_of_eqOnSource (Setoid.symm h) ?_
  rw [OpenPartialHomeomorph.restr_source, OpenPartialHomeomorph.restr_apply]
  exact (A.compat e he e' he').mono (e.symm.trans e').open_source
    ((e.symm.trans e').open_source.inter isOpen_interior) inter_subset_left

end Atlas

section Glue

variable {X : Type} [MetricSpace X] [SecondCountableTopology X]

theorem exists_dist_control {O : Set X} (hO : IsOpen O) :
    ∃ φ : O → ℝ, Continuous φ ∧ (∀ x, 0 < φ x) ∧ ∀ (x : O) (p : X), p ∉ O → φ x ≤ dist (x : X) p / 2 := by
  by_cases hne : Oᶜ.Nonempty
  · refine ⟨fun x => Metric.infDist (x : X) Oᶜ / 2,
      ((Metric.continuous_infDist_pt _).comp continuous_subtype_val).div_const 2, fun x => ?_,
      fun x p hp => ?_⟩
    · have := (hO.isClosed_compl.notMem_iff_infDist_pos hne).mp (notMem_compl_iff.mpr x.2)
      positivity
    · have := Metric.infDist_le_dist_of_mem (x := (x : X)) (mem_compl hp)
      linarith
  · refine ⟨fun _ => 1, continuous_const, fun _ => one_pos, fun x p hp => ?_⟩
    exact absurd ⟨p, hp⟩ hne

/-- Gluing step: two atlases on open sets give an atlas on their union. -/
theorem exists_atlasOn_union (hA : PLApprox) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (A : AtlasOn U) (B : AtlasOn V) : Nonempty (AtlasOn (U ∪ V)) := by
  classical
  set O := U ∩ V with hO_def
  have hO : IsOpen O := hU.inter hV
  by_cases hne : O.Nonempty
  swap
  · refine ⟨A.union B fun e he e' he' => ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
    · rw [OpenPartialHomeomorph.trans_source] at hy
      exact (hne ⟨e.symm y, A.source_subset e he (e.map_target hy.1),
        B.source_subset e' he' hy.2⟩).elim
    · rw [OpenPartialHomeomorph.trans_source] at hy
      exact (hne ⟨e'.symm y, A.source_subset e he hy.2,
        B.source_subset e' he' (e'.map_target hy.1)⟩).elim
  let Os : TopologicalSpace.Opens X := ⟨O, hO⟩
  have hne' : Nonempty Os := hne.to_subtype
  let a₁ := A.subtypeChartedSpace Os inter_subset_left hne'
  let a₂ := B.subtypeChartedSpace Os inter_subset_right hne'
  obtain ⟨φ, hφc, hφpos, hφle⟩ := exists_dist_control hO
  obtain ⟨f, hfPL, hfd⟩ := hA Os Os a₁ a₂ (A.subtype_compat Os inter_subset_left hne')
    (B.subtype_compat Os inter_subset_right hne') (Homeomorph.refl Os) φ hφc hφpos
  have hclose : ∀ x : Os, dist ((f x : Os) : X) (x : X) < φ x := fun x => by
    simpa [Subtype.dist_eq] using hfd x
  -- extend `f` by the identity outside `O`
  let Ff : X → X := fun x => if hx : x ∈ O then (f ⟨x, hx⟩ : X) else x
  let Fi : X → X := fun x => if hx : x ∈ O then (f.symm ⟨x, hx⟩ : X) else x
  have hFf_mem : ∀ (x : X) (hx : x ∈ O), Ff x = f ⟨x, hx⟩ := fun x hx => dif_pos hx
  have hFf_not : ∀ x, x ∉ O → Ff x = x := fun x hx => dif_neg hx
  have hFi_mem : ∀ (x : X) (hx : x ∈ O), Fi x = f.symm ⟨x, hx⟩ := fun x hx => dif_pos hx
  have hFi_not : ∀ x, x ∉ O → Fi x = x := fun x hx => dif_neg hx
  have hleft : ∀ x, Fi (Ff x) = x := by
    intro x
    by_cases hx : x ∈ O
    · rw [hFf_mem x hx, hFi_mem _ (f ⟨x, hx⟩).2]
      simp
    · rw [hFf_not x hx, hFi_not x hx]
  have hright : ∀ y, Ff (Fi y) = y := by
    intro y
    by_cases hy : y ∈ O
    · rw [hFi_mem y hy, hFf_mem _ (f.symm ⟨y, hy⟩).2]
      simp
    · rw [hFi_not y hy, hFf_not y hy]
  have hcontOn : ∀ g : Os ≃ₜ Os, ContinuousOn (fun x => if hx : x ∈ O then (g ⟨x, hx⟩ : X) else x) O := by
    intro g
    rw [continuousOn_iff_continuous_restrict]
    refine Continuous.congr (f := fun x : O => ((g x : Os) : X))
      (continuous_subtype_val.comp g.continuous) fun x => ?_
    change ((g x : Os) : X) = (if hx : (x : X) ∈ O then ((g ⟨x, hx⟩ : Os) : X) else x)
    rw [dif_pos x.2]
    rfl
  have hcontF : Continuous Ff := by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hx₀ : x₀ ∈ O
    · exact (hcontOn f).continuousAt (hO.mem_nhds hx₀)
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / 2, by positivity, ?_⟩
      intro x hx
      rw [hFf_not x₀ hx₀]
      by_cases hxO : x ∈ O
      · rw [hFf_mem x hxO]
        have h1 := hclose ⟨x, hxO⟩
        have h2 := hφle ⟨x, hxO⟩ x₀ hx₀
        have h3 := dist_triangle ((f ⟨x, hxO⟩ : Os) : X) x x₀
        simp only at h1 h2
        linarith
      · rw [hFf_not x hxO]
        linarith
  have hcontFi : Continuous Fi := by
    rw [continuous_iff_continuousAt]
    intro y₀
    by_cases hy₀ : y₀ ∈ O
    · exact (hcontOn f.symm).continuousAt (hO.mem_nhds hy₀)
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / 2, by positivity, ?_⟩
      intro y hy
      rw [hFi_not y₀ hy₀]
      by_cases hyO : y ∈ O
      · rw [hFi_mem y hyO]
        set x := f.symm ⟨y, hyO⟩
        have h1 := hclose x
        have hfx : f x = ⟨y, hyO⟩ := by simp [x]
        rw [hfx] at h1
        have h2 := hφle x y₀ hy₀
        have h3 := dist_triangle (x : X) y y₀
        simp only at h1
        rw [dist_comm] at h1
        linarith
      · rw [hFi_not y hyO]
        linarith
  let F : X ≃ₜ X :=
    { toFun := Ff, invFun := Fi, left_inv := hleft, right_inv := hright,
      continuous_toFun := hcontF, continuous_invFun := hcontFi }
  have hF : ∀ x, F x = Ff x := fun _ => rfl
  have hFsymm : ∀ x, F.symm x = Fi x := fun _ => rfl
  have hFU : F '' U = U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxO : x ∈ O
      · rw [hF, hFf_mem x hxO]
        exact (f ⟨x, hxO⟩).2.1
      · rw [hF, hFf_not x hxO]
        exact hx
    · intro hy
      refine ⟨Fi y, ?_, by rw [hF, hright]⟩
      by_cases hyO : y ∈ O
      · rw [hFi_mem y hyO]
        exact (f.symm ⟨y, hyO⟩).2.1
      · rw [hFi_not y hyO]
        exact hy
  refine ⟨(A.transport F hFU).union B ?_⟩
  rintro _ ⟨e, he, rfl⟩ e' he'
  set ê := F.symm.transOpenPartialHomeomorph e with hê
  set T := ê.symm.trans e' with hT
  have hTapply : ∀ y, T y = e' (Ff (e.symm y)) := fun y => by
    simp [hT, hê, OpenPartialHomeomorph.coe_trans, Homeomorph.transOpenPartialHomeomorph_symm_apply,
      hF]
  have hTsource : ∀ y, y ∈ T.source ↔ y ∈ e.target ∧ Ff (e.symm y) ∈ e'.source := by
    intro y
    simp [hT, hê, Homeomorph.transOpenPartialHomeomorph_symm_apply, hF]
  have hTat : ∀ y ∈ T.source, IsPAAt T y := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := (hTsource y).mp hy
    set p := e.symm y with hp_def
    have hpU : p ∈ U := A.source_subset e he (e.map_target hy1)
    have hpO : p ∈ O := by
      by_contra hpO
      rw [hFf_not p hpO] at hy2
      exact hpO ⟨hpU, B.source_subset e' he' hy2⟩
    set q : Os := ⟨p, hpO⟩
    have hFp : Ff p = (f q : X) := hFf_mem p hpO
    set eA := A.chartFor (q : X) (inter_subset_left q.2) with heA
    set eB := B.chartFor ((f q : Os) : X) (inter_subset_right (f q).2) with heB
    have heAmem : eA ∈ A.charts := A.chartFor_mem _ _
    have heBmem : eB ∈ B.charts := B.chartFor_mem _ _
    have hpA : p ∈ eA.source := A.mem_chartFor_source _ _
    have hFpB : Ff p ∈ eB.source := by rw [hFp]; exact B.mem_chartFor_source _ _
    -- the three pieces
    set P1 := e.symm.trans eA with hP1
    set P2 : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) := eB ∘ Ff ∘ eA.symm with hP2
    set P3 := eB.symm.trans e' with hP3
    have hyP1 : y ∈ P1.source := by
      rw [hP1, OpenPartialHomeomorph.trans_source]
      exact ⟨hy1, hpA⟩
    have hP1y : P1 y = eA p := rfl
    have h1 : IsPAAt P1 y := (A.compat e he eA heAmem).isPAAt P1.open_source hyP1
    have hzP3 : eB (Ff p) ∈ P3.source := by
      rw [hP3, OpenPartialHomeomorph.trans_source]
      refine ⟨eB.map_source hFpB, ?_⟩
      show eB.symm (eB (Ff p)) ∈ e'.source
      rw [eB.left_inv hFpB]
      exact hy2
    have h3 : IsPAAt P3 (eB (Ff p)) := (B.compat eB heBmem e' he').isPAAt P3.open_source hzP3
    have h2 : IsPAAt P2 (eA p) := by
      have hq := hfPL q
      have hc1 : a₁.chartAt q = eA.subtypeRestr hne' := rfl
      have hc2 : a₂.chartAt (f q) = eB.subtypeRestr hne' := rfl
      rw [hc1, hc2] at hq
      have hpt : (eA.subtypeRestr hne') q = eA p := rfl
      rw [hpt] at hq
      refine hq.congr ?_
      have htgt : eA p ∈ (eA.subtypeRestr hne').target := eA.map_subtype_source hne' (x := q) hpA
      filter_upwards [(eA.subtypeRestr hne').open_target.mem_nhds htgt] with w hw
      have hsymm := eA.subtypeRestr_symm_apply hne' hw
      simp only [Function.comp_apply] at hsymm ⊢
      set r := (eA.subtypeRestr hne').symm w
      have hr : Ff (eA.symm w) = (f r : X) := by
        rw [← hsymm, hFf_mem _ r.2]
      rw [hP2]
      simp only [Function.comp_apply, hr]
      rfl
    have hP2c : ContinuousAt P2 (eA p) := by
      have hc1 : ContinuousAt eA.symm (eA p) := eA.continuousAt_symm (eA.map_source hpA)
      have hc2 : ContinuousAt eB (Ff (eA.symm (eA p))) := by
        rw [eA.left_inv hpA]; exact eB.continuousAt hFpB
      have hc3 : ContinuousAt (Ff ∘ eA.symm) (eA p) :=
        ContinuousAt.comp (g := Ff) (f := eA.symm) hcontF.continuousAt hc1
      exact ContinuousAt.comp (g := eB) (f := Ff ∘ eA.symm) hc2 hc3
    have hP2val : P2 (eA p) = eB (Ff p) := by
      simp only [hP2, Function.comp_apply, eA.left_inv hpA]
    have h21 : IsPAAt (P2 ∘ P1) y := h2.comp h1 (P1.continuousAt hyP1) hP1y
    have h321 : IsPAAt (P3 ∘ (P2 ∘ P1)) y :=
      h3.comp h21 (hP2c.comp_of_eq (P1.continuousAt hyP1) hP1y) (by
        simp only [Function.comp_apply, hP1y, hP2val])
    refine h321.congr ?_
    have hN1 : P1.source ∈ 𝓝 y := P1.open_source.mem_nhds hyP1
    have hN2 : (fun y' => Ff (e.symm y')) ⁻¹' eB.source ∈ 𝓝 y :=
      (hcontF.continuousAt.comp (e.continuousAt_symm hy1)).preimage_mem_nhds
        (eB.open_source.mem_nhds hFpB)
    filter_upwards [hN1, hN2] with y' hy'1 hy'2
    rw [hP1, OpenPartialHomeomorph.trans_source] at hy'1
    have hy'A : e.symm y' ∈ eA.source := hy'1.2
    simp only [Function.comp_apply, hP1, hP2, hP3, OpenPartialHomeomorph.coe_trans,
      eA.left_inv hy'A, hTapply]
    rw [eB.left_inv hy'2]
  refine ⟨isPA_of_forall_isPAAt T.open_source hTat, ?_⟩
  show IsPA T.symm T.symm.source
  exact isPA_of_forall_isPAAt T.open_target fun z hz => isPAAt_symm T hTat hz

end Glue

section Induction

theorem exists_atlasOn_univ (hA : PLApprox) {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    Nonempty (AtlasOn (univ : Set M)) := by
  classical
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  have key : ∀ s : Finset M,
      Nonempty (AtlasOn (⋃ x ∈ s, (chartAt (EuclideanSpace ℝ (Fin 3)) x).source)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨AtlasOn.empty.congr (by simp)⟩
    | insert a s _ ih =>
      obtain ⟨A⟩ := ih
      have hUopen : IsOpen (⋃ x ∈ s, (chartAt (EuclideanSpace ℝ (Fin 3)) x).source) :=
        isOpen_biUnion fun x _ => (chartAt (EuclideanSpace ℝ (Fin 3)) x).open_source
      obtain ⟨C⟩ := exists_atlasOn_union hA hUopen (chartAt (EuclideanSpace ℝ (Fin 3)) a).open_source A
        (AtlasOn.single (chartAt (EuclideanSpace ℝ (Fin 3)) a))
      exact ⟨C.congr (by rw [Finset.set_biUnion_insert, union_comm])⟩
  obtain ⟨t, -, ht⟩ := (isCompact_univ (X := M)).elim_nhds_subcover
    (fun x : M => (chartAt (EuclideanSpace ℝ (Fin 3)) x).source) fun x _ => chart_source_mem_nhds (EuclideanSpace ℝ (Fin 3)) x
  obtain ⟨A⟩ := key t
  exact ⟨A.congr (univ_subset_iff.mp ht)⟩

theorem main_H3 : PLApprox → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [ConnectedSpace M],
    ∃ a : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M,
      ∀ e ∈ a.atlas, ∀ e' ∈ a.atlas, IsPA (e.symm.trans e') (e.symm.trans e').source := by
  intro hA M _ _ _ _ _ _
  obtain ⟨A⟩ := exists_atlasOn_univ hA (M := M)
  exact ⟨A.toChartedSpace, A.compat⟩

end Induction

end OMAChartGluing

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1.H3 :=
  OMAChartGluing.main_H3
