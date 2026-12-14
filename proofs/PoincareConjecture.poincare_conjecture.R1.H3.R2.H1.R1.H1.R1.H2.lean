import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1
import Mathlib

/-!
Proof of `OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1.H2`:
every compact connected Hausdorff piecewise-linear (PL) 3-manifold admits a finite,
pure 3-dimensional, locally flat geometric triangulation homeomorphic to `M`.

The PL polytope, subdivision, gluing, and triangulation-existence core is adapted from
`liao9yuan/differential-geometry-mathdb` (`9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568`,
`DifferentialGeometry/Topology/PiecewiseLinear/` and `SimplicialComplex/`):
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license (see upstream `LICENSE` and `NOTICE`).
Modifications: bundled into a single Mathlib-only Lean 4.33.1 file, pruned unused
stellar/cone/homology modules, removed `set_option` directives, and added an elementary
3D convex-geometry bridge proving pure 3D, triangle link cardinality 2, edge link
connectedness, and locally flat vertex-star embeddings without singular homology.
-/

universe u

section Mod_Polytope
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def IsHPolytope (C : Set E) : Prop :=
  IsCompact C ∧ ∃ (ι : Type) (_ : Finite ι) (l : ι → E →ₗ[ℝ] ℝ) (c : ι → ℝ),
    C = {x | ∀ i, l i x ≤ c i}

namespace IsHPolytope

variable {C D : Set E}

theorem isCompact (hC : IsHPolytope C) : IsCompact C := hC.1

theorem isClosed (hC : IsHPolytope C) : IsClosed C := hC.1.isClosed

theorem convex (hC : IsHPolytope C) : Convex ℝ C := by
  obtain ⟨_, ι, _, l, c, rfl⟩ := hC
  intro x hx y hy a b ha hb hab i
  rw [map_add, map_smul, map_smul]
  change a * l i x + b * l i y ≤ c i
  calc
    a * l i x + b * l i y ≤ a * c i + b * c i :=
      add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = c i := by rw [← add_mul, hab, one_mul]

theorem univ_of_subsingleton [Subsingleton E] : IsHPolytope (univ : Set E) :=
  ⟨isCompact_univ, Empty, inferInstance, fun i => i.elim, fun i => i.elim, by
    ext x
    simp⟩

theorem inter (hC : IsHPolytope C) (hD : IsHPolytope D) : IsHPolytope (C ∩ D) := by
  obtain ⟨hCc, ι, hι, l, c, rfl⟩ := hC
  obtain ⟨hDc, κ, hκ, m, d, rfl⟩ := hD
  have := hι
  have := hκ
  refine ⟨hCc.inter_right hDc.isClosed, ι ⊕ κ, inferInstance, Sum.elim l m, Sum.elim c d, ?_⟩
  ext x
  simp [Sum.forall]

theorem inter_preimage [FiniteDimensional ℝ E] (hC : IsHPolytope C) {D : Set F}
    (hD : IsHPolytope D) (A : E →ᵃ[ℝ] F) : IsHPolytope (C ∩ A ⁻¹' D) := by
  obtain ⟨hCc, ι, hι, l, c, rfl⟩ := hC
  obtain ⟨hDc, κ, hκ, m, d, rfl⟩ := hD
  have := hι
  have := hκ
  have hA : ∀ y, A y = A.linear y + A 0 := fun y => by simpa using A.map_vadd 0 y
  refine ⟨hCc.inter_right (hDc.isClosed.preimage A.continuous_of_finiteDimensional),
    ι ⊕ κ, inferInstance, Sum.elim l fun j => (m j).comp A.linear,
    Sum.elim c fun j => d j - m j (A 0), ?_⟩
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    LinearMap.comp_apply]
  refine and_congr Iff.rfl (forall_congr' fun j => ?_)
  rw [hA x, map_add]
  constructor <;> intro h <;> linarith

theorem image_affineEquiv [FiniteDimensional ℝ E] (hC : IsHPolytope C) (T : E ≃ᵃ[ℝ] F) :
    IsHPolytope (T '' C) := by
  obtain ⟨hCc, ι, hι, l, c, rfl⟩ := hC
  have := hι
  have hT : Continuous T := by simpa using T.toAffineMap.continuous_of_finiteDimensional
  have hS : ∀ y, T.symm y = T.symm.linear y + T.symm 0 := fun y => by
    simpa using T.symm.map_vadd 0 y
  refine ⟨hCc.image hT, ι, inferInstance, fun i => (l i).comp (T.symm.linear : F →ₗ[ℝ] E),
    fun i => c i - l i (T.symm 0), ?_⟩
  ext y
  simp only [mem_image, mem_ofPred_eq, LinearMap.comp_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    have hx' := hx i
    have h1 : T.symm.linear (T x) = x - T.symm 0 := by
      have h := hS (T x)
      rw [T.symm_apply_apply] at h
      exact eq_sub_of_add_eq h.symm
    rw [h1, map_sub]
    linarith
  · intro hy
    refine ⟨T.symm y, fun i => ?_, T.apply_symm_apply y⟩
    have h := hy i
    rw [hS y, map_add]
    linarith

end IsHPolytope

theorem exists_isHPolytope_subset_mem_nhds [FiniteDimensional ℝ E] {x : E} {U : Set E}
    (hU : U ∈ 𝓝 x) : ∃ C : Set E, IsHPolytope C ∧ C ⊆ U ∧ C ∈ 𝓝 x := by
  let L := (Module.finBasis ℝ E).equivFunL
  have hpre : L.symm ⁻¹' U ∈ 𝓝 (L x) :=
    L.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨L ⁻¹' Metric.closedBall (L x) (r / 2), ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← L.image_symm_eq_preimage]
    exact (isCompact_closedBall _ _).image L.symm.continuous
  · let Lℓ : E →ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := L.toLinearEquiv
    refine ⟨Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E), inferInstance,
      Sum.elim (fun i => (LinearMap.proj i).comp Lℓ) (fun i => -((LinearMap.proj i).comp Lℓ)),
      Sum.elim (fun i => L x i + r / 2) (fun i => r / 2 - L x i), ?_⟩
    ext y
    simp only [mem_preimage, Metric.mem_closedBall, mem_ofPred_eq, Sum.forall, Sum.elim_inl,
      Sum.elim_inr, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.neg_apply, Lℓ,
      LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
    rw [dist_pi_le_iff (by positivity)]
    simp only [Real.dist_eq, abs_le]
    constructor
    · intro h
      exact ⟨fun i => by linarith [(h i).2], fun i => by linarith [(h i).1]⟩
    · rintro ⟨h1, h2⟩ i
      exact ⟨by linarith [h2 i], by linarith [h1 i]⟩
  · intro y hy
    have hy' : L y ∈ Metric.ball (L x) r := Metric.closedBall_subset_ball (by linarith) hy
    simpa using hball hy'
  · exact L.continuous.continuousAt.preimage_mem_nhds
      (Metric.closedBall_mem_nhds _ (by positivity))

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Polytope

section Mod_Polyhedra
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def IsPolyhedron (P : Set E) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (C : ι → Set E), (∀ i, IsHPolytope (C i)) ∧ P = ⋃ i, C i

theorem IsHPolytope.isPolyhedron {C : Set E} (hC : IsHPolytope C) : IsPolyhedron C :=
  ⟨Unit, inferInstance, fun _ => C, fun _ => hC, (iUnion_const C).symm⟩

namespace IsPolyhedron

variable {P Q : Set E}

theorem isCompact (hP : IsPolyhedron P) : IsCompact P := by
  obtain ⟨ι, hι, C, hC, rfl⟩ := hP
  have := hι
  exact isCompact_iUnion fun i => (hC i).isCompact

theorem isClosed (hP : IsPolyhedron P) : IsClosed P := hP.isCompact.isClosed

theorem empty : IsPolyhedron (∅ : Set E) :=
  ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, by simp⟩

theorem union (hP : IsPolyhedron P) (hQ : IsPolyhedron Q) : IsPolyhedron (P ∪ Q) := by
  obtain ⟨ι, hι, C, hC, rfl⟩ := hP
  obtain ⟨κ, hκ, D, hD, rfl⟩ := hQ
  have := hι
  have := hκ
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim C D, fun i => ?_, ?_⟩
  · cases i <;> simp [hC, hD]
  · rw [iUnion_sum]
    simp

theorem iUnion {ι : Type*} [Finite ι] {P : ι → Set E} (hP : ∀ i, IsPolyhedron (P i)) :
    IsPolyhedron (⋃ i, P i) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  choose κ hκ C hC hP using hP
  have : ∀ i, Finite (κ i) := hκ
  refine ⟨Σ k : Fin n, κ (e.symm k), inferInstance, fun p => C (e.symm p.1) p.2,
    fun p => hC _ _, ?_⟩
  rw [iUnion_sigma]
  simp_rw [← hP]
  exact (e.symm.surjective.iUnion_comp P).symm

theorem finsetBiUnion {ι : Type*} (t : Finset ι) {P : ι → Set E} (hP : ∀ i, IsPolyhedron (P i)) :
    IsPolyhedron (⋃ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using IsPolyhedron.empty
  | insert j t hj ih =>
    rw [Finset.set_biUnion_insert]
    exact (hP j).union ih

theorem inter (hP : IsPolyhedron P) (hQ : IsPolyhedron Q) : IsPolyhedron (P ∩ Q) := by
  obtain ⟨ι, hι, C, hC, rfl⟩ := hP
  obtain ⟨κ, hκ, D, hD, rfl⟩ := hQ
  have := hι
  have := hκ
  refine ⟨ι × κ, inferInstance, fun p => C p.1 ∩ D p.2, fun p => (hC p.1).inter (hD p.2), ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iUnion, Prod.exists]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨i, j, hi, hj⟩
  · rintro ⟨i, j, hi, hj⟩
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩

theorem image_affineEquiv [FiniteDimensional ℝ E] (hP : IsPolyhedron P) (T : E ≃ᵃ[ℝ] F) :
    IsPolyhedron (T '' P) := by
  obtain ⟨ι, hι, C, hC, rfl⟩ := hP
  have := hι
  exact ⟨ι, inferInstance, fun i => T '' C i, fun i => (hC i).image_affineEquiv T, image_iUnion⟩

theorem inter_preimage [FiniteDimensional ℝ E] (hP : IsPolyhedron P) {Q : Set F}
    (hQ : IsPolyhedron Q) (A : E →ᵃ[ℝ] F) : IsPolyhedron (P ∩ A ⁻¹' Q) := by
  obtain ⟨ι, hι, C, hC, rfl⟩ := hP
  obtain ⟨κ, hκ, D, hD, rfl⟩ := hQ
  have := hι
  have := hκ
  refine ⟨ι × κ, inferInstance, fun p => C p.1 ∩ A ⁻¹' D p.2,
    fun p => (hC p.1).inter_preimage (hD p.2) A, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iUnion, mem_preimage, Prod.exists]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨i, j, hi, hj⟩
  · rintro ⟨i, j, hi, hj⟩
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩

end IsPolyhedron

theorem mem_convexHull_image_affineBasis_iff {ι : Type*} [Finite ι] (b : AffineBasis ι ℝ E)
    (S : Finset ι) {x : E} :
    x ∈ convexHull ℝ (b '' (S : Set ι)) ↔
      (∀ i, 0 ≤ b.coord i x) ∧ ∀ i, i ∉ S → b.coord i x = 0 := by
  classical
  cases nonempty_fintype ι
  constructor
  · intro hx
    rw [← Finset.coe_image, Finset.mem_convexHull] at hx
    obtain ⟨w, hw₀, hw₁, rfl⟩ := hx
    have hinj : Function.Injective b := b.ind.injective
    have hsum : ∑ i ∈ S, (w ∘ b) i = 1 := by
      rw [← hw₁, Finset.sum_image fun x _ y _ h => hinj h]
      rfl
    have hcm : (S.image b).centerMass w id = S.affineCombination ℝ b (w ∘ b) := by
      rw [Finset.centerMass_eq_of_sum_1 (S.image b) id hw₁,
        Finset.affineCombination_eq_linear_combination _ _ _ hsum,
        Finset.sum_image fun x _ y _ h => hinj h]
      rfl
    rw [hcm]
    refine ⟨fun i => ?_, fun i hi => b.coord_apply_combination_of_notMem hi hsum⟩
    by_cases hi : i ∈ S
    · rw [b.coord_apply_combination_of_mem hi hsum]
      exact hw₀ _ (Finset.mem_image_of_mem b hi)
    · rw [b.coord_apply_combination_of_notMem hi hsum]
  · rintro ⟨h0, hS⟩
    have hsum : ∑ i ∈ S, b.coord i x = 1 := by
      rw [← b.sum_coord_apply_eq_one x]
      exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hS i hi
    have hind : (S : Set ι).indicator (fun i => b.coord i x) = fun i => b.coord i x := by
      funext i
      by_cases hi : i ∈ S
      · rw [indicator_of_mem (Finset.mem_coe.mpr hi)]
      · rw [indicator_of_notMem (fun h => hi (Finset.mem_coe.mp h)), hS i hi]
    have hx : S.affineCombination ℝ b (fun i => b.coord i x) = x := by
      rw [Finset.affineCombination_indicator_subset _ _ (Finset.subset_univ S), hind,
        b.affineCombination_coord_eq_self]
    have hmem : S.centerMass (fun i => b.coord i x) b ∈ convexHull ℝ (b '' (S : Set ι)) :=
      Finset.centerMass_mem_convexHull S (fun i _ => h0 i) (by rw [hsum]; exact one_pos)
        fun i hi => mem_image_of_mem b (Finset.mem_coe.mpr hi)
    rw [Finset.centerMass_eq_of_sum_1 S b hsum] at hmem
    rw [← hx, Finset.affineCombination_eq_linear_combination _ _ _ hsum]
    exact hmem

theorem isHPolytope_convexHull_of_affineIndependent [FiniteDimensional ℝ E] (s : Finset E)
    (hs : AffineIndependent ℝ ((↑) : s → E)) : IsHPolytope (convexHull ℝ (s : Set E)) := by
  classical
  obtain ⟨t, hst, hti, htop⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  have htf : t.Finite := finite_set_of_fin_dim_affineIndependent ℝ hti
  have : Finite t := htf.to_subtype
  let : Fintype t := Fintype.ofFinite t
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin t
  let b : AffineBasis t ℝ E := ⟨((↑) : t → E), hti, by rw [Subtype.range_coe]; exact htop⟩
  let S : Finset t := Finset.univ.filter fun i : t => (i : E) ∈ s
  have hmemS : ∀ i : t, i ∈ S ↔ (i : E) ∈ s := fun i => by simp [S]
  have himage : b '' (S : Set t) = (s : Set E) := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (hmemS i).mp (Finset.mem_coe.mp hi)
    · intro hy
      exact ⟨⟨y, hst hy⟩, Finset.mem_coe.mpr ((hmemS _).mpr hy), rfl⟩
  have hcoord : ∀ (i : t) (y : E), b.coord i y = (b.coord i).linear y + b.coord i 0 :=
    fun i y => by simpa using (b.coord i).map_vadd 0 y
  refine ⟨s.finite_toSet.isCompact_convexHull ℝ, Fin m ⊕ Fin m, inferInstance,
    Sum.elim (fun j => -(b.coord (e.symm j)).linear)
      (fun j => if ((e.symm j : t) : E) ∈ s then 0 else (b.coord (e.symm j)).linear),
    Sum.elim (fun j => b.coord (e.symm j) 0)
      (fun j => if ((e.symm j : t) : E) ∈ s then 0 else -(b.coord (e.symm j) 0)), ?_⟩
  ext x
  rw [← himage, mem_convexHull_image_affineBasis_iff]
  simp only [mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply]
  constructor
  · rintro ⟨h0, hS⟩
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have := h0 (e.symm j)
      rw [hcoord] at this
      linarith
    · by_cases hj : ((e.symm j : t) : E) ∈ s
      · rw [if_pos hj, if_pos hj]
        simp
      · have := hS (e.symm j) (fun h => hj ((hmemS _).mp h))
        rw [hcoord] at this
        rw [if_neg hj, if_neg hj]
        linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · have := h1 (e i)
      rw [Equiv.symm_apply_apply] at this
      rw [hcoord]
      linarith
    · have hi' : (i : E) ∉ s := fun h => hi ((hmemS i).mpr h)
      have h2i := h2 (e i)
      rw [Equiv.symm_apply_apply, if_neg hi', if_neg hi'] at h2i
      have h1i := h1 (e i)
      rw [Equiv.symm_apply_apply] at h1i
      rw [hcoord]
      linarith

theorem isPolyhedron_convexHull_of_affineIndependent [FiniteDimensional ℝ E] (s : Finset E)
    (hs : AffineIndependent ℝ ((↑) : s → E)) : IsPolyhedron (convexHull ℝ (s : Set E)) :=
  (isHPolytope_convexHull_of_affineIndependent s hs).isPolyhedron

theorem isPolyhedron_space [FiniteDimensional ℝ E] (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] : IsPolyhedron K.space := by
  have h : K.space = ⋃ s : K.faces, convexHull ℝ ((s : Finset E) : Set E) := by
    rw [Geometry.SimplicialComplex.space, biUnion_eq_iUnion]
  rw [h]
  exact IsPolyhedron.iUnion fun s =>
    isPolyhedron_convexHull_of_affineIndependent _ (K.indep s.2)

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Polyhedra

section Mod_Barycentric
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem mem_convexHull_iff_exists_weights {s : Finset E} {x : E} :
    x ∈ convexHull ℝ (s : Set E) ↔
      ∃ w : E → ℝ, (∀ v ∈ s, 0 ≤ w v) ∧ ∑ v ∈ s, w v = 1 ∧ ∑ v ∈ s, w v • v = x := by
  rw [Finset.mem_convexHull]
  refine exists_congr fun w => and_congr_right fun _ => and_congr_right fun hw => ?_
  rw [Finset.centerMass_eq_of_sum_1 s id hw]
  exact Iff.rfl

theorem eq_on_of_sum_smul_eq {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    {w w' : E → ℝ} (hw : ∑ v ∈ s, w v = 1) (hw' : ∑ v ∈ s, w' v = 1)
    (h : ∑ v ∈ s, w v • v = ∑ v ∈ s, w' v • v) : ∀ v ∈ s, w v = w' v := by
  have hw₁ : ∑ i : s, w i = 1 := by
    rw [Finset.sum_coe_sort s w]
    exact hw
  have hw₂ : ∑ i : s, w' i = 1 := by
    rw [Finset.sum_coe_sort s w']
    exact hw'
  have key := (hs.affineCombination_eq_iff_eq (s := Finset.univ) hw₁ hw₂).mp ?_
  · intro v hv
    exact key ⟨v, hv⟩ (Finset.mem_univ _)
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁,
      Finset.affineCombination_eq_linear_combination _ _ _ hw₂]
    change ∑ i : s, w i • (i : E) = ∑ i : s, w' i • (i : E)
    rw [Finset.sum_coe_sort s (fun v => w v • v), Finset.sum_coe_sort s (fun v => w' v • v)]
    exact h

theorem mem_of_mem_convexHull_of_affineIndependent {s t : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (ht : t ⊆ s) {v : E} (hv : v ∈ s)
    (h : v ∈ convexHull ℝ (t : Set E)) : v ∈ t := by
  classical
  obtain ⟨w, -, hw₁, hwx⟩ := mem_convexHull_iff_exists_weights.mp h
  let w' : E → ℝ := fun u => if u ∈ t then w u else 0
  have hw'₁ : ∑ u ∈ s, w' u = 1 := by
    simp only [w']
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr ht]
    exact hw₁
  have hw'x : ∑ u ∈ s, w' u • u = v := by
    simp only [w', ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr ht]
    exact hwx
  let δ : E → ℝ := fun u => if u = v then 1 else 0
  have hδ₁ : ∑ u ∈ s, δ u = 1 := by simp [δ, hv]
  have hδx : ∑ u ∈ s, δ u • u = v := by simp [δ, ite_smul, hv]
  have hvv := eq_on_of_sum_smul_eq hs hw'₁ hδ₁ (hw'x.trans hδx.symm) v hv
  by_contra hvt
  simp [w', δ, hvt] at hvv

def openSimplex (s : Finset E) : Set E :=
  {x | ∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧ ∑ v ∈ s, w v = 1 ∧ ∑ v ∈ s, w v • v = x}

theorem openSimplex_subset_convexHull (s : Finset E) :
    openSimplex s ⊆ convexHull ℝ (s : Set E) := by
  rintro x ⟨w, hw₀, hw₁, hwx⟩
  exact mem_convexHull_iff_exists_weights.mpr ⟨w, fun v hv => (hw₀ v hv).le, hw₁, hwx⟩

theorem exists_openSimplex_of_mem_convexHull {s : Finset E} {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) : ∃ t ⊆ s, t.Nonempty ∧ x ∈ openSimplex t := by
  classical
  obtain ⟨w, hw₀, hw₁, hwx⟩ := mem_convexHull_iff_exists_weights.mp hx
  refine ⟨s.filter fun v => 0 < w v, Finset.filter_subset _ _, ?_, w,
    fun v hv => (Finset.mem_filter.mp hv).2, ?_, ?_⟩
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have h0 : ∑ v ∈ s, w v = 0 :=
      Finset.sum_eq_zero fun v hv => le_antisymm (not_lt.mp (hne hv)) (hw₀ v hv)
    linarith
  · rw [← hw₁]
    exact Finset.sum_filter_of_ne fun v hv hne => lt_of_le_of_ne (hw₀ v hv) (Ne.symm hne)
  · rw [← hwx]
    refine Finset.sum_filter_of_ne fun v hv hne => lt_of_le_of_ne (hw₀ v hv) fun h => hne ?_
    rw [← h, zero_smul]

theorem subset_convexHull_of_mem_openSimplex {s t u : Finset E}
    (ht : AffineIndependent ℝ ((↑) : t → E)) (hu : u ⊆ t)
    (hs : (s : Set E) ⊆ convexHull ℝ (t : Set E)) {x : E} (hx : x ∈ openSimplex s)
    (hxu : x ∈ convexHull ℝ (u : Set E)) : (s : Set E) ⊆ convexHull ℝ (u : Set E) := by
  classical
  obtain ⟨w, hw₀, hw₁, hwx⟩ := hx
  have hμ : ∀ v ∈ s, ∃ μ : E → ℝ, (∀ q ∈ t, 0 ≤ μ q) ∧ ∑ q ∈ t, μ q = 1 ∧ ∑ q ∈ t, μ q • q = v :=
    fun v hv => mem_convexHull_iff_exists_weights.mp (hs hv)
  choose! μ hμ₀ hμ₁ hμv using hμ
  let ν : E → ℝ := fun q => ∑ v ∈ s, w v * μ v q
  have hν₀ : ∀ q ∈ t, 0 ≤ ν q := fun q hq =>
    Finset.sum_nonneg fun v hv => mul_nonneg (hw₀ v hv).le (hμ₀ v hv q hq)
  have hν₁ : ∑ q ∈ t, ν q = 1 := by
    simp only [ν]
    rw [Finset.sum_comm, ← hw₁]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← Finset.mul_sum, hμ₁ v hv, mul_one]
  have key : ∀ v ∈ s, ∀ (a : ℝ) (y : E), ∑ q ∈ t, μ v q • q = y →
      a • y = ∑ q ∈ t, (a * μ v q) • q := by
    rintro v _ a y rfl
    rw [Finset.smul_sum]
    simp_rw [mul_smul]
  have hνx : ∑ q ∈ t, ν q • q = x := by
    simp only [ν, Finset.sum_smul]
    rw [Finset.sum_comm, ← hwx]
    exact Finset.sum_congr rfl fun v hv => (key v hv (w v) v (hμv v hv)).symm
  obtain ⟨ω, -, hω₁, hωx⟩ := mem_convexHull_iff_exists_weights.mp hxu
  let ω' : E → ℝ := fun q => if q ∈ u then ω q else 0
  have hω'₁ : ∑ q ∈ t, ω' q = 1 := by
    simp only [ω']
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hu]
    exact hω₁
  have hω'x : ∑ q ∈ t, ω' q • q = x := by
    simp only [ω', ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hu]
    exact hωx
  have heq := eq_on_of_sum_smul_eq ht hν₁ hω'₁ (hνx.trans hω'x.symm)
  have hμzero : ∀ v ∈ s, ∀ q ∈ t, q ∉ u → μ v q = 0 := by
    intro v hv q hq hqu
    have h0 : ∑ v' ∈ s, w v' * μ v' q = 0 := by
      have := heq q hq
      simp only [ν, ω', hqu, if_false] at this
      exact this
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun v' hv' =>
      mul_nonneg (hw₀ v' hv').le (hμ₀ v' hv' q hq)).mp h0 v hv
    rcases mul_eq_zero.mp hall with h | h
    · exact absurd h (hw₀ v hv).ne'
    · exact h
  intro v hv
  refine mem_convexHull_iff_exists_weights.mpr
    ⟨μ v, fun q hq => hμ₀ v hv q (hu hq), ?_, ?_⟩
  · exact (Finset.sum_subset hu fun q hq hqu => hμzero v hv q hq hqu).trans (hμ₁ v hv)
  · exact (Finset.sum_subset hu fun q hq hqu => by
      rw [hμzero v hv q hq hqu, zero_smul]).trans (hμv v hv)

theorem subset_of_mem_openSimplex_of_mem_convexHull {s t₁ t₂ : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (ht₁ : t₁ ⊆ s) (ht₂ : t₂ ⊆ s) {x : E}
    (hx₁ : x ∈ openSimplex t₁) (hx₂ : x ∈ convexHull ℝ (t₂ : Set E)) : t₁ ⊆ t₂ := by
  have h := subset_convexHull_of_mem_openSimplex hs ht₂
    ((subset_convexHull ℝ _).trans (convexHull_mono (Finset.coe_subset.mpr ht₁))) hx₁ hx₂
  intro v hv
  exact mem_of_mem_convexHull_of_affineIndependent hs ht₂ (ht₁ hv) (h (Finset.mem_coe.mpr hv))

theorem eq_of_mem_openSimplex_of_mem_openSimplex {s t₁ t₂ : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (ht₁ : t₁ ⊆ s) (ht₂ : t₂ ⊆ s) {x : E}
    (hx₁ : x ∈ openSimplex t₁) (hx₂ : x ∈ openSimplex t₂) : t₁ = t₂ :=
  Finset.Subset.antisymm
    (subset_of_mem_openSimplex_of_mem_convexHull hs ht₁ ht₂ hx₁
      (openSimplex_subset_convexHull _ hx₂))
    (subset_of_mem_openSimplex_of_mem_convexHull hs ht₂ ht₁ hx₂
      (openSimplex_subset_convexHull _ hx₁))

theorem exists_face_mem_openSimplex (K : Geometry.SimplicialComplex ℝ E) {x : E}
    (hx : x ∈ K.space) : ∃ t ∈ K.faces, x ∈ openSimplex t := by
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
  obtain ⟨t, hts, htne, hxt⟩ := exists_openSimplex_of_mem_convexHull hxs
  exact ⟨t, K.down_closed hs hts htne, hxt⟩

theorem face_subset_of_mem_openSimplex_of_mem_convexHull (K : Geometry.SimplicialComplex ℝ E)
    {s t : Finset E} (ht : t ∈ K.faces) (hs : s ∈ K.faces) {x : E} (hx : x ∈ openSimplex t)
    (hxs : x ∈ convexHull ℝ (s : Set E)) : t ⊆ s := by
  classical
  have hx' : x ∈ convexHull ℝ ((t ∩ s : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull ht hs ⟨openSimplex_subset_convexHull t hx, hxs⟩
  exact (subset_of_mem_openSimplex_of_mem_convexHull (K.indep ht) (Finset.Subset.refl t)
    Finset.inter_subset_left hx hx').trans Finset.inter_subset_right

theorem face_eq_of_mem_openSimplex (K : Geometry.SimplicialComplex ℝ E) {t₁ t₂ : Finset E}
    (h₁ : t₁ ∈ K.faces) (h₂ : t₂ ∈ K.faces) {x : E} (hx₁ : x ∈ openSimplex t₁)
    (hx₂ : x ∈ openSimplex t₂) : t₁ = t₂ :=
  Finset.Subset.antisymm
    (face_subset_of_mem_openSimplex_of_mem_convexHull K h₁ h₂ hx₁
      (openSimplex_subset_convexHull _ hx₂))
    (face_subset_of_mem_openSimplex_of_mem_convexHull K h₂ h₁ hx₂
      (openSimplex_subset_convexHull _ hx₁))

open Classical in
noncomputable def weights (s : Finset E) (x : E) : E → ℝ :=
  if h : x ∈ convexHull ℝ (s : Set E) then
    Classical.choose (mem_convexHull_iff_exists_weights.mp h)
  else 0

theorem weights_spec {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    (∀ v ∈ s, 0 ≤ weights s x v) ∧ ∑ v ∈ s, weights s x v = 1 ∧
      ∑ v ∈ s, weights s x v • v = x := by
  rw [weights, dif_pos hx]
  exact Classical.choose_spec (mem_convexHull_iff_exists_weights.mp hx)

theorem weights_nonneg {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) {v : E}
    (hv : v ∈ s) : 0 ≤ weights s x v :=
  (weights_spec hx).1 v hv

theorem sum_weights {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∑ v ∈ s, weights s x v = 1 :=
  (weights_spec hx).2.1

theorem sum_weights_smul {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∑ v ∈ s, weights s x v • v = x :=
  (weights_spec hx).2.2

theorem weights_eq {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) {w : E → ℝ} (hw : ∑ v ∈ s, w v = 1)
    (hwx : ∑ v ∈ s, w v • v = x) : ∀ v ∈ s, weights s x v = w v :=
  eq_on_of_sum_smul_eq hs (sum_weights hx) hw ((sum_weights_smul hx).trans hwx.symm)

theorem weights_combo {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) {a b : E}
    (ha : a ∈ convexHull ℝ (s : Set E)) (hb : b ∈ convexHull ℝ (s : Set E)) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α + β = 1) :
    ∀ v ∈ s, weights s (α • a + β • b) v = α * weights s a v + β * weights s b v := by
  have hmem : α • a + β • b ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ _) ha hb hα hβ hab
  refine weights_eq hs hmem ?_ ?_
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_weights ha,
      sum_weights hb, mul_one, mul_one, hab]
  · simp_rw [add_smul, mul_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, sum_weights_smul ha,
      sum_weights_smul hb]

theorem mem_openSimplex_iff_weights_pos {s t : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (ht : t ⊆ s) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) :
    x ∈ openSimplex t ↔ ∀ v ∈ s, 0 < weights s x v ↔ v ∈ t := by
  classical
  constructor
  · rintro ⟨w, hw₀, hw₁, hwx⟩ v hv
    let w' : E → ℝ := fun u => if u ∈ t then w u else 0
    have hw'₁ : ∑ u ∈ s, w' u = 1 := by
      simp only [w']
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr ht]
      exact hw₁
    have hw'x : ∑ u ∈ s, w' u • u = x := by
      simp only [w', ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr ht]
      exact hwx
    rw [weights_eq hs hx hw'₁ hw'x v hv]
    by_cases hvt : v ∈ t
    · simp [w', hvt, hw₀ v hvt]
    · simp [w', hvt]
  · intro h
    refine ⟨weights s x, fun v hv => (h v (ht hv)).mpr hv, ?_, ?_⟩
    · rw [← sum_weights hx]
      exact Finset.sum_subset ht fun v hv hvt =>
        le_antisymm (not_lt.mp (mt (h v hv).mp hvt)) (weights_nonneg hx hv)
    · refine (Finset.sum_subset ht fun v hv hvt => ?_).trans (sum_weights_smul hx)
      rw [le_antisymm (not_lt.mp (mt (h v hv).mp hvt)) (weights_nonneg hx hv), zero_smul]

theorem mem_openSimplex_self_iff {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    x ∈ openSimplex s ↔ ∀ v ∈ s, 0 < weights s x v := by
  rw [mem_openSimplex_iff_weights_pos hs (Finset.Subset.refl s) hx]
  exact forall₂_congr fun v hv => ⟨fun h => h.mpr hv, fun h => ⟨fun _ => hv, fun _ => h⟩⟩

theorem weights_sum_smul {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) {ι : Type*}
    (S : Finset ι) {p : ι → E} (hp : ∀ i ∈ S, p i ∈ convexHull ℝ (s : Set E)) {l : ι → ℝ}
    (hl : ∀ i ∈ S, 0 ≤ l i) (hl₁ : ∑ i ∈ S, l i = 1) :
    ∀ v ∈ s, weights s (∑ i ∈ S, l i • p i) v = ∑ i ∈ S, l i * weights s (p i) v := by
  have hmem : ∑ i ∈ S, l i • p i ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ _).sum_mem hl hl₁ hp
  refine weights_eq hs hmem ?_ ?_
  · rw [Finset.sum_comm, ← hl₁]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.mul_sum, sum_weights (hp i hi), mul_one]
  · simp_rw [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.smul_sum, sum_weights_smul (hp i hi)]

theorem mem_openSimplex_image_iff [DecidableEq E] {ι : Type*} {S : Finset ι} {f : ι → E}
    (hf : Set.InjOn f S) {x : E} :
    x ∈ openSimplex (S.image f) ↔
      ∃ l : ι → ℝ, (∀ i ∈ S, 0 < l i) ∧ ∑ i ∈ S, l i = 1 ∧ ∑ i ∈ S, l i • f i = x := by
  classical
  constructor
  · rintro ⟨w, hw₀, hw₁, hwx⟩
    refine ⟨w ∘ f, fun i hi => hw₀ _ (Finset.mem_image_of_mem f hi), ?_, ?_⟩
    · rw [← hw₁, Finset.sum_image fun i hi j hj h => hf hi hj h]
      rfl
    · rw [← hwx, Finset.sum_image fun i hi j hj h => hf hi hj h]
      rfl
  · rintro ⟨l, hl₀, hl₁, hlx⟩
    let w : E → ℝ := fun p => ∑ i ∈ S.filter fun i => f i = p, l i
    have hw : ∀ i ∈ S, w (f i) = l i := by
      intro i hi
      have hfilter : (S.filter fun j => f j = f i) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => hf h.1 hi h.2, fun h => by subst h; exact ⟨hi, rfl⟩⟩
      simp only [w, hfilter, Finset.sum_singleton]
    refine ⟨w, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      rw [hw i hi]
      exact hl₀ i hi
    · rw [Finset.sum_image fun i hi j hj h => hf hi hj h, ← hl₁]
      exact Finset.sum_congr rfl fun i hi => hw i hi
    · rw [Finset.sum_image fun i hi j hj h => hf hi hj h, ← hlx]
      exact Finset.sum_congr rfl fun i hi => by rw [hw i hi]

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Barycentric

section Mod_Subdivision
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def IsSubdivision (K' K : Geometry.SimplicialComplex ℝ E) : Prop :=
  K'.space = K.space ∧
    ∀ s ∈ K'.faces, ∃ t ∈ K.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)

namespace IsSubdivision

variable {K K' K'' : Geometry.SimplicialComplex ℝ E}

theorem refl (K : Geometry.SimplicialComplex ℝ E) : IsSubdivision K K :=
  ⟨rfl, fun s hs => ⟨s, hs, subset_rfl⟩⟩

theorem space_eq (h : IsSubdivision K' K) : K'.space = K.space := h.1

theorem exists_face_subset (h : IsSubdivision K' K) {s : Finset E} (hs : s ∈ K'.faces) :
    ∃ t ∈ K.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := h.2 s hs

theorem trans (h₁ : IsSubdivision K'' K') (h₂ : IsSubdivision K' K) : IsSubdivision K'' K := by
  refine ⟨h₁.1.trans h₂.1, fun s hs => ?_⟩
  obtain ⟨t, ht, hst⟩ := h₁.exists_face_subset hs
  obtain ⟨u, hu, htu⟩ := h₂.exists_face_subset ht
  exact ⟨u, hu, hst.trans htu⟩

theorem convexHull_subset_of_mem_openSimplex (h : IsSubdivision K' K) {t : Finset E}
    (ht : t ∈ K.faces) {s : Finset E} (hs : s ∈ K'.faces) {x : E} (hx : x ∈ openSimplex s)
    (hxt : x ∈ convexHull ℝ (t : Set E)) :
    convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  classical
  obtain ⟨t', ht', hst'⟩ := h.exists_face_subset hs
  have hx' : x ∈ convexHull ℝ ((t ∩ t' : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull ht ht' ⟨hxt, hst' (openSimplex_subset_convexHull s hx)⟩
  have hsub := subset_convexHull_of_mem_openSimplex (K.indep ht') Finset.inter_subset_right
    ((subset_convexHull ℝ _).trans hst') hx hx'
  exact (convexHull_min hsub (convex_convexHull ℝ _)).trans
    (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left))

theorem convexHull_eq_biUnion (h : IsSubdivision K' K) {t : Finset E} (ht : t ∈ K.faces) :
    convexHull ℝ (t : Set E) =
      ⋃ s ∈ {s ∈ K'.faces | convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)},
        convexHull ℝ (s : Set E) := by
  apply Subset.antisymm
  · intro x hx
    have hx' : x ∈ K'.space := h.1 ▸ K.convexHull_subset_space ht hx
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K' hx'
    exact mem_biUnion (x := s) ⟨hs, h.convexHull_subset_of_mem_openSimplex ht hs hxs hx⟩
      (openSimplex_subset_convexHull s hxs)
  · exact iUnion₂_subset fun s hs => hs.2

theorem exists_face_subset_of_mem (h : IsSubdivision K' K) {t : Finset E} (ht : t ∈ K.faces)
    {x : E} (hx : x ∈ convexHull ℝ (t : Set E)) :
    ∃ s ∈ K'.faces, x ∈ convexHull ℝ (s : Set E) ∧
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  have hx' : x ∈ K'.space := h.1 ▸ K.convexHull_subset_space ht hx
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K' hx'
  exact ⟨s, hs, openSimplex_subset_convexHull s hxs,
    h.convexHull_subset_of_mem_openSimplex ht hs hxs hx⟩

end IsSubdivision

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Subdivision

section Mod_Derived
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem image_filter_mem_eq {α β : Type*} [DecidableEq β] {f : α → β} {d : Finset α}
    {g : Finset β} (hg : g ⊆ d.image f) : (d.filter fun a => f a ∈ g).image f = g := by
  ext p
  constructor
  · intro hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp ha).2
  · intro hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hg hp)
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hp⟩, rfl⟩

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def IsFlag (K : Geometry.SimplicialComplex ℝ E) (d : Finset (Finset E)) : Prop :=
  (∀ s ∈ d, s ∈ K.faces) ∧ ∀ s ∈ d, ∀ t ∈ d, s ⊆ t ∨ t ⊆ s

namespace IsFlag

variable {K : Geometry.SimplicialComplex ℝ E} {d : Finset (Finset E)}

theorem mem_faces (h : IsFlag K d) {s : Finset E} (hs : s ∈ d) : s ∈ K.faces := h.1 s hs

theorem subset_or_subset (h : IsFlag K d) {s t : Finset E} (hs : s ∈ d) (ht : t ∈ d) :
    s ⊆ t ∨ t ⊆ s :=
  h.2 s hs t ht

theorem mono (h : IsFlag K d) {d' : Finset (Finset E)} (hd' : d' ⊆ d) : IsFlag K d' :=
  ⟨fun s hs => h.1 s (hd' hs), fun s hs t ht => h.2 s (hd' hs) t (hd' ht)⟩

theorem coe_subset_faces (h : IsFlag K d) : (d : Set (Finset E)) ⊆ K.faces :=
  fun s hs => h.1 s (Finset.mem_coe.mp hs)

theorem exists_top (h : IsFlag K d) (hd : d.Nonempty) : ∃ u ∈ d, ∀ s ∈ d, s ⊆ u := by
  obtain ⟨u, hu, hmax⟩ := d.exists_max_image Finset.card hd
  refine ⟨u, hu, fun s hs => ?_⟩
  rcases h.subset_or_subset hs hu with hsu | hus
  · exact hsu
  · exact (Finset.eq_of_subset_of_card_le hus (hmax s hs)).ge

theorem exists_mem_top_notMem (h : IsFlag K d) {s₀ : Finset E} (hs₀ : s₀ ∈ d)
    (htop : ∀ s ∈ d, s ⊆ s₀) : ∃ v ∈ s₀, ∀ s ∈ d, s ≠ s₀ → v ∉ s := by
  classical
  by_cases hrest : (d.erase s₀).Nonempty
  · obtain ⟨s₁, hs₁, htop₁⟩ := (h.mono (Finset.erase_subset s₀ d)).exists_top hrest
    have hss : s₁ ⊂ s₀ := Finset.ssubset_iff_subset_ne.mpr
      ⟨htop s₁ (Finset.mem_of_mem_erase hs₁), Finset.ne_of_mem_erase hs₁⟩
    obtain ⟨v, hv, hvs₁⟩ := Finset.exists_of_ssubset hss
    exact ⟨v, hv, fun s hs hne hvs => hvs₁ (htop₁ s (Finset.mem_erase.mpr ⟨hne, hs⟩) hvs)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hrest
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces (h.mem_faces hs₀)
    refine ⟨v, hv, fun s hs hne => ?_⟩
    have hmem : s ∈ d.erase s₀ := Finset.mem_erase.mpr ⟨hne, hs⟩
    rw [hrest] at hmem
    exact absurd hmem (Finset.notMem_empty s)

end IsFlag

section Derived

variable (K : Geometry.SimplicialComplex ℝ E) {c : Finset E → E}
  (hc : ∀ s ∈ K.faces, c s ∈ openSimplex s)

include hc

theorem injOn_faces_of_mem_openSimplex : Set.InjOn c K.faces := by
  intro s hs t ht h
  refine face_eq_of_mem_openSimplex K hs ht (hc s hs) ?_
  rw [h]
  exact hc t ht

theorem mem_convexHull_of_subset_of_mem_openSimplex {u s : Finset E} (hsu : s ⊆ u)
    (hs : s ∈ K.faces) : c s ∈ convexHull ℝ (u : Set E) :=
  convexHull_mono (Finset.coe_subset.mpr hsu) (openSimplex_subset_convexHull s (hc s hs))

theorem weights_pos_iff_of_mem_openSimplex {u s : Finset E} (hu : u ∈ K.faces) (hsu : s ⊆ u)
    (hs : s ∈ K.faces) {v : E} (hv : v ∈ u) : 0 < weights u (c s) v ↔ v ∈ s :=
  (mem_openSimplex_iff_weights_pos (K.indep hu) hsu
    (mem_convexHull_of_subset_of_mem_openSimplex K hc hsu hs)).mp (hc s hs) v hv

theorem IsFlag.injOn {d : Finset (Finset E)} (hd : IsFlag K d) :
    Set.InjOn c (d : Set (Finset E)) :=
  (injOn_faces_of_mem_openSimplex K hc).mono hd.coe_subset_faces

theorem mem_openSimplex_top [DecidableEq E] {d : Finset (Finset E)} (hd : IsFlag K d)
    {u : Finset E} (hu : u ∈ d) (htop : ∀ s ∈ d, s ⊆ u) {x : E}
    (hx : x ∈ openSimplex (d.image c)) : x ∈ openSimplex u := by
  obtain ⟨l, hl₀, hl₁, hlx⟩ := (mem_openSimplex_image_iff (hd.injOn K hc)).mp hx
  have huK := hd.mem_faces hu
  have hcs : ∀ s ∈ d, c s ∈ convexHull ℝ (u : Set E) := fun s hs =>
    mem_convexHull_of_subset_of_mem_openSimplex K hc (htop s hs) (hd.mem_faces hs)
  have hxu : x ∈ convexHull ℝ (u : Set E) := by
    rw [← hlx]
    exact (convex_convexHull ℝ _).sum_mem (fun s hs => (hl₀ s hs).le) hl₁ hcs
  rw [mem_openSimplex_self_iff (K.indep huK) hxu]
  intro v hv
  rw [← hlx, weights_sum_smul (K.indep huK) d hcs (fun s hs => (hl₀ s hs).le) hl₁ v hv]
  refine Finset.sum_pos' (fun s hs => mul_nonneg (hl₀ s hs).le (weights_nonneg (hcs s hs) hv))
    ⟨u, hu, mul_pos (hl₀ u hu) ?_⟩
  exact (weights_pos_iff_of_mem_openSimplex K hc huK (Finset.Subset.refl u) huK hv).mpr hv

theorem top_coeff_le {d d' : Finset (Finset E)} (hd : IsFlag K d)
    (hd' : IsFlag K d') {u : Finset E} (hu : u ∈ d) (htop : ∀ s ∈ d, s ⊆ u) (hu' : u ∈ d')
    (htop' : ∀ s ∈ d', s ⊆ u) {l l' : Finset E → ℝ} (hl₀ : ∀ s ∈ d, 0 < l s)
    (hl₁ : ∑ s ∈ d, l s = 1) (hl'₀ : ∀ s ∈ d', 0 < l' s) (hl'₁ : ∑ s ∈ d', l' s = 1)
    (heq : ∑ s ∈ d, l s • c s = ∑ s ∈ d', l' s • c s) : l' u ≤ l u := by
  classical
  have huK := hd.mem_faces hu
  have hcs : ∀ s ∈ d, c s ∈ convexHull ℝ (u : Set E) := fun s hs =>
    mem_convexHull_of_subset_of_mem_openSimplex K hc (htop s hs) (hd.mem_faces hs)
  have hcs' : ∀ s ∈ d', c s ∈ convexHull ℝ (u : Set E) := fun s hs =>
    mem_convexHull_of_subset_of_mem_openSimplex K hc (htop' s hs) (hd'.mem_faces hs)
  by_cases hrest : (d.erase u).Nonempty
  · obtain ⟨s₁, hs₁, htop₁⟩ := (hd.mono (Finset.erase_subset u d)).exists_top hrest
    have hs₁u : s₁ ⊂ u :=
      Finset.ssubset_iff_subset_ne.mpr ⟨htop s₁ (Finset.mem_of_mem_erase hs₁),
        Finset.ne_of_mem_erase hs₁⟩
    obtain ⟨v, hvu, hvs₁⟩ := Finset.exists_of_ssubset hs₁u
    have hw : weights u (∑ s ∈ d, l s • c s) v = weights u (∑ s ∈ d', l' s • c s) v := by
      rw [heq]
    rw [weights_sum_smul (K.indep huK) d hcs (fun s hs => (hl₀ s hs).le) hl₁ v hvu,
      weights_sum_smul (K.indep huK) d' hcs' (fun s hs => (hl'₀ s hs).le) hl'₁ v hvu] at hw
    have hleft : ∑ s ∈ d, l s * weights u (c s) v = l u * weights u (c u) v := by
      rw [← Finset.add_sum_erase d _ hu]
      have hzero : ∑ s ∈ d.erase u, l s * weights u (c s) v = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        have hvs : v ∉ s := fun hvs => hvs₁ (htop₁ s hs hvs)
        have h0 : weights u (c s) v = 0 :=
          le_antisymm (not_lt.mp (mt (weights_pos_iff_of_mem_openSimplex K hc huK
            (htop s (Finset.mem_of_mem_erase hs)) (hd.mem_faces (Finset.mem_of_mem_erase hs))
            hvu).mp hvs)) (weights_nonneg (hcs s (Finset.mem_of_mem_erase hs)) hvu)
        rw [h0, mul_zero]
      rw [hzero, add_zero]
    have hright : l' u * weights u (c u) v ≤ ∑ s ∈ d', l' s * weights u (c s) v :=
      Finset.single_le_sum (fun s hs => mul_nonneg (hl'₀ s hs).le (weights_nonneg (hcs' s hs) hvu))
        hu'
    have hpos : 0 < weights u (c u) v :=
      (weights_pos_iff_of_mem_openSimplex K hc huK (Finset.Subset.refl u) huK hvu).mpr hvu
    rw [hleft] at hw
    exact le_of_mul_le_mul_right (hw ▸ hright) hpos
  · rw [Finset.not_nonempty_iff_eq_empty] at hrest
    have hd1 : d = {u} := by
      ext s
      constructor
      · intro hs
        by_contra hne
        have : s ∈ d.erase u := Finset.mem_erase.mpr ⟨fun h => hne (h ▸ Finset.mem_singleton_self
            u), hs⟩
        rw [hrest] at this
        exact absurd this (Finset.notMem_empty s)
      · intro hs
        rw [Finset.mem_singleton] at hs
        exact hs ▸ hu
    have hlu : l u = 1 := by
      rw [hd1, Finset.sum_singleton] at hl₁
      exact hl₁
    rw [hlu]
    calc l' u ≤ ∑ s ∈ d', l' s := Finset.single_le_sum (fun s hs => (hl'₀ s hs).le) hu'
      _ = 1 := hl'₁

theorem eq_of_mem_openSimplex_image_aux [DecidableEq E] :
    ∀ (n : ℕ) {d d' : Finset (Finset E)}, d.card ≤ n → IsFlag K d → IsFlag K d' →
      d.Nonempty → d'.Nonempty → ∀ {x : E}, x ∈ openSimplex (d.image c) →
        x ∈ openSimplex (d'.image c) → d = d' := by
  intro n
  induction n with
  | zero =>
    intro d d' hcard _ _ hne _ _ _ _
    exact absurd (Finset.card_pos.mpr hne) (by omega)
  | succ n ih =>
    intro d d' hcard hd hd' hne hne' x hx hx'
    obtain ⟨u, hu, htop⟩ := hd.exists_top hne
    obtain ⟨u', hu', htop'⟩ := hd'.exists_top hne'
    have huu' : u = u' := face_eq_of_mem_openSimplex K (hd.mem_faces hu) (hd'.mem_faces hu')
      (mem_openSimplex_top K hc hd hu htop hx) (mem_openSimplex_top K hc hd' hu' htop' hx')
    subst huu'
    obtain ⟨l, hl₀, hl₁, hlx⟩ := (mem_openSimplex_image_iff (hd.injOn K hc)).mp hx
    obtain ⟨l', hl'₀, hl'₁, hl'x⟩ := (mem_openSimplex_image_iff (hd'.injOn K hc)).mp hx'
    have heq : ∑ s ∈ d, l s • c s = ∑ s ∈ d', l' s • c s := hlx.trans hl'x.symm
    have hlu : l u = l' u :=
      le_antisymm (top_coeff_le K hc hd' hd hu' htop' hu htop hl'₀ hl'₁ hl₀ hl₁ heq.symm)
        (top_coeff_le K hc hd hd' hu htop hu' htop' hl₀ hl₁ hl'₀ hl'₁ heq)
    have hrest : ∀ {e : Finset (Finset E)} {m : Finset E → ℝ}, u ∈ e → (∀ s ∈ e, 0 < m s) →
        ∑ s ∈ e, m s = 1 → m u < 1 → (e.erase u).Nonempty := by
      intro e m hue hm₀ hm₁ hmu
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h1 : ∑ s ∈ e, m s = m u := by
        rw [← Finset.add_sum_erase e _ hue, hemp, Finset.sum_empty, add_zero]
      rw [hm₁] at h1
      exact absurd h1.symm hmu.ne
    by_cases hlu1 : l u = 1
    · have hsingle : ∀ {e : Finset (Finset E)} {m : Finset E → ℝ}, IsFlag K e → u ∈ e →
          (∀ s ∈ e, 0 < m s) → ∑ s ∈ e, m s = 1 → m u = 1 → e = {u} := by
        intro e m _ hue hm₀ hm₁ hmu
        have hzero : ∑ s ∈ e.erase u, m s = 0 := by
          have := Finset.add_sum_erase e m hue
          rw [hm₁, hmu] at this
          linarith
        have hemp : e.erase u = ∅ := by
          by_contra hne
          have hpos : 0 < ∑ s ∈ e.erase u, m s :=
            Finset.sum_pos (fun s hs => hm₀ s (Finset.mem_of_mem_erase hs))
              (Finset.nonempty_iff_ne_empty.mpr hne)
          exact absurd hzero hpos.ne'
        ext s
        rw [Finset.mem_singleton]
        constructor
        · intro hs
          by_contra hne
          have : s ∈ e.erase u := Finset.mem_erase.mpr ⟨hne, hs⟩
          rw [hemp] at this
          exact absurd this (Finset.notMem_empty s)
        · intro hs
          exact hs ▸ hue
      rw [hsingle hd hu hl₀ hl₁ hlu1, hsingle hd' hu' hl'₀ hl'₁ (hlu ▸ hlu1)]
    · have hlt : l u < 1 :=
        lt_of_le_of_ne (hl₁ ▸ Finset.single_le_sum (fun s hs => (hl₀ s hs).le) hu) hlu1
      have hne₁ := hrest hu hl₀ hl₁ hlt
      have hne₁' := hrest hu' hl'₀ hl'₁ (hlu ▸ hlt)
      have hremainder : ∀ {e : Finset (Finset E)} {m : Finset E → ℝ}, IsFlag K e → u ∈ e →
          (∀ s ∈ e, 0 < m s) → ∑ s ∈ e, m s = 1 → ∑ s ∈ e, m s • c s = x → m u < 1 →
          (1 - m u)⁻¹ • (x - m u • c u) ∈ openSimplex ((e.erase u).image c) := by
        intro e m he hue hm₀ hm₁ hmx hmu
        rw [mem_openSimplex_image_iff ((he.mono (Finset.erase_subset u e)).injOn K hc)]
        have hne0 : 1 - m u ≠ 0 := (sub_pos.mpr hmu).ne'
        refine ⟨fun s => m s / (1 - m u),
          fun s hs => div_pos (hm₀ s (Finset.mem_of_mem_erase hs)) (sub_pos.mpr hmu), ?_, ?_⟩
        · simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, Finset.sum_erase_eq_sub hue, hm₁, mul_inv_cancel₀ hne0]
        · simp_rw [div_eq_inv_mul, mul_smul]
          rw [← Finset.smul_sum, Finset.sum_erase_eq_sub hue, hmx]
      have hyd := hremainder hd hu hl₀ hl₁ hlx hlt
      have hyd' := hremainder hd' hu' hl'₀ hl'₁ hl'x (hlu ▸ hlt)
      rw [hlu] at hyd
      have hcard' : (d.erase u).card ≤ n := by
        rw [Finset.card_erase_of_mem hu]
        omega
      have := ih hcard' (hd.mono (Finset.erase_subset u d)) (hd'.mono (Finset.erase_subset u d'))
        hne₁ hne₁' hyd hyd'
      rw [← Finset.insert_erase hu, ← Finset.insert_erase hu', this]

theorem eq_of_mem_openSimplex_image [DecidableEq E] {d d' : Finset (Finset E)} (hd : IsFlag K d)
    (hd' : IsFlag K d') (hne : d.Nonempty) (hne' : d'.Nonempty) {x : E}
    (hx : x ∈ openSimplex (d.image c)) (hx' : x ∈ openSimplex (d'.image c)) : d = d' :=
  eq_of_mem_openSimplex_image_aux K hc d.card le_rfl hd hd' hne hne' hx hx'

theorem weights_eq_zero_of_notMem {u s : Finset E} (hu : u ∈ K.faces) (hsu : s ⊆ u)
    (hs : s ∈ K.faces) {v : E} (hv : v ∈ u) (hvs : v ∉ s) : weights u (c s) v = 0 :=
  le_antisymm (not_lt.mp (mt (weights_pos_iff_of_mem_openSimplex K hc hu hsu hs hv).mp hvs))
    (weights_nonneg (mem_convexHull_of_subset_of_mem_openSimplex K hc hsu hs) hv)

theorem eq_zero_of_sum_smul_eq_zero {d : Finset (Finset E)} (hd : IsFlag K d) (hne : d.Nonempty)
    {m : Finset E → ℝ} (hm₀ : ∑ s ∈ d, m s = 0) (hmx : ∑ s ∈ d, m s • c s = 0) :
    ∀ s ∈ d, m s = 0 := by
  classical
  obtain ⟨u, hu, htop⟩ := hd.exists_top hne
  have huK := hd.mem_faces hu
  have hcs : ∀ s ∈ d, c s ∈ convexHull ℝ (u : Set E) := fun s hs =>
    mem_convexHull_of_subset_of_mem_openSimplex K hc (htop s hs) (hd.mem_faces hs)
  let a : Finset E → ℝ := fun s => max (m s) 0
  let b : Finset E → ℝ := fun s => max (-m s) 0
  have hab : ∀ s, a s - b s = m s := fun s => max_zero_sub_max_neg_zero_eq_self (m s)
  have ha₀ : ∀ s, 0 ≤ a s := fun s => le_max_right _ _
  have hb₀ : ∀ s, 0 ≤ b s := fun s => le_max_right _ _
  have hsum : ∑ s ∈ d, a s = ∑ s ∈ d, b s := by
    have h := hm₀
    simp_rw [← hab, Finset.sum_sub_distrib] at h
    exact sub_eq_zero.mp h
  have hsmul : ∑ s ∈ d, a s • c s = ∑ s ∈ d, b s • c s := by
    have h := hmx
    simp_rw [← hab, sub_smul, Finset.sum_sub_distrib] at h
    exact sub_eq_zero.mp h
  by_cases hW : ∑ s ∈ d, a s = 0
  · have ha : ∀ s ∈ d, a s = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => ha₀ s).mp hW
    have hb : ∀ s ∈ d, b s = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hb₀ s).mp (hsum ▸ hW)
    intro s hs
    rw [← hab s, ha s hs, hb s hs, sub_zero]
  · have hWpos : 0 < ∑ s ∈ d, a s :=
      lt_of_le_of_ne (Finset.sum_nonneg fun s _ => ha₀ s) (Ne.symm hW)
    set W := ∑ s ∈ d, a s with hWdef
    have hla : ∀ s ∈ d, 0 ≤ a s / W := fun s _ => div_nonneg (ha₀ s) hWpos.le
    have hlb : ∀ s ∈ d, 0 ≤ b s / W := fun s _ => div_nonneg (hb₀ s) hWpos.le
    have hla₁ : ∑ s ∈ d, a s / W = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, mul_inv_cancel₀ hWpos.ne']
    have hlb₁ : ∑ s ∈ d, b s / W = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← hsum, mul_inv_cancel₀ hWpos.ne']
    have hpts : ∑ s ∈ d, (a s / W) • c s = ∑ s ∈ d, (b s / W) • c s := by
      simp_rw [div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
      rw [hsmul]
    have hweights : ∀ v ∈ u, ∑ s ∈ d, a s / W * weights u (c s) v =
        ∑ s ∈ d, b s / W * weights u (c s) v := by
      intro v hv
      rw [← weights_sum_smul (K.indep huK) d hcs hla hla₁ v hv,
        ← weights_sum_smul (K.indep huK) d hcs hlb hlb₁ v hv, hpts]
    set S := d.filter fun s => m s ≠ 0 with hSdef
    have hSflag : IsFlag K S := hd.mono (Finset.filter_subset _ _)
    have hSne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
      apply hW
      exact Finset.sum_eq_zero fun s hs => by
        have : m s = 0 := not_not.mp (hemp hs)
        simp [a, this]
    obtain ⟨s₀, hs₀, htop₀⟩ := hSflag.exists_top hSne
    obtain ⟨v, hv, hvs⟩ := hSflag.exists_mem_top_notMem hs₀ htop₀
    have hs₀d : s₀ ∈ d := Finset.mem_of_mem_filter s₀ hs₀
    have hvu : v ∈ u := htop s₀ hs₀d hv
    have hsingle : ∀ f : Finset E → ℝ, (∀ s ∈ d, m s = 0 → f s = 0) →
        ∑ s ∈ d, f s * weights u (c s) v = f s₀ * weights u (c s₀) v := by
      intro f hf
      refine Finset.sum_eq_single s₀ (fun s hs hne => ?_) fun h => absurd hs₀d h
      by_cases hms : m s = 0
      · rw [hf s hs hms, zero_mul]
      · have hsS : s ∈ S := Finset.mem_filter.mpr ⟨hs, hms⟩
        rw [weights_eq_zero_of_notMem K hc huK (htop s hs) (hd.mem_faces hs) hvu
          (hvs s hsS hne), mul_zero]
    have hkey := hweights v hvu
    rw [hsingle (fun s => a s / W) fun s _ hms => by simp [a, hms],
      hsingle (fun s => b s / W) fun s _ hms => by simp [b, hms]] at hkey
    have hpos : 0 < weights u (c s₀) v :=
      (weights_pos_iff_of_mem_openSimplex K hc huK (htop s₀ hs₀d) (hd.mem_faces hs₀d) hvu).mpr hv
    have hab₀ : a s₀ / W = b s₀ / W := mul_right_cancel₀ hpos.ne' hkey
    have hms₀ : m s₀ = 0 := by
      rw [← hab s₀, sub_eq_zero]
      exact (div_left_inj' hWpos.ne').mp hab₀
    exact absurd hms₀ (Finset.mem_filter.mp hs₀).2

theorem affineIndependent_image [DecidableEq E] {d : Finset (Finset E)} (hd : IsFlag K d)
    (hne : d.Nonempty) : AffineIndependent ℝ ((↑) : ((d.image c : Finset E) : Set E) → E) := by
  have hind : AffineIndependent ℝ fun s : d => c s := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hvs
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hvs
    let m : Finset E → ℝ := fun s => if h : s ∈ d then w ⟨s, h⟩ else 0
    have hm : ∀ i : d, m i = w i := fun i => by simp [m, i.2]
    have hm₀ : ∑ s ∈ d, m s = 0 := by
      rw [← Finset.sum_coe_sort d m]
      simp_rw [hm]
      exact hw
    have hmx : ∑ s ∈ d, m s • c s = 0 := by
      rw [← Finset.sum_coe_sort d (fun s => m s • c s)]
      simp_rw [hm]
      exact hvs
    intro i
    rw [← hm i]
    exact eq_zero_of_sum_smul_eq_zero K hc hd hne hm₀ hmx i i.2
  have hrange : Set.range (fun s : d => c s) = ((d.image c : Finset E) : Set E) := by
    ext y
    simp [Finset.coe_image]
  have h := hind.range
  rwa [hrange] at h

noncomputable def derived [DecidableEq E] : Geometry.SimplicialComplex ℝ E where
  faces := {f | ∃ d : Finset (Finset E), IsFlag K d ∧ d.Nonempty ∧ f = d.image c}
  isRelLowerSet_faces := by
    rintro f ⟨d, hd, hne, rfl⟩
    refine ⟨hne.image c, fun g hgf hg => ?_⟩
    refine ⟨d.filter fun s => c s ∈ g, hd.mono (Finset.filter_subset _ _), ?_,
      (image_filter_mem_eq hgf).symm⟩
    obtain ⟨p, hp⟩ := hg
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (hgf hp)
    exact ⟨s, Finset.mem_filter.mpr ⟨hs, hp⟩⟩
  indep := by
    rintro f ⟨d, hd, hne, rfl⟩
    exact affineIndependent_image K hc hd hne
  inter_subset_convexHull := by
    rintro f g ⟨d, hd, hne, rfl⟩ ⟨d', hd', hne', rfl⟩ x ⟨hxf, hxg⟩
    obtain ⟨T, hTf, hTne, hxT⟩ := exists_openSimplex_of_mem_convexHull hxf
    obtain ⟨T', hTg, hTne', hxT'⟩ := exists_openSimplex_of_mem_convexHull hxg
    rw [← image_filter_mem_eq hTf] at hxT
    rw [← image_filter_mem_eq hTg] at hxT'
    have heT : (d.filter fun s => c s ∈ T).Nonempty := by
      obtain ⟨p, hp⟩ := hTne
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (hTf hp)
      exact ⟨s, Finset.mem_filter.mpr ⟨hs, hp⟩⟩
    have heT' : (d'.filter fun s => c s ∈ T').Nonempty := by
      obtain ⟨p, hp⟩ := hTne'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (hTg hp)
      exact ⟨s, Finset.mem_filter.mpr ⟨hs, hp⟩⟩
    have heq := eq_of_mem_openSimplex_image K hc (hd.mono (Finset.filter_subset _ _))
      (hd'.mono (Finset.filter_subset _ _)) heT heT' hxT hxT'
    refine convexHull_mono ?_ (openSimplex_subset_convexHull _ hxT)
    intro p hp
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    refine ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem c (Finset.mem_of_mem_filter s hs)), ?_⟩
    rw [heq] at hs
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem c (Finset.mem_of_mem_filter s hs))

theorem mem_derived_faces_iff [DecidableEq E] {f : Finset E} :
    f ∈ (derived K hc).faces ↔ ∃ d : Finset (Finset E), IsFlag K d ∧ d.Nonempty ∧ f = d.image c :=
  Iff.rfl

theorem exists_flag_of_mem_openSimplex_aux [DecidableEq E] :
    ∀ (n : ℕ) {u : Finset E}, u.card ≤ n → u ∈ K.faces → ∀ {x : E}, x ∈ openSimplex u →
      ∃ d : Finset (Finset E), IsFlag K d ∧ d.Nonempty ∧ (∀ s ∈ d, s ⊆ u) ∧
        x ∈ convexHull ℝ ((d.image c : Finset E) : Set E) := by
  intro n
  induction n with
  | zero =>
    intro u hcard hu x _
    exact absurd (Finset.card_pos.mpr (K.nonempty_of_mem_faces hu)) (by omega)
  | succ n ih =>
    intro u hcard hu x hx
    have hindep := K.indep hu
    have hxu : x ∈ convexHull ℝ (u : Set E) := openSimplex_subset_convexHull u hx
    have hcu : c u ∈ convexHull ℝ (u : Set E) := openSimplex_subset_convexHull u (hc u hu)
    have hw : ∀ v ∈ u, 0 < weights u x v := (mem_openSimplex_self_iff hindep hxu).mp hx
    have hμ : ∀ v ∈ u, 0 < weights u (c u) v := (mem_openSimplex_self_iff hindep hcu).mp (hc u hu)
    obtain ⟨v₀, hv₀, hmin⟩ :=
      u.exists_min_image (fun v => weights u x v / weights u (c u) v) (K.nonempty_of_mem_faces hu)
    set r := weights u x v₀ / weights u (c u) v₀ with hrdef
    have hrpos : 0 < r := div_pos (hw v₀ hv₀) (hμ v₀ hv₀)
    have hrle : ∀ v ∈ u, r * weights u (c u) v ≤ weights u x v := fun v hv =>
      (le_div_iff₀ (hμ v hv)).mp (hmin v hv)
    have hr1 : r ≤ 1 := by
      have h1 : ∑ v ∈ u, r * weights u (c u) v ≤ ∑ v ∈ u, weights u x v :=
        Finset.sum_le_sum hrle
      rw [← Finset.mul_sum, sum_weights hcu, sum_weights hxu, mul_one] at h1
      exact h1
    by_cases hr : r = 1
    · have hle : ∀ v ∈ u, weights u (c u) v ≤ weights u x v := fun v hv => by
        simpa [hr] using hrle v hv
      have hwμ : ∀ v ∈ u, weights u (c u) v = weights u x v :=
        (Finset.sum_eq_sum_iff_of_le hle).mp (by rw [sum_weights hcu, sum_weights hxu])
      have hxc : x = c u := by
        rw [← sum_weights_smul hxu, ← sum_weights_smul hcu]
        exact Finset.sum_congr rfl fun v hv => by rw [hwμ v hv]
      refine ⟨{u}, ⟨fun s hs => ?_, fun s hs t ht => ?_⟩, Finset.singleton_nonempty u,
        fun s hs => ?_, ?_⟩
      · rw [Finset.mem_singleton] at hs
        exact hs ▸ hu
      · rw [Finset.mem_singleton] at hs ht
        exact Or.inl (hs ▸ ht ▸ Finset.Subset.refl u)
      · rw [Finset.mem_singleton] at hs
        exact hs ▸ Finset.Subset.refl u
      · rw [Finset.image_singleton, Finset.coe_singleton, hxc]
        exact subset_convexHull ℝ _ (mem_singleton _)
    · have hrlt : r < 1 := lt_of_le_of_ne hr1 hr
      have h1r : 0 < 1 - r := sub_pos.mpr hrlt
      let w' : E → ℝ := fun v => (weights u x v - r * weights u (c u) v) / (1 - r)
      have hw'₀ : ∀ v ∈ u, 0 ≤ w' v := fun v hv =>
        div_nonneg (sub_nonneg.mpr (hrle v hv)) h1r.le
      have hw'₁ : ∑ v ∈ u, w' v = 1 := by
        simp only [w']
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_weights hxu,
          sum_weights hcu, mul_one, mul_inv_cancel₀ h1r.ne']
      set y := ∑ v ∈ u, w' v • v with hydef
      have hy : y ∈ convexHull ℝ (u : Set E) :=
        mem_convexHull_iff_exists_weights.mpr ⟨w', hw'₀, hw'₁, rfl⟩
      have hwy : ∀ v ∈ u, weights u y v = w' v := weights_eq hindep hy hw'₁ rfl
      have hw'v₀ : w' v₀ = 0 := by
        simp only [w', hrdef]
        rw [div_mul_cancel₀ _ (hμ v₀ hv₀).ne', sub_self, zero_div]
      obtain ⟨t, htu, htne, hyt⟩ := exists_openSimplex_of_mem_convexHull hy
      have htne' : t ≠ u := by
        intro htu'
        subst htu'
        have := (mem_openSimplex_self_iff hindep hy).mp hyt v₀ hv₀
        rw [hwy v₀ hv₀, hw'v₀] at this
        exact lt_irrefl _ this
      have htss : t ⊂ u := Finset.ssubset_iff_subset_ne.mpr ⟨htu, htne'⟩
      have htK : t ∈ K.faces := K.down_closed hu htu htne
      have hcard' : t.card ≤ n := by
        have := Finset.card_lt_card htss
        omega
      obtain ⟨d₁, hd₁, hne₁, htop₁, hyd₁⟩ := ih hcard' htK hyt
      refine ⟨insert u d₁, ⟨fun s hs => ?_, fun s hs t' ht' => ?_⟩,
        Finset.insert_nonempty u d₁, fun s hs => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hs with hsu | hs
        · rw [hsu]
          exact hu
        · exact hd₁.mem_faces hs
      · rcases Finset.mem_insert.mp hs with hsu | hs <;>
          rcases Finset.mem_insert.mp ht' with htu' | ht'
        · rw [hsu, htu']
          exact Or.inl (Finset.Subset.refl _)
        · rw [hsu]
          exact Or.inr ((htop₁ t' ht').trans htu)
        · rw [htu']
          exact Or.inl ((htop₁ s hs).trans htu)
        · exact hd₁.subset_or_subset hs ht'
      · rcases Finset.mem_insert.mp hs with hsu | hs
        · rw [hsu]
        · exact (htop₁ s hs).trans htu
      · have hx' : x = r • c u + (1 - r) • y := by
          rw [hydef, ← sum_weights_smul hxu, ← sum_weights_smul hcu]
          simp_rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [smul_smul, smul_smul, ← add_smul]
          congr 1
          simp only [w']
          field_simp
          ring
        rw [hx']
        refine (convex_convexHull ℝ _) ?_ ?_ hrpos.le h1r.le (by ring)
        · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem c (Finset.mem_insert_self u d₁)))
        · exact convexHull_mono (Finset.coe_subset.mpr
            (Finset.image_subset_image (Finset.subset_insert u d₁))) hyd₁

theorem exists_flag_of_mem_openSimplex [DecidableEq E] {u : Finset E} (hu : u ∈ K.faces) {x : E}
    (hx : x ∈ openSimplex u) :
    ∃ d : Finset (Finset E), IsFlag K d ∧ d.Nonempty ∧ (∀ s ∈ d, s ⊆ u) ∧
      x ∈ convexHull ℝ ((d.image c : Finset E) : Set E) :=
  exists_flag_of_mem_openSimplex_aux K hc u.card le_rfl hu hx

theorem convexHull_image_subset [DecidableEq E] {d : Finset (Finset E)} (hd : IsFlag K d)
    {u : Finset E} (htop : ∀ s ∈ d, s ⊆ u) :
    convexHull ℝ ((d.image c : Finset E) : Set E) ⊆ convexHull ℝ (u : Set E) := by
  refine convexHull_min (fun p hp => ?_) (convex_convexHull ℝ _)
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
  exact mem_convexHull_of_subset_of_mem_openSimplex K hc (htop s hs) (hd.mem_faces hs)

theorem derived_isSubdivision [DecidableEq E] : IsSubdivision (derived K hc) K := by
  refine ⟨Subset.antisymm ?_ ?_, ?_⟩
  · intro x hx
    obtain ⟨f, ⟨d, hd, hne, rfl⟩, hxf⟩ := (derived K hc).mem_space_iff.mp hx
    obtain ⟨u, hu, htop⟩ := hd.exists_top hne
    exact K.convexHull_subset_space (hd.mem_faces hu) (convexHull_image_subset K hc hd htop hxf)
  · intro x hx
    obtain ⟨u, hu, hxu⟩ := exists_face_mem_openSimplex K hx
    obtain ⟨d, hd, hne, -, hxd⟩ := exists_flag_of_mem_openSimplex K hc hu hxu
    exact (derived K hc).convexHull_subset_space ⟨d, hd, hne, rfl⟩ hxd
  · rintro f ⟨d, hd, hne, rfl⟩
    obtain ⟨u, hu, htop⟩ := hd.exists_top hne
    exact ⟨u, hd.mem_faces hu, convexHull_image_subset K hc hd htop⟩

end Derived

theorem centroid_mem_openSimplex {s : Finset E} (hs : s.Nonempty) :
    s.centroid ℝ id ∈ openSimplex s := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  refine ⟨fun _ => (s.card : ℝ)⁻¹, fun v _ => inv_pos.mpr hcard, ?_, ?_⟩
  · rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  · rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ hs)]
    exact Finset.sum_congr rfl fun v _ => by rw [Finset.centroidWeights_apply]; rfl

theorem centroid_mem_openSimplex_of_mem_faces (K : Geometry.SimplicialComplex ℝ E) :
    ∀ s ∈ K.faces, s.centroid ℝ id ∈ openSimplex s :=
  fun _ hs => centroid_mem_openSimplex (K.nonempty_of_mem_faces hs)

noncomputable def barycentricSubdivision [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) :
    Geometry.SimplicialComplex ℝ E :=
  derived K (centroid_mem_openSimplex_of_mem_faces K)

theorem barycentricSubdivision_isSubdivision [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) :
    IsSubdivision (barycentricSubdivision K) K :=
  derived_isSubdivision K (centroid_mem_openSimplex_of_mem_faces K)

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Derived

section Mod_PiecewiseAffine
open Set Topology Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def IsPiecewiseAffineWithinAt (f : E → F) (s : Set E) (x : E) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (C : ι → Set E) (A : ι → E →ᵃ[ℝ] F),
    (∀ i, IsHPolytope (C i) ∧ C i ⊆ s ∧ EqOn f (A i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x

def IsPiecewiseAffineOn (f : E → F) (s : Set E) : Prop :=
  ∀ x ∈ s, IsPiecewiseAffineWithinAt f s x

theorem interior_iUnion_eq_empty_of_finite {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {C : ι → Set X} (hC : ∀ i, IsClosed (C i)) (h : ∀ i, interior (C i) = ∅) :
    interior (⋃ i, C i) = ∅ := by
  classical
  cases nonempty_fintype ι
  have key : ∀ s : Finset ι, interior (⋃ i ∈ s, C i) = ∅ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.set_biUnion_insert, interior_union_isClosed_of_interior_empty (hC a) ih, h a]
  simpa using key Finset.univ

theorem iUnion_interior_nonempty_mem_nhds {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {C : ι → Set X} (hC : ∀ i, IsClosed (C i)) {x : X} (hx : (⋃ i, C i) ∈ 𝓝 x) :
    (⋃ i : {i // (interior (C i)).Nonempty}, C i) ∈ 𝓝 x := by
  have hK : IsClosed (⋃ i : {i // (interior (C i)).Nonempty}, C i) :=
    isClosed_iUnion_of_finite fun i => hC i
  have hD : interior (⋃ i : {i // ¬ (interior (C i)).Nonempty}, C i) = ∅ :=
    interior_iUnion_eq_empty_of_finite (fun i => hC i)
      fun i => Set.not_nonempty_iff_eq_empty.mp i.2
  obtain ⟨N, hNsub, hNopen, hxN⟩ := mem_nhds_iff.mp hx
  refine mem_nhds_iff.mpr ⟨N, ?_, hNopen, hxN⟩
  intro y hy
  by_contra hyK
  have hW : IsOpen (N \ ⋃ i : {i // (interior (C i)).Nonempty}, C i) := hNopen.sdiff hK
  have hWsub : N \ (⋃ i : {i // (interior (C i)).Nonempty}, C i) ⊆
      ⋃ i : {i // ¬ (interior (C i)).Nonempty}, C i := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hNsub hz.1)
    by_cases hint : (interior (C i)).Nonempty
    · exact absurd (mem_iUnion.mpr ⟨⟨i, hint⟩, hi⟩) hz.2
    · exact mem_iUnion.mpr ⟨⟨i, hint⟩, hi⟩
  have hmem : y ∈ interior (⋃ i : {i // ¬ (interior (C i)).Nonempty}, C i) :=
    interior_maximal hWsub hW ⟨hy, hyK⟩
  rw [hD] at hmem
  exact hmem

theorem linear_injective_of_injOn_of_interior_nonempty {A : E →ᵃ[ℝ] F} {C : Set E}
    (hA : InjOn A C) (hC : (interior C).Nonempty) : Function.Injective A.linear := by
  obtain ⟨x₀, hx₀⟩ := hC
  intro v w hvw
  have hker : A.linear (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  by_contra hne
  have hne' : v - w ≠ 0 := sub_ne_zero.mpr hne
  have hcont : ContinuousAt (fun t : ℝ => x₀ + t • (v - w)) 0 := by fun_prop
  have hmem : {t : ℝ | x₀ + t • (v - w) ∈ interior C} ∈ 𝓝 (0 : ℝ) :=
    hcont.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hx₀)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  set t : ℝ := ε / 2 with ht_def
  have htne : t ≠ 0 := by positivity
  have ht : x₀ + t • (v - w) ∈ interior C := by
    refine hball ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hval : A (x₀ + t • (v - w)) = A x₀ := by
    have h := A.map_vadd x₀ (t • (v - w))
    rw [vadd_eq_add, vadd_eq_add, map_smul, hker, smul_zero, zero_add, add_comm] at h
    exact h
  have heq : x₀ + t • (v - w) = x₀ := hA (interior_subset ht) (interior_subset hx₀) hval
  have hzero : t • (v - w) = 0 := by simpa using heq
  rcases smul_eq_zero.mp hzero with h | h
  · exact htne h
  · exact hne' h

namespace IsPiecewiseAffineWithinAt

variable {f : E → F} {s t : Set E} {x : E}

theorem congr (hf : IsPiecewiseAffineWithinAt f s x) {g : E → F} (hfg : EqOn g f s) :
    IsPiecewiseAffineWithinAt g s x := by
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hf
  exact ⟨ι, hι, C, A, fun i => ⟨(hC i).1, (hC i).2.1,
    fun y hy => (hfg ((hC i).2.1 hy)).trans ((hC i).2.2 hy)⟩, hCx⟩

theorem inter_of_mem_nhds [FiniteDimensional ℝ E] (hf : IsPiecewiseAffineWithinAt f s x)
    (ht : t ∈ 𝓝 x) : IsPiecewiseAffineWithinAt f (s ∩ t) x := by
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hf
  have := hι
  obtain ⟨Q, hQ, hQt, hQx⟩ := exists_isHPolytope_subset_mem_nhds ht
  refine ⟨ι, inferInstance, fun i => C i ∩ Q, A, fun i => ⟨(hC i).1.inter hQ,
    inter_subset_inter (hC i).2.1 hQt, (hC i).2.2.mono inter_subset_left⟩, ?_⟩
  rw [← iUnion_inter]
  exact inter_mem (nhdsWithin_mono x inter_subset_left hCx) (mem_nhdsWithin_of_mem_nhds hQx)

theorem of_inter_of_mem_nhds (hf : IsPiecewiseAffineWithinAt f (s ∩ t) x) (ht : t ∈ 𝓝 x) :
    IsPiecewiseAffineWithinAt f s x := by
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hf
  refine ⟨ι, hι, C, A, fun i => ⟨(hC i).1, (hC i).2.1.trans inter_subset_left, (hC i).2.2⟩, ?_⟩
  rwa [nhdsWithin_restrict' s ht]

theorem continuousWithinAt [FiniteDimensional ℝ E] (hf : IsPiecewiseAffineWithinAt f s x) :
    ContinuousWithinAt f s x := by
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hf
  have := hι
  have hsub : (⋃ i, C i) ⊆ s := iUnion_subset fun i => (hC i).2.1
  have heq : 𝓝[s] x = 𝓝[⋃ i, C i] x := by
    rw [← nhdsWithin_inter_of_mem' hCx, inter_eq_right.mpr hsub]
  have hi : ∀ i, ContinuousWithinAt f (C i) x := by
    intro i
    by_cases hxi : x ∈ C i
    · exact ((A i).continuous_of_finiteDimensional.continuousWithinAt).congr
        (fun y hy => (hC i).2.2 hy) ((hC i).2.2 hxi)
    · exact continuousWithinAt_of_notMem_closure (by rwa [(hC i).1.isClosed.closure_eq])
  change Tendsto f (𝓝[s] x) (𝓝 (f x))
  rw [heq, nhdsWithin_iUnion, tendsto_iSup]
  exact hi

theorem continuousAt [FiniteDimensional ℝ E] (hf : IsPiecewiseAffineWithinAt f s x)
    (hs : s ∈ 𝓝 x) : ContinuousAt f x :=
  (continuousWithinAt_iff_continuousAt hs).mp hf.continuousWithinAt

theorem comp [FiniteDimensional ℝ E] {g : F → G} {t : Set F}
    (hg : IsPiecewiseAffineWithinAt g t (f x)) (hf : IsPiecewiseAffineWithinAt f s x) :
    IsPiecewiseAffineWithinAt (g ∘ f) (s ∩ f ⁻¹' t) x := by
  have hcont : ContinuousWithinAt f (s ∩ f ⁻¹' t) x :=
    hf.continuousWithinAt.mono inter_subset_left
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hf
  obtain ⟨κ, hκ, D, B, hD, hDx⟩ := hg
  have := hι
  have := hκ
  refine ⟨ι × κ, inferInstance, fun p => C p.1 ∩ A p.1 ⁻¹' D p.2,
    fun p => (B p.2).comp (A p.1), fun p => ⟨(hC p.1).1.inter_preimage (hD p.2).1 (A p.1), ?_, ?_⟩,
    ?_⟩
  · intro y hy
    refine ⟨(hC p.1).2.1 hy.1, ?_⟩
    change f y ∈ t
    rw [(hC p.1).2.2 hy.1]
    exact (hD p.2).2.1 hy.2
  · intro y hy
    have hfy : f y = A p.1 y := (hC p.1).2.2 hy.1
    simp only [Function.comp_apply, AffineMap.comp_apply]
    rw [hfy]
    exact (hD p.2).2.2 hy.2
  · have himg : f '' (s ∩ f ⁻¹' t) ⊆ t :=
      (image_mono inter_subset_right).trans (image_preimage_subset f t)
    have hpre : f ⁻¹' (⋃ j, D j) ∈ 𝓝[s ∩ f ⁻¹' t] x :=
      hcont.preimage_mem_nhdsWithin' (nhdsWithin_mono _ himg hDx)
    have hC' : (⋃ i, C i) ∈ 𝓝[s ∩ f ⁻¹' t] x := nhdsWithin_mono _ inter_subset_left hCx
    filter_upwards [hC', hpre] with y hy hy'
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy'
    refine mem_iUnion.mpr ⟨(i, j), hi, ?_⟩
    rw [mem_preimage, ← (hC i).2.2 hi]
    exact hj

end IsPiecewiseAffineWithinAt

theorem isPiecewiseAffineOn_of_affine_of_isHPolytope (A : E →ᵃ[ℝ] F) {P : Set E}
    (hP : IsHPolytope P) : IsPiecewiseAffineOn A P := by
  intro x _
  exact ⟨Unit, inferInstance, fun _ => P, fun _ => A, fun _ => ⟨hP, subset_rfl, fun _ _ => rfl⟩, by
    rw [iUnion_const]
    exact self_mem_nhdsWithin⟩

theorem isPiecewiseAffineOn_of_affine [FiniteDimensional ℝ E] (A : E →ᵃ[ℝ] F) {u : Set E}
    (hu : IsOpen u) : IsPiecewiseAffineOn A u := by
  intro x hx
  obtain ⟨C, hC, hCu, hCx⟩ := exists_isHPolytope_subset_mem_nhds (hu.mem_nhds hx)
  exact ⟨Unit, inferInstance, fun _ => C, fun _ => A, fun _ => ⟨hC, hCu, fun _ _ => rfl⟩, by
    rw [iUnion_const]
    exact mem_nhdsWithin_of_mem_nhds hCx⟩

theorem isPiecewiseAffineOn_id [FiniteDimensional ℝ E] {u : Set E} (hu : IsOpen u) :
    IsPiecewiseAffineOn (id : E → E) u :=
  isPiecewiseAffineOn_of_affine (AffineMap.id ℝ E) hu

theorem isPiecewiseAffineOn_of_subsingleton [Subsingleton E] (f : E → F) (u : Set E) :
    IsPiecewiseAffineOn f u := by
  intro x _
  refine ⟨Unit, inferInstance, fun _ => univ, fun _ => AffineMap.const ℝ E (f x),
    fun _ => ⟨IsHPolytope.univ_of_subsingleton, fun y _ => ?_, fun y _ => ?_⟩, by
      rw [iUnion_const]
      exact univ_mem⟩
  · rw [Subsingleton.elim y x]
    assumption
  · rw [Subsingleton.elim y x]
    simp

theorem isPiecewiseAffineOn_of_locally {f : E → F} {u : Set E}
    (h : ∀ x ∈ u, ∃ v, IsOpen v ∧ x ∈ v ∧ IsPiecewiseAffineOn f (u ∩ v)) :
    IsPiecewiseAffineOn f u := by
  intro x hx
  obtain ⟨v, hv, hxv, hfv⟩ := h x hx
  exact (hfv x ⟨hx, hxv⟩).of_inter_of_mem_nhds (hv.mem_nhds hxv)

namespace IsPiecewiseAffineOn

variable {f : E → F} {u : Set E}

theorem mono [FiniteDimensional ℝ E] (hf : IsPiecewiseAffineOn f u) {v : Set E} (hv : IsOpen v)
    (hvu : v ⊆ u) : IsPiecewiseAffineOn f v := by
  intro x hx
  have h := (hf x (hvu hx)).inter_of_mem_nhds (hv.mem_nhds hx)
  rwa [inter_eq_right.mpr hvu] at h

theorem congr {g : E → F} (hf : IsPiecewiseAffineOn f u) (hfg : EqOn g f u) :
    IsPiecewiseAffineOn g u :=
  fun x hx => (hf x hx).congr hfg

theorem continuousOn [FiniteDimensional ℝ E] (hf : IsPiecewiseAffineOn f u) :
    ContinuousOn f u :=
  fun x hx => (hf x hx).continuousWithinAt

theorem continuousAt [FiniteDimensional ℝ E] (hf : IsPiecewiseAffineOn f u) (hu : IsOpen u)
    {x : E} (hx : x ∈ u) : ContinuousAt f x :=
  (hf x hx).continuousAt (hu.mem_nhds hx)

theorem comp [FiniteDimensional ℝ E] {g : F → G} {v : Set F} (hg : IsPiecewiseAffineOn g v)
    (hf : IsPiecewiseAffineOn f u) : IsPiecewiseAffineOn (g ∘ f) (u ∩ f ⁻¹' v) :=
  fun x hx => (hg (f x) hx.2).comp (hf x hx.1)

theorem symm [FiniteDimensional ℝ E] {e : OpenPartialHomeomorph E E}
    (he : IsPiecewiseAffineOn e e.source) : IsPiecewiseAffineOn e.symm e.target := by
  intro y hy
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := he (e.symm y) (e.map_target hy)
  have := hι
  rw [nhdsWithin_eq_nhds.mpr (e.open_source.mem_nhds (e.map_target hy))] at hCx
  have hlin : ∀ i, (interior (C i)).Nonempty → Function.Injective (A i).linear := by
    intro i hi
    refine linear_injective_of_injOn_of_interior_nonempty ?_ hi
    intro a ha b hb hab
    apply e.injOn ((hC i).2.1 ha) ((hC i).2.1 hb)
    rw [(hC i).2.2 ha, (hC i).2.2 hb]
    exact hab
  have hdec : ∀ i, ∀ p, A i p = (A i).linear p + A i 0 := fun i p => by
    simpa using (A i).map_vadd 0 p
  let T : {i // (interior (C i)).Nonempty} → E ≃ᵃ[ℝ] E := fun i =>
    AffineEquiv.mk' (A i) (LinearEquiv.ofInjectiveEndo (A i).linear (hlin i i.2)) 0 fun p => by
      change A i p = (A i).linear (p - 0) + A i 0
      rw [sub_zero]
      exact hdec i p
  have hT : ∀ i p, T i p = A i p := fun i p => rfl
  refine ⟨{i // (interior (C i)).Nonempty}, inferInstance, fun i => e '' C i,
    fun i => (T i).symm.toAffineMap, fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · have himg : e '' C i = T i '' C i := image_congr fun a ha => by rw [hT, ← (hC i).2.2 ha]
    change IsHPolytope (e '' C i)
    rw [himg]
    exact (hC i).1.image_affineEquiv (T i)
  · change e '' C i ⊆ e.target
    rw [← e.image_source_eq_target]
    exact image_mono (hC i).2.1
  · change EqOn e.symm (T i).symm.toAffineMap (e '' C i)
    rintro _ ⟨a, ha, rfl⟩
    rw [e.left_inv ((hC i).2.1 ha), AffineEquiv.coe_toAffineMap]
    have hea : e a = T i a := by rw [hT, ← (hC i).2.2 ha]
    rw [hea, AffineEquiv.symm_apply_apply]
  · change (⋃ i : {i // (interior (C i)).Nonempty}, e '' C i) ∈ 𝓝[e.target] y
    refine mem_nhdsWithin_of_mem_nhds ?_
    rw [← image_iUnion, ← e.right_inv hy, ← e.map_nhds_eq (e.map_target hy)]
    exact image_mem_map (iUnion_interior_nonempty_mem_nhds (fun i => (hC i).1.isClosed) hCx)

end IsPiecewiseAffineOn

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_PiecewiseAffine

section Mod_Star
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def closedStar (K : Geometry.SimplicialComplex ℝ E) (x : E) : Set E :=
  ⋃ s ∈ {s ∈ K.faces | x ∈ convexHull ℝ (s : Set E)}, convexHull ℝ (s : Set E)

theorem closedStar_mem_nhdsWithin (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (x : E) :
    closedStar K x ∈ 𝓝[K.space] x := by
  set B : Set E := ⋃ s ∈ {s ∈ K.faces | x ∉ convexHull ℝ (s : Set E)}, convexHull ℝ (s : Set E)
    with hBdef
  have hB : IsClosed B :=
    ((Set.toFinite K.faces).subset (Set.sep_subset _ _)).isClosed_biUnion fun s _ =>
      (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hxB : x ∉ B := by
    intro h
    rw [hBdef, mem_iUnion₂] at h
    obtain ⟨s, ⟨_, hxs⟩, hx'⟩ := h
    exact hxs hx'
  have hBc : Bᶜ ∈ 𝓝 x := hB.isOpen_compl.mem_nhds hxB
  refine Filter.mem_of_superset (inter_mem_nhdsWithin K.space hBc) ?_
  rintro y ⟨hyK, hyB⟩
  obtain ⟨s, hs, hys⟩ := K.mem_space_iff.mp hyK
  by_cases hxs : x ∈ convexHull ℝ (s : Set E)
  · exact mem_biUnion (s := {s ∈ K.faces | x ∈ convexHull ℝ (s : Set E)})
      (t := fun s => convexHull ℝ (s : Set E)) ⟨hs, hxs⟩ hys
  · exact absurd (mem_biUnion (s := {s ∈ K.faces | x ∉ convexHull ℝ (s : Set E)})
      (t := fun s => convexHull ℝ (s : Set E)) ⟨hs, hxs⟩ hys) hyB

theorem isPiecewiseAffineOn_space_of_forall_face [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {f : E → F}
    (hf : ∀ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E))) :
    IsPiecewiseAffineOn f K.space := by
  intro x _
  unfold IsPiecewiseAffineWithinAt
  let S : Set (Finset E) := {s ∈ K.faces | x ∈ convexHull ℝ (s : Set E)}
  have hS : S.Finite := (Set.toFinite K.faces).subset (Set.sep_subset _ _)
  have := hS.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  choose A hA using hf
  refine ⟨Fin n, inferInstance, fun i => convexHull ℝ ((e.symm i : Finset E) : Set E),
    fun i => A _ (e.symm i).2.1, fun i => ?_, ?_⟩
  · exact ⟨isHPolytope_convexHull_of_affineIndependent _ (K.indep (e.symm i).2.1),
      K.convexHull_subset_space (e.symm i).2.1, hA _ _⟩
  have hunion : (⋃ i : Fin n, convexHull ℝ ((e.symm i : Finset E) : Set E)) = closedStar K x := by
    rw [closedStar, biUnion_eq_iUnion]
    exact e.symm.surjective.iUnion_comp fun s : S => convexHull ℝ ((s : Finset E) : Set E)
  rw [hunion]
  exact closedStar_mem_nhdsWithin K x

theorem exists_affineMap_eqOn [FiniteDimensional ℝ E] {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (q : E → F) :
    ∃ A : E →ᵃ[ℝ] F, ∀ v ∈ s, A v = q v := by
  classical
  obtain ⟨t, hst, hti, htop⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  have htf : t.Finite := finite_set_of_fin_dim_affineIndependent ℝ hti
  have : Finite t := htf.to_subtype
  let : Fintype t := Fintype.ofFinite t
  let b : AffineBasis t ℝ E := ⟨((↑) : t → E), hti, by rw [Subtype.range_coe]; exact htop⟩
  refine ⟨(Finset.univ.affineCombination ℝ fun i : t => q i).comp b.coords, fun v hv => ?_⟩
  have hvb : v = b ⟨v, hst hv⟩ := rfl
  rw [AffineMap.comp_apply]
  conv_lhs => rw [hvb]
  refine Finset.affineCombination_of_eq_one_of_eq_zero _ _ _
    (Finset.mem_univ (⟨v, hst hv⟩ : t)) ?_ ?_
  · rw [b.coords_apply, b.coord_apply_eq]
  · intro j _ hj
    rw [b.coords_apply, b.coord_apply_ne hj]

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Star

section Mod_GeometricCompactness
noncomputable section
namespace DifferentialGeometry.Topology.SimplicialComplex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


theorem isCompact_geometricSpace (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    IsCompact K.space :=
  (Set.toFinite K.faces).isCompact_biUnion (fun s _ => s.finite_toSet.isCompact_convexHull ℝ)


instance compactSpace_geometricSpace (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    CompactSpace K.space := isCompact_iff_compactSpace.mp (isCompact_geometricSpace K)

end DifferentialGeometry.Topology.SimplicialComplex
end
end Mod_GeometricCompactness

section Mod_Mesh
open Set Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dist_centroid_le_of_mem (s : Finset E) (hs : s.Nonempty) {p : E}
    (hp : p ∈ convexHull ℝ (s : Set E)) :
    dist p (s.centroid ℝ id) ≤ ((s.card - 1 : ℝ) / s.card) * diam (s : Set E) := by
  classical
  obtain ⟨v, hv, hle⟩ := (convexOn_dist (s.centroid ℝ id)
    (convex_convexHull ℝ (s : Set E))).exists_ge_of_mem_convexHull (subset_convexHull ℝ _) hp
  refine hle.trans ?_
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hbd : Bornology.IsBounded (s : Set E) := s.finite_toSet.isBounded
  have hb : s.centroid ℝ id = (s.card : ℝ)⁻¹ • ∑ u ∈ s, u := by
    rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ hs), Finset.smul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [Finset.centroidWeights_apply]; rfl
  have hv' : v = (s.card : ℝ)⁻¹ • ∑ _u ∈ s, v := by
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard.ne',
      one_smul]
  have hvs : v ∈ s := Finset.mem_coe.mp hv
  rw [dist_eq_norm, hb]
  conv_lhs => rw [hv']
  rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv, Real.norm_natCast]
  calc (s.card : ℝ)⁻¹ * ‖∑ u ∈ s, (v - u)‖
      ≤ (s.card : ℝ)⁻¹ * ∑ u ∈ s, ‖v - u‖ := by
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (s.card : ℝ)⁻¹ * ∑ u ∈ s.erase v, ‖v - u‖ := by
        rw [← Finset.add_sum_erase s _ hvs, sub_self, norm_zero, zero_add]
    _ ≤ (s.card : ℝ)⁻¹ * ∑ _u ∈ s.erase v, diam (s : Set E) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu => ?_) (inv_nonneg.mpr (Nat.cast_nonneg _))
        rw [← dist_eq_norm]
        exact dist_le_diam_of_mem hbd hv (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hu))
    _ = ((s.card - 1 : ℝ) / s.card) * diam (s : Set E) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem hvs, nsmul_eq_mul,
          Nat.cast_sub (Finset.card_pos.mpr hs), Nat.cast_one, div_eq_inv_mul]
        ring

theorem dist_centroid_centroid_le {s t : Finset E} (hst : s ⊆ t) (hs : s.Nonempty) :
    dist (s.centroid ℝ id) (t.centroid ℝ id) ≤ ((t.card - 1 : ℝ) / t.card) * diam (t : Set E) :=
  dist_centroid_le_of_mem t (hs.mono hst)
    (convexHull_mono (Finset.coe_subset.mpr hst) (s.centroid_mem_convexHull hs))

theorem card_ratio_le {k N : ℕ} (hk : 0 < k) (hkN : k ≤ N + 1) :
    ((k - 1 : ℝ) / k) ≤ (N : ℝ) / (N + 1) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkN' : (k : ℝ) ≤ N + 1 := by exact_mod_cast hkN
  rw [div_le_div_iff₀ hk' (by positivity)]
  nlinarith

theorem IsFlag.card_le {K : Geometry.SimplicialComplex ℝ E} {d : Finset (Finset E)}
    (hd : IsFlag K d) {u : Finset E} (htop : ∀ s ∈ d, s ⊆ u) : d.card ≤ u.card := by
  classical
  have hmaps : Set.MapsTo Finset.card (d : Set (Finset E)) ((Finset.Icc 1 u.card : Finset ℕ) : Set
      ℕ) := by
    intro s hs
    rw [Finset.coe_Icc, mem_Icc]
    exact ⟨Finset.card_pos.mpr (K.nonempty_of_mem_faces (hd.mem_faces hs)),
      Finset.card_le_card (htop s hs)⟩
  have hinj : (d : Set (Finset E)).InjOn Finset.card := by
    intro s hs t ht h
    rcases hd.subset_or_subset hs ht with hst | hts
    · exact Finset.eq_of_subset_of_card_le hst h.ge
    · exact (Finset.eq_of_subset_of_card_le hts h.le).symm
  have := Finset.card_le_card_of_injOn Finset.card hmaps hinj
  simpa using this

section Derived

variable (K : Geometry.SimplicialComplex ℝ E) {c : Finset E → E}
  (hc : ∀ s ∈ K.faces, c s ∈ openSimplex s)

include hc

theorem card_le_of_mem_derived_faces [DecidableEq E] {N : ℕ} (hK : ∀ s ∈ K.faces, s.card ≤ N + 1)
    {f : Finset E} (hf : f ∈ (derived K hc).faces) : f.card ≤ N + 1 := by
  obtain ⟨d, hd, hne, rfl⟩ := hf
  obtain ⟨u, hu, htop⟩ := hd.exists_top hne
  exact Finset.card_image_le.trans ((hd.card_le htop).trans (hK u (hd.mem_faces hu)))

theorem finite_derived_faces [DecidableEq E] [Finite K.faces] : (derived K hc).faces.Finite := by
  have hfin : K.faces.Finite := Set.toFinite _
  have hsub : (derived K hc).faces ⊆
      (fun d : Finset (Finset E) => d.image c) '' {d | (d : Set (Finset E)) ⊆ K.faces} := by
    rintro f ⟨d, hd, -, rfl⟩
    exact ⟨d, hd.coe_subset_faces, rfl⟩
  refine Set.Finite.subset (Set.Finite.image _ ?_) hsub
  exact hfin.finite_subsets.preimage Finset.coe_injective.injOn

end Derived

instance [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    Finite (barycentricSubdivision K).faces :=
  (finite_derived_faces K (centroid_mem_openSimplex_of_mem_faces K)).to_subtype

theorem card_le_of_mem_barycentricSubdivision_faces [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) {N : ℕ} (hK : ∀ s ∈ K.faces, s.card ≤ N + 1)
    {f : Finset E} (hf : f ∈ (barycentricSubdivision K).faces) : f.card ≤ N + 1 :=
  card_le_of_mem_derived_faces K (centroid_mem_openSimplex_of_mem_faces K) hK hf

theorem exists_diam_le_of_mem_barycentricSubdivision_faces [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) {N : ℕ} (hK : ∀ s ∈ K.faces, s.card ≤ N + 1)
    {f : Finset E} (hf : f ∈ (barycentricSubdivision K).faces) :
    ∃ u ∈ K.faces, diam (convexHull ℝ (f : Set E)) ≤
      ((N : ℝ) / (N + 1)) * diam (convexHull ℝ (u : Set E)) := by
  obtain ⟨d, hd, hne, rfl⟩ := hf
  obtain ⟨u, hu, htop⟩ := hd.exists_top hne
  refine ⟨u, hd.mem_faces hu, ?_⟩
  rw [convexHull_diam, convexHull_diam]
  have hbd : Bornology.IsBounded (u : Set E) := u.finite_toSet.isBounded
  have hN : (0 : ℝ) ≤ N / (N + 1) := by positivity
  refine diam_le_of_forall_dist_le (mul_nonneg hN diam_nonneg) ?_
  intro x hx y hy
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  have key : ∀ s ∈ d, ∀ t ∈ d, s ⊆ t →
      dist (s.centroid ℝ id) (t.centroid ℝ id) ≤ (N / (N + 1)) * diam (u : Set E) := by
    intro s hs t ht hst
    have htK := hd.mem_faces ht
    calc dist (s.centroid ℝ id) (t.centroid ℝ id)
        ≤ ((t.card - 1 : ℝ) / t.card) * diam (t : Set E) :=
          dist_centroid_centroid_le hst (K.nonempty_of_mem_faces (hd.mem_faces hs))
      _ ≤ (N / (N + 1)) * diam (u : Set E) :=
          mul_le_mul (card_ratio_le (Finset.card_pos.mpr (K.nonempty_of_mem_faces htK)) (hK t htK))
            (diam_mono (Finset.coe_subset.mpr (htop t ht)) hbd) diam_nonneg hN
  rcases hd.subset_or_subset hs ht with hst | hts
  · exact key s hs t ht hst
  · rw [dist_comm]
    exact key t ht s hs hts

noncomputable def iteratedBarycentricSubdivision [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) : ℕ → Geometry.SimplicialComplex ℝ E
  | 0 => K
  | m + 1 => barycentricSubdivision (iteratedBarycentricSubdivision K m)

theorem iteratedBarycentricSubdivision_isSubdivision [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) (m : ℕ) :
    IsSubdivision (iteratedBarycentricSubdivision K m) K := by
  induction m with
  | zero => exact IsSubdivision.refl K
  | succ m ih => exact (barycentricSubdivision_isSubdivision _).trans ih

instance [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (m : ℕ) :
    Finite (iteratedBarycentricSubdivision K m).faces := by
  induction m with
  | zero => exact inferInstanceAs (Finite K.faces)
  | succ m _ =>
    exact inferInstanceAs (Finite (barycentricSubdivision (iteratedBarycentricSubdivision K
        m)).faces)

theorem card_le_of_mem_iteratedBarycentricSubdivision_faces [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) {N : ℕ} (hK : ∀ s ∈ K.faces, s.card ≤ N + 1) (m : ℕ) :
    ∀ f ∈ (iteratedBarycentricSubdivision K m).faces, f.card ≤ N + 1 := by
  induction m with
  | zero => exact hK
  | succ m ih => exact fun f hf => card_le_of_mem_barycentricSubdivision_faces _ ih hf

theorem diam_le_of_mem_iteratedBarycentricSubdivision_faces [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) {N : ℕ} (hK : ∀ s ∈ K.faces, s.card ≤ N + 1) {M : ℝ}
    (hM : ∀ s ∈ K.faces, diam (convexHull ℝ (s : Set E)) ≤ M) (m : ℕ) :
    ∀ f ∈ (iteratedBarycentricSubdivision K m).faces,
      diam (convexHull ℝ (f : Set E)) ≤ ((N : ℝ) / (N + 1)) ^ m * M := by
  induction m with
  | zero =>
    intro f hf
    rw [pow_zero, one_mul]
    exact hM f hf
  | succ m ih =>
    intro f hf
    obtain ⟨u, hu, hle⟩ := exists_diam_le_of_mem_barycentricSubdivision_faces _
      (card_le_of_mem_iteratedBarycentricSubdivision_faces K hK m) hf
    have hN : (0 : ℝ) ≤ N / (N + 1) := by positivity
    calc diam (convexHull ℝ (f : Set E))
        ≤ ((N : ℝ) / (N + 1)) * diam (convexHull ℝ (u : Set E)) := hle
      _ ≤ ((N : ℝ) / (N + 1)) * (((N : ℝ) / (N + 1)) ^ m * M) := by gcongr; exact ih u hu
      _ = ((N : ℝ) / (N + 1)) ^ (m + 1) * M := by ring

theorem exists_isSubdivision_diam_lt (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] {N : ℕ} (hK : ∀ s ∈ K.faces, s.card ≤ N + 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, IsSubdivision K' K ∧ K'.faces.Finite ∧
      (∀ s ∈ K'.faces, s.card ≤ N + 1) ∧
      ∀ s ∈ K'.faces, diam (convexHull ℝ (s : Set E)) < ε := by
  classical
  obtain ⟨M, hM₀, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ K.faces, diam (convexHull ℝ (s : Set E)) ≤ M := by
    obtain ⟨M, hM⟩ := ((Set.toFinite K.faces).image
      fun s : Finset E => diam (convexHull ℝ (s : Set E))).bddAbove
    exact ⟨max M 0, le_max_right _ _,
      fun s hs => (hM (mem_image_of_mem _ hs)).trans (le_max_left _ _)⟩
  have hM₁ : (0 : ℝ) < M + 1 := by linarith
  have hr : (N : ℝ) / (N + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε hM₁) hr
  refine ⟨iteratedBarycentricSubdivision K m, iteratedBarycentricSubdivision_isSubdivision K m,
    Set.toFinite _, card_le_of_mem_iteratedBarycentricSubdivision_faces K hK m, fun s hs => ?_⟩
  have hrm : (0 : ℝ) ≤ ((N : ℝ) / (N + 1)) ^ m := by positivity
  calc diam (convexHull ℝ (s : Set E))
      ≤ ((N : ℝ) / (N + 1)) ^ m * M :=
        diam_le_of_mem_iteratedBarycentricSubdivision_faces K hK hM m s hs
    _ ≤ ((N : ℝ) / (N + 1)) ^ m * (M + 1) := by gcongr; linarith
    _ < ε := (lt_div_iff₀ hM₁).mp hm

theorem exists_isSubdivision_closedStars_subset_cover (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] {ι : Type*} (U : ι → Set E)
    (hU : ∀ i, IsOpen (((↑) : K.space → E) ⁻¹' U i)) (hcover : K.space ⊆ ⋃ i, U i) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      ∀ s ∈ R.faces, ∃ i, (⋃ v ∈ s, closedStar R v) ⊆ U i := by
  classical
  have hcover' : (univ : Set K.space) ⊆ ⋃ i, ((↑) : K.space → E) ⁻¹' U i := by
    intro x _
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover x.property)
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hcover'
  obtain ⟨N, hN⟩ := ((Set.toFinite K.faces).image (fun s : Finset E => s.card)).bddAbove
  have hcard : ∀ s ∈ K.faces, s.card ≤ N + 1 :=
    fun s hs => (hN (mem_image_of_mem _ hs)).trans (Nat.le_succ N)
  obtain ⟨R, hR, hfinite, -, hdiam⟩ := exists_isSubdivision_diam_lt K hcard (half_pos hδ)
  refine ⟨R, hR, hfinite, fun s hs => ?_⟩
  obtain ⟨v₀, hv₀⟩ := R.nonempty_of_mem_faces hs
  have hv₀s : v₀ ∈ convexHull ℝ (s : Set E) := subset_convexHull ℝ _ hv₀
  have hv₀K : v₀ ∈ K.space := hR.space_eq ▸ R.convexHull_subset_space hs hv₀s
  obtain ⟨i, hi⟩ := hleb ⟨v₀, hv₀K⟩ (mem_univ _)
  refine ⟨i, fun y hy => ?_⟩
  obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.mp hy
  obtain ⟨t, ⟨ht, hvt⟩, hyt⟩ := mem_iUnion₂.mp hyv
  have hyK : y ∈ K.space := hR.space_eq ▸ R.convexHull_subset_space ht hyt
  have hys : dist y v < δ / 2 :=
    (dist_le_diam_of_mem (t.finite_toSet.isCompact_convexHull ℝ).isBounded hyt hvt).trans_lt
      (hdiam t ht)
  have hvs : dist v v₀ < δ / 2 :=
    (dist_le_diam_of_mem (s.finite_toSet.isCompact_convexHull ℝ).isBounded
      (subset_convexHull ℝ _ hv) hv₀s).trans_lt (hdiam s hs)
  have hyball : (⟨y, hyK⟩ : K.space) ∈ ball ⟨v₀, hv₀K⟩ δ := by
    change dist y v₀ < δ
    exact (dist_triangle y v v₀).trans_lt (by linarith)
  exact hi hyball

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Mesh

section Mod_RegularNeighborhood
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def regularNeighborhoodFaces (K : Geometry.SimplicialComplex ℝ E) (A : Set E) :
    Set (Finset E) :=
  {t ∈ K.faces | ∃ u ∈ K.faces, t ⊆ u ∧ (convexHull ℝ (u : Set E) ∩ A).Nonempty}

def regularNeighborhoodIn (K : Geometry.SimplicialComplex ℝ E) (A : Set E) :
    Geometry.SimplicialComplex ℝ E where
  faces := regularNeighborhoodFaces K A
  indep hs := K.indep hs.1
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1
  isRelLowerSet_faces := by
    rintro t ⟨ht, u, hu, htu, hA⟩
    exact ⟨K.nonempty_of_mem_faces ht, fun t' ht't ht' =>
      ⟨K.down_closed ht ht't ht', u, hu, ht't.trans htu, hA⟩⟩

theorem mem_regularNeighborhoodIn_faces_iff (K : Geometry.SimplicialComplex ℝ E) (A : Set E)
    {t : Finset E} : t ∈ (regularNeighborhoodIn K A).faces ↔
      t ∈ K.faces ∧ ∃ u ∈ K.faces, t ⊆ u ∧ (convexHull ℝ (u : Set E) ∩ A).Nonempty :=
  Iff.rfl

theorem regularNeighborhoodIn_le (K : Geometry.SimplicialComplex ℝ E) (A : Set E) :
    regularNeighborhoodIn K A ≤ K :=
  fun _ ht => ht.1

instance (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (A : Set E) :
    Finite (regularNeighborhoodIn K A).faces :=
  ((Set.toFinite K.faces).subset fun _ ht => ht.1).to_subtype

theorem space_regularNeighborhoodIn_subset (K : Geometry.SimplicialComplex ℝ E) (A : Set E) :
    (regularNeighborhoodIn K A).space ⊆ K.space := by
  intro x hx
  obtain ⟨t, ht, hxt⟩ := (regularNeighborhoodIn K A).mem_space_iff.mp hx
  exact K.convexHull_subset_space ht.1 hxt

theorem closedStar_subset_regularNeighborhoodIn (K : Geometry.SimplicialComplex ℝ E) (A : Set E)
    {x : E} (hx : x ∈ A) : closedStar K x ⊆ (regularNeighborhoodIn K A).space := by
  intro y hy
  unfold closedStar at hy
  rw [mem_iUnion₂] at hy
  obtain ⟨s, ⟨hs, hxs⟩, hys⟩ := hy
  exact (regularNeighborhoodIn K A).convexHull_subset_space
    ⟨hs, s, hs, Finset.Subset.refl s, ⟨x, hxs, hx⟩⟩ hys

theorem regularNeighborhoodIn_mem_nhdsWithin (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] (A : Set E) {x : E} (hx : x ∈ A) :
    (regularNeighborhoodIn K A).space ∈ 𝓝[K.space] x :=
  Filter.mem_of_superset (closedStar_mem_nhdsWithin K x)
    (closedStar_subset_regularNeighborhoodIn K A hx)

variable [DecidableEq E]

noncomputable def secondDerived (K : Geometry.SimplicialComplex ℝ E) :
    Geometry.SimplicialComplex ℝ E :=
  barycentricSubdivision (barycentricSubdivision K)

theorem secondDerived_isSubdivision (K : Geometry.SimplicialComplex ℝ E) :
    IsSubdivision (secondDerived K) K :=
  (barycentricSubdivision_isSubdivision _).trans (barycentricSubdivision_isSubdivision K)

instance (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    Finite (secondDerived K).faces :=
  inferInstanceAs (Finite (barycentricSubdivision (barycentricSubdivision K)).faces)

noncomputable def regularNeighborhood (K : Geometry.SimplicialComplex ℝ E) (A : Set E) :
    Geometry.SimplicialComplex ℝ E :=
  regularNeighborhoodIn (secondDerived K) A

theorem regularNeighborhood_le (K : Geometry.SimplicialComplex ℝ E) (A : Set E) :
    regularNeighborhood K A ≤ secondDerived K :=
  regularNeighborhoodIn_le _ _

instance (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (A : Set E) :
    Finite (regularNeighborhood K A).faces :=
  inferInstanceAs (Finite (regularNeighborhoodIn (secondDerived K) A).faces)

theorem space_regularNeighborhood_subset (K : Geometry.SimplicialComplex ℝ E) (A : Set E) :
    (regularNeighborhood K A).space ⊆ K.space :=
  (space_regularNeighborhoodIn_subset _ _).trans (secondDerived_isSubdivision K).space_eq.subset

theorem regularNeighborhood_mem_nhdsWithin (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (A : Set E) {x : E} (hx : x ∈ A) : (regularNeighborhood K A).space ∈ 𝓝[K.space] x := by
  rw [← (secondDerived_isSubdivision K).space_eq]
  exact regularNeighborhoodIn_mem_nhdsWithin (secondDerived K) A hx

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_RegularNeighborhood

section Mod_Arrangement
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem signType_cases_of_sign {a : ℝ} {s : SignType} :
    (SignType.sign a = s ∨ SignType.sign a = 0) ↔
      (s = 0 → a = 0) ∧ (s = 1 → 0 ≤ a) ∧ (s = -1 → a ≤ 0) := by
  rcases s with _ | _ | _
  · simp [sign_eq_zero_iff]
  · constructor
    · rintro (h | h)
      · exact ⟨fun h0 => by simp at h0, fun h1 => by simp at h1, fun _ => (sign_eq_neg_one_iff.mp
          h).le⟩
      · exact ⟨fun h0 => by simp at h0, fun h1 => by simp at h1, fun _ => (sign_eq_zero_iff.mp
          h).le⟩
    · rintro ⟨-, -, h⟩
      rcases (h rfl).lt_or_eq with h' | h'
      · exact Or.inl (sign_eq_neg_one_iff.mpr h')
      · exact Or.inr (sign_eq_zero_iff.mpr h')
  · constructor
    · rintro (h | h)
      · exact ⟨fun h0 => by simp at h0, fun _ => (sign_eq_one_iff.mp h).le, fun h1 => by simp at h1⟩
      · exact ⟨fun h0 => by simp at h0, fun _ => (sign_eq_zero_iff.mp h).ge,
          fun h1 => by simp at h1⟩
    · rintro ⟨-, h, -⟩
      rcases (h rfl).lt_or_eq with h' | h'
      · exact Or.inl (sign_eq_one_iff.mpr h')
      · exact Or.inr (sign_eq_zero_iff.mpr h'.symm)

theorem isClosed_setOf_imp {X : Type*} [TopologicalSpace X] (p : Prop) {q : X → Prop}
    (hq : IsClosed {y | q y}) : IsClosed {y | p → q y} := by
  by_cases hp : p
  · have h : {y : X | p → q y} = {y | q y} := by
      ext y
      simp [hp]
    rw [h]
    exact hq
  · have h : {y : X | p → q y} = univ := by
      ext y
      simp [hp]
    rw [h]
    exact isClosed_univ

theorem isOpen_setOf_imp {X : Type*} [TopologicalSpace X] (p : Prop) {q : X → Prop}
    (hq : IsOpen {y | q y}) : IsOpen {y | p → q y} := by
  by_cases hp : p
  · have h : {y : X | p → q y} = {y | q y} := by
      ext y
      simp [hp]
    rw [h]
    exact hq
  · have h : {y : X | p → q y} = univ := by
      ext y
      simp [hp]
    rw [h]
    exact isOpen_univ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Cells

variable {ι : Type*} (l : ι → E →ᵃ[ℝ] ℝ)

def SignLE (σ σ' : ι → SignType) : Prop := ∀ k, σ k = σ' k ∨ σ k = 0

theorem SignLE.refl (σ : ι → SignType) : SignLE σ σ := fun _ => Or.inl rfl

theorem SignLE.trans {σ σ' σ'' : ι → SignType} (h : SignLE σ σ') (h' : SignLE σ' σ'') :
    SignLE σ σ'' := fun k => by
  rcases h k with h1 | h1
  · rw [h1]
    exact h' k
  · exact Or.inr h1

theorem SignLE.antisymm {σ σ' : ι → SignType} (h : SignLE σ σ') (h' : SignLE σ' σ) : σ = σ' := by
  funext k
  rcases h k with h1 | h1
  · exact h1
  · rcases h' k with h2 | h2
    · exact h2.symm
    · rw [h1, h2]

noncomputable def signVec (x : E) : ι → SignType := fun k => SignType.sign (l k x)

def openCell (σ : ι → SignType) : Set E := {y | signVec l y = σ}

def closedCell (σ : ι → SignType) : Set E := {y | SignLE (signVec l y) σ}

theorem mem_openCell_iff {σ : ι → SignType} {y : E} : y ∈ openCell l σ ↔ signVec l y = σ := Iff.rfl

theorem mem_closedCell_iff {σ : ι → SignType} {y : E} :
    y ∈ closedCell l σ ↔ SignLE (signVec l y) σ := Iff.rfl

theorem mem_openCell_signVec (x : E) : x ∈ openCell l (signVec l x) := rfl

theorem openCell_subset_closedCell (σ : ι → SignType) : openCell l σ ⊆ closedCell l σ :=
  fun _ hy => hy ▸ SignLE.refl _

theorem closedCell_mono {σ σ' : ι → SignType} (h : SignLE σ σ') :
    closedCell l σ ⊆ closedCell l σ' :=
  fun _ hy => SignLE.trans hy h

theorem closedCell_signVec_subset {σ : ι → SignType} {y : E} (hy : y ∈ closedCell l σ) :
    closedCell l (signVec l y) ⊆ closedCell l σ :=
  closedCell_mono l hy

theorem openCell_signVec_subset {σ : ι → SignType} {y : E} (hy : y ∈ closedCell l σ) :
    openCell l (signVec l y) ⊆ closedCell l σ :=
  (openCell_subset_closedCell l _).trans (closedCell_signVec_subset l hy)

theorem openCell_disjoint {σ σ' : ι → SignType} (h : σ ≠ σ') :
    Disjoint (openCell l σ) (openCell l σ') :=
  Set.disjoint_left.mpr fun _ hy hy' => h (hy.symm.trans hy')

theorem signLE_of_openCell_subset_closedCell {σ σ' : ι → SignType} {x : E} (hx : x ∈ openCell l σ)
    (h : openCell l σ ⊆ closedCell l σ') : SignLE σ σ' :=
  hx ▸ h hx

theorem mem_closedCell_iff_forall {σ : ι → SignType} {y : E} :
    y ∈ closedCell l σ ↔
      ∀ k, (σ k = 0 → l k y = 0) ∧ (σ k = 1 → 0 ≤ l k y) ∧ (σ k = -1 → l k y ≤ 0) := by
  simp only [mem_closedCell_iff, SignLE, signVec, signType_cases_of_sign]

theorem eq_zero_of_mem_closedCell {σ : ι → SignType} {y : E} (hy : y ∈ closedCell l σ) {k : ι}
    (hk : σ k = 0) : l k y = 0 :=
  ((mem_closedCell_iff_forall l).mp hy k).1 hk

theorem combo_mem_openCell {σ : ι → SignType} {p y : E} (hp : p ∈ openCell l σ)
    (hy : y ∈ closedCell l σ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • p + b • y ∈ openCell l σ := by
  funext k
  have hpk : SignType.sign (l k p) = σ k := congrFun hp k
  have hyk := (mem_closedCell_iff_forall l).mp hy k
  change SignType.sign (l k (a • p + b • y)) = σ k
  rw [Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
  rcases hσ : σ k with _ | _ | _
  · rw [hσ] at hpk hyk
    rw [sign_eq_zero_iff.mp hpk, hyk.1 rfl]
    simp
  · rw [hσ] at hpk hyk
    have h1 := sign_eq_neg_one_iff.mp hpk
    have h2 := hyk.2.2 rfl
    exact sign_eq_neg_one_iff.mpr (by nlinarith)
  · rw [hσ] at hpk hyk
    have h1 := sign_eq_one_iff.mp hpk
    have h2 := hyk.2.1 rfl
    exact sign_eq_one_iff.mpr (by nlinarith)

theorem convex_closedCell (σ : ι → SignType) : Convex ℝ (closedCell l σ) := by
  intro y hy y' hy' a b ha hb hab
  rw [mem_closedCell_iff_forall] at hy hy' ⊢
  intro k
  rw [Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
  obtain ⟨h0, h1, h2⟩ := hy k
  obtain ⟨h0', h1', h2'⟩ := hy' k
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h0 h, h0' h]
    ring
  · nlinarith [h1 h, h1' h]
  · nlinarith [h2 h, h2' h]

theorem exists_ne_zero_eq_zero_of_notMem_openCell {σ : ι → SignType} {y : E}
    (hy : y ∈ closedCell l σ) (hyo : y ∉ openCell l σ) : ∃ k, σ k ≠ 0 ∧ l k y = 0 := by
  by_contra h
  push Not at h
  apply hyo
  funext k
  rcases hy k with h1 | h1
  · exact h1
  · by_cases hσ : σ k = 0
    · rw [hσ]
      exact h1
    · exact absurd (sign_eq_zero_iff.mp h1) (h k hσ)

theorem closedCell_subset_hyperplane {σ : ι → SignType} {k : ι} (hk : σ k = 0) :
    closedCell l σ ⊆ {y | l k y = 0} :=
  fun _ hy => eq_zero_of_mem_closedCell l hy hk

theorem mem_openCell_of_lt {σ : ι → SignType} {p x : E} (hp : p ∈ openCell l σ) {T T' : ℝ}
    (hT : 0 < T) (hlt : T < T') (hy' : p + T' • (x - p) ∈ closedCell l σ) :
    p + T • (x - p) ∈ openCell l σ := by
  have hT' : 0 < T' := hT.trans hlt
  have hcombo : p + T • (x - p) = (1 - T / T') • p + (T / T') • (p + T' • (x - p)) := by
    have hTT : T / T' * T' = T := div_mul_cancel₀ T hT'.ne'
    rw [smul_add, smul_smul, hTT, sub_smul, one_smul]
    abel
  rw [hcombo]
  exact combo_mem_openCell l hp hy' (by rw [sub_pos, div_lt_one hT']; exact hlt)
    (div_nonneg hT.le hT'.le) (by ring)

theorem exit_unique {σ : ι → SignType} {p x : E} (hp : p ∈ openCell l σ) {T T' : ℝ} (hT : 0 < T)
    (hT' : 0 < T') (hy : p + T • (x - p) ∈ closedCell l σ)
    (hy' : p + T' • (x - p) ∈ closedCell l σ) (hyo : p + T • (x - p) ∉ openCell l σ)
    (hyo' : p + T' • (x - p) ∉ openCell l σ) : T = T' := by
  rcases lt_trichotomy T T' with hlt | heq | hgt
  · exact absurd (mem_openCell_of_lt l hp hT hlt hy') hyo
  · exact heq
  · exact absurd (mem_openCell_of_lt l hp hT' hgt hy) hyo'

variable [FiniteDimensional ℝ E]

theorem isClosed_closedCell (σ : ι → SignType) : IsClosed (closedCell l σ) := by
  have h : closedCell l σ = ⋂ k, ({y | σ k = 0 → l k y = 0} ∩ {y | σ k = 1 → 0 ≤ l k y} ∩
      {y | σ k = -1 → l k y ≤ 0}) := by
    ext y
    rw [mem_closedCell_iff_forall, mem_iInter]
    refine forall_congr' fun k => ?_
    simp only [mem_inter_iff, mem_ofPred_eq, and_assoc]
  rw [h]
  refine isClosed_iInter fun k => ?_
  have hc : Continuous (l k) := (l k).continuous_of_finiteDimensional
  exact ((isClosed_setOf_imp _ (isClosed_eq hc continuous_const)).inter
    (isClosed_setOf_imp _ (isClosed_le continuous_const hc))).inter
    (isClosed_setOf_imp _ (isClosed_le hc continuous_const))

theorem exists_extension_of_mem_openCell [Finite ι] {σ : ι → SignType} {p y : E}
    (hp : p ∈ closedCell l σ) (hy : y ∈ openCell l σ) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) δ, y + t • (y - p) ∈ openCell l σ := by
  let g : ι → ℝ → ℝ := fun k t => l k (y + t • (y - p))
  have hg : ∀ k, Continuous (g k) := fun k =>
    (l k).continuous_of_finiteDimensional.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hg0 : ∀ k, g k 0 = l k y := fun k => by simp [g]
  let U : Set ℝ := ⋂ k, ({t | σ k = 1 → 0 < g k t} ∩ {t | σ k = -1 → g k t < 0})
  have hU : IsOpen U :=
    isOpen_iInter_of_finite fun k =>
      (isOpen_setOf_imp _ (isOpen_lt continuous_const (hg k))).inter
        (isOpen_setOf_imp _ (isOpen_lt (hg k) continuous_const))
  have h0U : (0 : ℝ) ∈ U := by
    refine mem_iInter.mpr fun k => ?_
    have hyk : SignType.sign (l k y) = σ k := congrFun hy k
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · rw [hg0]
      exact sign_eq_one_iff.mp (hyk.trans h1)
    · rw [hg0]
      exact sign_eq_neg_one_iff.mp (hyk.trans h1)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  refine ⟨ε / 2, by positivity, fun t ht => ?_⟩
  have htU : t ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  have htk := mem_iInter.mp htU
  funext k
  change SignType.sign (g k t) = σ k
  rcases hσ : σ k with _ | _ | _
  · have hyk : l k y = 0 := eq_zero_of_mem_closedCell l (openCell_subset_closedCell l σ hy) hσ
    have hpk : l k p = 0 := eq_zero_of_mem_closedCell l hp hσ
    have hlin : (l k).linear (y - p) = 0 := by
      rw [← vsub_eq_sub, (l k).linearMap_vsub, hyk, hpk, vsub_eq_sub, sub_zero]
    have hg : g k t = 0 := by
      simp only [g]
      rw [add_comm, ← vadd_eq_add, (l k).map_vadd, vadd_eq_add, map_smul, hlin, smul_zero,
        zero_add, hyk]
    rw [hg]
    exact sign_zero
  · have h1 : σ k = -1 → g k t < 0 := (htk k).2
    exact sign_neg (h1 hσ)
  · have h1 : σ k = 1 → 0 < g k t := (htk k).1
    exact sign_pos (h1 hσ)

theorem exists_exit_of_mem_openCell [Finite ι] {σ : ι → SignType} (hc : IsCompact (closedCell l σ))
    {p x : E} (hp : p ∈ openCell l σ) (hx : x ∈ closedCell l σ) (hne : x ≠ p) :
    ∃ T : ℝ, 1 ≤ T ∧ p + T • (x - p) ∈ closedCell l σ ∧ p + T • (x - p) ∉ openCell l σ := by
  let S : Set ℝ := {t | p + t • (x - p) ∈ closedCell l σ}
  have hS_closed : IsClosed S :=
    (isClosed_closedCell l σ).preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hxp : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hS_bdd : BddAbove S := by
    obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall p
    refine ⟨R / ‖x - p‖, fun t ht => ?_⟩
    have h := hR ht
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
    rw [le_div_iff₀ hxp]
    exact (mul_le_mul_of_nonneg_right (le_abs_self t) hxp.le).trans h
  have h0 : (0 : ℝ) ∈ S := by
    change p + (0 : ℝ) • (x - p) ∈ closedCell l σ
    rw [zero_smul, add_zero]
    exact openCell_subset_closedCell l σ hp
  have h1 : (1 : ℝ) ∈ S := by
    change p + (1 : ℝ) • (x - p) ∈ closedCell l σ
    rw [one_smul, add_sub_cancel]
    exact hx
  have hT : sSup S ∈ S := hS_closed.csSup_mem ⟨0, h0⟩ hS_bdd
  have hT1 : 1 ≤ sSup S := le_csSup hS_bdd h1
  refine ⟨sSup S, hT1, hT, fun hTo => ?_⟩
  obtain ⟨δ, hδ, hext⟩ :=
    exists_extension_of_mem_openCell l (openCell_subset_closedCell l σ hp) hTo
  have hmem : sSup S * (1 + δ) ∈ S := by
    have h := hext δ ⟨hδ.le, le_rfl⟩
    have heq : p + sSup S • (x - p) + δ • (p + sSup S • (x - p) - p) =
        p + (sSup S * (1 + δ)) • (x - p) := by
      rw [add_sub_cancel_left, smul_smul, mul_comm δ, mul_add, mul_one, add_smul, add_assoc]
    rw [heq] at h
    exact openCell_subset_closedCell l σ h
  have := le_csSup hS_bdd hmem
  nlinarith

end Cells

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Arrangement

section Mod_CellComplex
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_ne_zero_of_signLE_ne {ι : Type*} {σ τ : ι → SignType} (h : SignLE σ τ)
    (hne : σ ≠ τ) : ∃ k, τ k ≠ 0 ∧ σ k = 0 := by
  by_contra hcon
  push Not at hcon
  apply hne
  funext k
  rcases h k with h1 | h1
  · exact h1
  · by_cases hτ : τ k = 0
    · rw [h1, hτ]
    · exact absurd h1 (hcon k hτ)

section SignSupport

variable {ι : Type*} [Fintype ι]

def signSupport (σ : ι → SignType) : Finset ι := Finset.univ.filter fun k => σ k ≠ 0

theorem mem_signSupport {σ : ι → SignType} {k : ι} : k ∈ signSupport σ ↔ σ k ≠ 0 := by
  simp [signSupport]

theorem signSupport_mono {σ τ : ι → SignType} (h : SignLE σ τ) :
    signSupport σ ⊆ signSupport τ := by
  intro k hk
  rw [mem_signSupport] at hk ⊢
  rcases h k with h1 | h1
  · rw [← h1]
    exact hk
  · exact absurd h1 hk

theorem SignLE.eq_of_signSupport_subset {σ τ : ι → SignType} (h : SignLE σ τ)
    (hs : signSupport τ ⊆ signSupport σ) : σ = τ := by
  funext k
  rcases h k with h1 | h1
  · exact h1
  · by_cases hτ : τ k = 0
    · rw [h1, hτ]
    · exact absurd h1 (mem_signSupport.mp (hs (mem_signSupport.mpr hτ)))

theorem signSupport_ssubset_of_signLE_ne {σ τ : ι → SignType} (h : SignLE σ τ) (hne : σ ≠ τ) :
    signSupport σ ⊂ signSupport τ :=
  Finset.ssubset_iff_subset_ne.mpr ⟨signSupport_mono h, fun heq =>
    hne (h.eq_of_signSupport_subset heq.ge)⟩

end SignSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eq_of_combo_eq {p y : E} {a : ℝ} (ha : a < 1)
    (h : p = a • p + (1 - a) • y) : y = p := by
  have h1 : 0 < 1 - a := sub_pos.mpr ha
  have h2 : (1 - a) • y = (1 - a) • p := by
    have h3 : p - a • p = (1 - a) • y := (sub_eq_iff_eq_add').mpr h
    rw [← h3, sub_smul, one_smul]
  exact smul_right_injective E h1.ne' h2

variable {ι : Type*} (l : ι → E →ᵃ[ℝ] ℝ) (P : Set E)

def IsCellClosed : Prop := ∀ x ∈ P, closedCell l (signVec l x) ⊆ P

def cellsOf : Set (ι → SignType) := {σ | ∃ x ∈ P, signVec l x = σ}

theorem signVec_mem_cellsOf {x : E} (hx : x ∈ P) : signVec l x ∈ cellsOf l P := ⟨x, hx, rfl⟩

open Classical in
noncomputable def cellPt (σ : ι → SignType) : E :=
  if h : ∃ x ∈ P, signVec l x = σ then Classical.choose h else 0

theorem cellPt_spec {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) :
    cellPt l P σ ∈ P ∧ cellPt l P σ ∈ openCell l σ := by
  have h : ∃ x ∈ P, signVec l x = σ := hσ
  rw [cellPt, dif_pos h]
  exact Classical.choose_spec h

theorem cellPt_mem {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) : cellPt l P σ ∈ P :=
  (cellPt_spec l P hσ).1

theorem cellPt_mem_openCell {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) :
    cellPt l P σ ∈ openCell l σ :=
  (cellPt_spec l P hσ).2

theorem cellPt_mem_closedCell {σ τ : ι → SignType} (hσ : σ ∈ cellsOf l P) (h : SignLE σ τ) :
    cellPt l P σ ∈ closedCell l τ :=
  closedCell_mono l h (openCell_subset_closedCell l σ (cellPt_mem_openCell l P hσ))

theorem cellPt_injOn : Set.InjOn (cellPt l P) (cellsOf l P) := by
  intro σ hσ τ hτ h
  by_contra hne
  exact Set.disjoint_left.mp (openCell_disjoint l hne) (cellPt_mem_openCell l P hσ)
    (h ▸ cellPt_mem_openCell l P hτ)

theorem closedCell_subset_of_isCellClosed (hP : IsCellClosed l P) {σ : ι → SignType}
    (hσ : σ ∈ cellsOf l P) : closedCell l σ ⊆ P := by
  obtain ⟨x, hx, rfl⟩ := hσ
  exact hP x hx

def IsCellFlag (d : Finset (ι → SignType)) : Prop :=
  (∀ σ ∈ d, σ ∈ cellsOf l P) ∧ ∀ σ ∈ d, ∀ τ ∈ d, SignLE σ τ ∨ SignLE τ σ

namespace IsCellFlag

variable {l P} {d : Finset (ι → SignType)}

theorem mem_cells (h : IsCellFlag l P d) {σ : ι → SignType} (hσ : σ ∈ d) : σ ∈ cellsOf l P :=
  h.1 σ hσ

theorem le_or_le (h : IsCellFlag l P d) {σ τ : ι → SignType} (hσ : σ ∈ d) (hτ : τ ∈ d) :
    SignLE σ τ ∨ SignLE τ σ :=
  h.2 σ hσ τ hτ

theorem mono (h : IsCellFlag l P d) {d' : Finset (ι → SignType)} (hd' : d' ⊆ d) :
    IsCellFlag l P d' :=
  ⟨fun σ hσ => h.1 σ (hd' hσ), fun σ hσ τ hτ => h.2 σ (hd' hσ) τ (hd' hτ)⟩

theorem injOn (h : IsCellFlag l P d) : Set.InjOn (cellPt l P) (d : Set (ι → SignType)) :=
  (cellPt_injOn l P).mono fun σ hσ => h.1 σ (Finset.mem_coe.mp hσ)

theorem singleton {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) : IsCellFlag l P {σ} :=
  ⟨fun τ hτ => by
      rw [Finset.mem_singleton] at hτ
      exact hτ ▸ hσ,
    fun τ hτ τ' hτ' => by
      rw [Finset.mem_singleton] at hτ hτ'
      exact Or.inl (hτ ▸ hτ' ▸ SignLE.refl _)⟩

theorem exists_top [Finite ι] (h : IsCellFlag l P d) (hd : d.Nonempty) :
    ∃ u ∈ d, ∀ σ ∈ d, SignLE σ u := by
  cases nonempty_fintype ι
  obtain ⟨u, hu, hmax⟩ := d.exists_max_image (fun σ => (signSupport σ).card) hd
  refine ⟨u, hu, fun σ hσ => ?_⟩
  rcases h.le_or_le hσ hu with h1 | h1
  · exact h1
  · have heq : signSupport σ ⊆ signSupport u :=
      (Finset.eq_of_subset_of_card_le (signSupport_mono h1) (hmax σ hσ)).ge
    rw [h1.eq_of_signSupport_subset heq]
    exact SignLE.refl _

end IsCellFlag

theorem notMem_openCell_of_mem_closedCell_of_signLE_ne {σ τ : ι → SignType} (h : SignLE σ τ)
    (hne : σ ≠ τ) {y : E} (hy : y ∈ closedCell l σ) : y ∉ openCell l τ := by
  obtain ⟨k, hτk, hσk⟩ := exists_ne_zero_of_signLE_ne h hne
  intro hyτ
  have h1 : l k y = 0 := eq_zero_of_mem_closedCell l hy hσk
  have h2 : SignType.sign (l k y) = τ k := congrFun hyτ k
  rw [h1, sign_zero] at h2
  exact hτk h2.symm

theorem eq_singleton_of_erase_eq_empty [DecidableEq (ι → SignType)] {d : Finset (ι → SignType)}
    {u : ι → SignType} (hu : u ∈ d)
    (h : d.erase u = ∅) : d = {u} :=
  Finset.eq_singleton_iff_unique_mem.mpr ⟨hu, fun σ hσ => by
    by_contra hne
    exact Finset.notMem_empty σ (h ▸ Finset.mem_erase.mpr ⟨hne, hσ⟩)⟩

theorem ray_of_decomp {p x z : E} {a : ℝ} (ha : a < 1) (hz : x = a • p + (1 - a) • z) :
    z = p + (1 - a)⁻¹ • (x - p) := by
  have h1 : 0 < 1 - a := sub_pos.mpr ha
  rw [hz]
  have h2 : a • p + (1 - a) • z - p = (1 - a) • (z - p) := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [h2, smul_smul, inv_mul_cancel₀ h1.ne', one_smul, add_sub_cancel]

section

variable [FiniteDimensional ℝ E]

theorem isCompact_closedCell_of_mem_cellsOf (hP : IsCellClosed l P) (hPc : IsCompact P)
    {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) : IsCompact (closedCell l σ) :=
  hPc.of_isClosed_subset (isClosed_closedCell l σ) (closedCell_subset_of_isCellClosed l P hP hσ)

end

structure CellCenters where
  point : (ι → SignType) → E
  point_mem : ∀ σ ∈ cellsOf l P, point σ ∈ P ∧ point σ ∈ openCell l σ

noncomputable def canonicalCellCenters : CellCenters l P where
  point := cellPt l P
  point_mem := fun _ hσ => cellPt_spec l P hσ

namespace CellCenters

variable {l P} (c : CellCenters l P)

theorem mem {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) : c.point σ ∈ P :=
  (c.point_mem σ hσ).1

theorem mem_openCell {σ : ι → SignType} (hσ : σ ∈ cellsOf l P) :
    c.point σ ∈ openCell l σ :=
  (c.point_mem σ hσ).2

theorem mem_closedCell {σ τ : ι → SignType} (hσ : σ ∈ cellsOf l P) (h : SignLE σ τ) :
    c.point σ ∈ closedCell l τ :=
  closedCell_mono l h (openCell_subset_closedCell l σ (c.mem_openCell hσ))

theorem injOn : Set.InjOn c.point (cellsOf l P) := by
  intro σ hσ τ hτ h
  by_contra hne
  exact Set.disjoint_left.mp (openCell_disjoint l hne) (c.mem_openCell hσ)
    (h ▸ c.mem_openCell hτ)

theorem injOn_flag {d : Finset (ι → SignType)} (hd : IsCellFlag l P d) :
    Set.InjOn c.point (d : Set (ι → SignType)) :=
  c.injOn.mono fun _ hσ => hd.mem_cells (Finset.mem_coe.mp hσ)

variable (l P)

theorem convexHull_image_subset_closedCell [DecidableEq E] {d : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) {u : ι → SignType} (htop : ∀ σ ∈ d, SignLE σ u) :
    convexHull ℝ ((d.image c.point : Finset E) : Set E) ⊆ closedCell l u := by
  refine convexHull_min (fun p hp => ?_) (convex_closedCell l u)
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
  exact c.mem_closedCell (hd.mem_cells hσ) (htop σ hσ)

section FiniteIota

variable [Finite ι]

theorem eq_zero_of_sum_smul_eq_zero {d : Finset (ι → SignType)} (hd : IsCellFlag l P d)
    {m : (ι → SignType) → ℝ} (hm₀ : ∑ σ ∈ d, m σ = 0)
    (hmx : ∑ σ ∈ d, m σ • c.point σ = 0) : ∀ σ ∈ d, m σ = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨σ₀, hσ₀, hmσ₀⟩ := hcon
  set S := d.filter fun σ => m σ ≠ 0 with hSdef
  have hSne : S.Nonempty := ⟨σ₀, Finset.mem_filter.mpr ⟨hσ₀, hmσ₀⟩⟩
  have hS : IsCellFlag l P S := hd.mono (Finset.filter_subset _ _)
  obtain ⟨s₀, hs₀, htop₀⟩ := hS.exists_top hSne
  have hms₀ : m s₀ ≠ 0 := (Finset.mem_filter.mp hs₀).2
  have hsumS : ∑ σ ∈ S, m σ = 0 := by
    rw [← hm₀]
    exact Finset.sum_filter_of_ne fun σ _ h => h
  have hsmulS : ∑ σ ∈ S, m σ • c.point σ = 0 := by
    rw [← hmx]
    exact Finset.sum_filter_of_ne fun σ _ h h0 => h (by rw [h0, zero_smul])
  by_cases hrest : (S.erase s₀).Nonempty
  · obtain ⟨s₁, hs₁, htop₁⟩ := (hS.mono (Finset.erase_subset s₀ S)).exists_top hrest
    obtain ⟨k, hk₀, hk₁⟩ := exists_ne_zero_of_signLE_ne (htop₀ s₁ (Finset.mem_of_mem_erase hs₁))
      (Finset.ne_of_mem_erase hs₁)
    have hl : ∀ q : E, (l k).linear q = l k q - l k 0 := fun q => by
      have h := (l k).linearMap_vsub q 0
      rwa [vsub_eq_sub, sub_zero, vsub_eq_sub] at h
    have hlin : ∑ σ ∈ S, m σ * l k (c.point σ) = 0 := by
      have h := congrArg (l k).linear hsmulS
      rw [map_sum, map_zero] at h
      simp_rw [map_smul, hl, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hsumS, zero_mul, sub_zero] at h
      exact h
    have hzero : ∀ σ ∈ S.erase s₀, l k (c.point σ) = 0 := fun σ hσ =>
      eq_zero_of_mem_closedCell l (c.mem_closedCell
        (hS.mem_cells (Finset.mem_of_mem_erase hσ)) (htop₁ σ hσ)) hk₁
    rw [← Finset.add_sum_erase S _ hs₀,
      Finset.sum_eq_zero fun σ hσ => by rw [hzero σ hσ, mul_zero], add_zero] at hlin
    have hlk : l k (c.point s₀) ≠ 0 := by
      intro h0
      have h := congrFun (c.mem_openCell (hS.mem_cells hs₀)) k
      change SignType.sign (l k (c.point s₀)) = s₀ k at h
      rw [h0, sign_zero] at h
      exact hk₀ h.symm
    exact hms₀ ((mul_eq_zero.mp hlin).resolve_right hlk)
  · rw [Finset.not_nonempty_iff_eq_empty] at hrest
    rw [eq_singleton_of_erase_eq_empty hs₀ hrest, Finset.sum_singleton] at hsumS
    exact hms₀ hsumS

variable [DecidableEq E]

theorem exists_decomp [DecidableEq (ι → SignType)] {d : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) {u : ι → SignType}
    (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u) {w : (ι → SignType) → ℝ}
    (hw₀ : ∀ σ ∈ d, 0 < w σ) (hw₁ : ∑ σ ∈ d, w σ = 1) (hrest : (d.erase u).Nonempty) :
    ∃ y : E, w u < 1 ∧ ∑ σ ∈ d, w σ • c.point σ = w u • c.point u + (1 - w u) • y ∧
      y ∈ closedCell l u ∧ y ∉ openCell l u ∧ y ∈ openSimplex ((d.erase u).image c.point) := by
  have hpos : 0 < ∑ σ ∈ d.erase u, w σ :=
    Finset.sum_pos (fun σ hσ => hw₀ σ (Finset.mem_of_mem_erase hσ)) hrest
  have hsum : ∑ σ ∈ d.erase u, w σ = 1 - w u := by
    rw [Finset.sum_erase_eq_sub hu, hw₁]
  have hlt : w u < 1 := by linarith
  have h1 : 0 < 1 - w u := sub_pos.mpr hlt
  have hy : (1 - w u)⁻¹ • ∑ σ ∈ d.erase u, w σ • c.point σ =
      ∑ σ ∈ d.erase u, (w σ / (1 - w u)) • c.point σ := by
    simp_rw [div_eq_inv_mul, mul_smul]
    rw [Finset.smul_sum]
  have hw' : ∑ σ ∈ d.erase u, w σ / (1 - w u) = 1 := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, hsum, mul_inv_cancel₀ h1.ne']
  have hmem : ∀ s : ι → SignType, (∀ σ ∈ d.erase u, SignLE σ s) →
      (1 - w u)⁻¹ • ∑ σ ∈ d.erase u, w σ • c.point σ ∈ closedCell l s := by
    intro s hs
    rw [hy]
    exact (convex_closedCell l s).sum_mem (fun σ hσ =>
        div_nonneg (hw₀ σ (Finset.mem_of_mem_erase hσ)).le h1.le) hw'
      fun σ hσ => c.mem_closedCell (hd.mem_cells (Finset.mem_of_mem_erase hσ)) (hs σ hσ)
  obtain ⟨s₁, hs₁, htop₁⟩ := (hd.mono (Finset.erase_subset u d)).exists_top hrest
  refine ⟨(1 - w u)⁻¹ • ∑ σ ∈ d.erase u, w σ • c.point σ, hlt, ?_,
    hmem u fun σ hσ => htop σ (Finset.mem_of_mem_erase hσ), ?_, ?_⟩
  · rw [← Finset.add_sum_erase d _ hu, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
  · exact notMem_openCell_of_mem_closedCell_of_signLE_ne l
      (htop s₁ (Finset.mem_of_mem_erase hs₁)) (Finset.ne_of_mem_erase hs₁) (hmem s₁ htop₁)
  · rw [mem_openSimplex_image_iff (c.injOn_flag (hd.mono (Finset.erase_subset u d)))]
    exact ⟨fun σ => w σ / (1 - w u),
      fun σ hσ => div_pos (hw₀ σ (Finset.mem_of_mem_erase hσ)) h1, hw', hy.symm⟩

theorem mem_openCell_top {d : Finset (ι → SignType)} (hd : IsCellFlag l P d) {u : ι → SignType}
    (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u) {x : E}
    (hx : x ∈ openSimplex (d.image c.point)) : x ∈ openCell l u := by
  classical
  obtain ⟨w, hw₀, hw₁, hwx⟩ := (mem_openSimplex_image_iff (c.injOn_flag hd)).mp hx
  by_cases hrest : (d.erase u).Nonempty
  · obtain ⟨y, hlt, hdecomp, hyc, -, -⟩ := exists_decomp l P c hd hu htop hw₀ hw₁ hrest
    rw [← hwx, hdecomp]
    exact combo_mem_openCell l (c.mem_openCell (hd.mem_cells hu)) hyc (hw₀ u hu)
      (sub_pos.mpr hlt).le (by ring)
  · rw [Finset.not_nonempty_iff_eq_empty] at hrest
    rw [eq_singleton_of_erase_eq_empty hu hrest, Finset.sum_singleton] at hwx hw₁
    rw [← hwx, hw₁, one_smul]
    exact c.mem_openCell (hd.mem_cells hu)

omit [DecidableEq E] in
theorem top_coeff_eq {d d' : Finset (ι → SignType)} (hd : IsCellFlag l P d)
    (hd' : IsCellFlag l P d') {u : ι → SignType} (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u)
    (hu' : u ∈ d') (htop' : ∀ σ ∈ d', SignLE σ u) {w w' : (ι → SignType) → ℝ}
    (hw₀ : ∀ σ ∈ d, 0 < w σ) (hw₁ : ∑ σ ∈ d, w σ = 1) (hw'₀ : ∀ σ ∈ d', 0 < w' σ)
    (hw'₁ : ∑ σ ∈ d', w' σ = 1)
    (heq : ∑ σ ∈ d, w σ • c.point σ = ∑ σ ∈ d', w' σ • c.point σ) : w u = w' u := by
  classical
  have hp : c.point u ∈ openCell l u := c.mem_openCell (hd.mem_cells hu)
  by_cases hrest : (d.erase u).Nonempty
  · by_cases hrest' : (d'.erase u).Nonempty
    · obtain ⟨y, hlt, hdec, hyc, hyo, -⟩ := exists_decomp l P c hd hu htop hw₀ hw₁ hrest
      obtain ⟨y', hlt', hdec', hyc', hyo', -⟩ :=
        exists_decomp l P c hd' hu' htop' hw'₀ hw'₁ hrest'
      have hy := ray_of_decomp hlt hdec
      have hy' := ray_of_decomp hlt' (heq.trans hdec')
      have hT := exit_unique l hp (inv_pos.mpr (sub_pos.mpr hlt)) (inv_pos.mpr (sub_pos.mpr hlt'))
        (by rw [← hy]; exact hyc) (by rw [← hy']; exact hyc') (by rw [← hy]; exact hyo)
        (by rw [← hy']; exact hyo')
      have := inv_inj.mp hT
      linarith
    · exfalso
      rw [Finset.not_nonempty_iff_eq_empty] at hrest'
      rw [eq_singleton_of_erase_eq_empty hu' hrest', Finset.sum_singleton] at heq hw'₁
      rw [hw'₁, one_smul] at heq
      obtain ⟨y, hlt, hdec, -, hyo, -⟩ := exists_decomp l P c hd hu htop hw₀ hw₁ hrest
      rw [heq] at hdec
      apply hyo
      rw [eq_of_combo_eq hlt hdec]
      exact hp
  · rw [Finset.not_nonempty_iff_eq_empty] at hrest
    rw [eq_singleton_of_erase_eq_empty hu hrest, Finset.sum_singleton] at heq hw₁
    rw [hw₁, one_smul] at heq
    by_cases hrest' : (d'.erase u).Nonempty
    · exfalso
      obtain ⟨y', hlt', hdec', -, hyo', -⟩ :=
        exists_decomp l P c hd' hu' htop' hw'₀ hw'₁ hrest'
      rw [← heq] at hdec'
      apply hyo'
      rw [eq_of_combo_eq hlt' hdec']
      exact hp
    · rw [Finset.not_nonempty_iff_eq_empty] at hrest'
      rw [eq_singleton_of_erase_eq_empty hu' hrest', Finset.sum_singleton] at hw'₁
      rw [hw₁, hw'₁]

theorem eq_of_mem_openSimplex_image_aux :
    ∀ (n : ℕ) {d d' : Finset (ι → SignType)}, d.card ≤ n → IsCellFlag l P d →
      IsCellFlag l P d' → d.Nonempty → d'.Nonempty → ∀ {x : E},
        x ∈ openSimplex (d.image c.point) → x ∈ openSimplex (d'.image c.point) →
          d = d' := by
  classical
  intro n
  induction n with
  | zero =>
    intro d d' hcard _ _ hne _ _ _ _
    exact absurd (Finset.card_pos.mpr hne) (by omega)
  | succ n ih =>
    intro d d' hcard hd hd' hne hne' x hx hx'
    obtain ⟨u, hu, htop⟩ := hd.exists_top hne
    obtain ⟨u', hu', htop'⟩ := hd'.exists_top hne'
    have huu' : u = u' := by
      by_contra hne''
      exact Set.disjoint_left.mp (openCell_disjoint l hne'')
        (mem_openCell_top l P c hd hu htop hx) (mem_openCell_top l P c hd' hu' htop' hx')
    subst huu'
    obtain ⟨w, hw₀, hw₁, hwx⟩ := (mem_openSimplex_image_iff (c.injOn_flag hd)).mp hx
    obtain ⟨w', hw'₀, hw'₁, hw'x⟩ := (mem_openSimplex_image_iff (c.injOn_flag hd')).mp hx'
    have heq := hwx.trans hw'x.symm
    have hwu := top_coeff_eq l P c hd hd' hu htop hu' htop' hw₀ hw₁ hw'₀ hw'₁ heq
    by_cases hrest : (d.erase u).Nonempty
    · obtain ⟨y, hlt, hdec, -, -, hy⟩ := exists_decomp l P c hd hu htop hw₀ hw₁ hrest
      have hrest' : (d'.erase u).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [eq_singleton_of_erase_eq_empty hu' h, Finset.sum_singleton] at hw'₁
        linarith
      obtain ⟨y', -, hdec', -, -, hy'⟩ := exists_decomp l P c hd' hu' htop' hw'₀ hw'₁ hrest'
      have hyy' : y = y' := by
        have h := hdec.symm.trans (heq.trans hdec')
        rw [← hwu] at h
        exact smul_right_injective E (sub_pos.mpr hlt).ne' (add_left_cancel h)
      have hcard' : (d.erase u).card ≤ n := by
        rw [Finset.card_erase_of_mem hu]
        omega
      have := ih hcard' (hd.mono (Finset.erase_subset u d)) (hd'.mono (Finset.erase_subset u d'))
        hrest hrest' hy (hyy' ▸ hy')
      rw [← Finset.insert_erase hu, ← Finset.insert_erase hu', this]
    · rw [Finset.not_nonempty_iff_eq_empty] at hrest
      have hd1 := eq_singleton_of_erase_eq_empty hu hrest
      have hw1 : w u = 1 := by
        rw [hd1, Finset.sum_singleton] at hw₁
        exact hw₁
      have hemp : d'.erase u = ∅ := by
        by_contra hne''
        have h0 : ∑ σ ∈ d'.erase u, w' σ = 0 := by
          rw [Finset.sum_erase_eq_sub hu', hw'₁, ← hwu, hw1, sub_self]
        exact absurd h0 (Finset.sum_pos (fun σ hσ => hw'₀ σ (Finset.mem_of_mem_erase hσ))
          (Finset.nonempty_iff_ne_empty.mpr hne'')).ne'
      rw [hd1, eq_singleton_of_erase_eq_empty hu' hemp]

theorem eq_of_mem_openSimplex_image {d d' : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) (hd' : IsCellFlag l P d') (hne : d.Nonempty) (hne' : d'.Nonempty)
    {x : E} (hx : x ∈ openSimplex (d.image c.point))
    (hx' : x ∈ openSimplex (d'.image c.point)) : d = d' :=
  eq_of_mem_openSimplex_image_aux l P c d.card le_rfl hd hd' hne hne' hx hx'

theorem affineIndependent_image {d : Finset (ι → SignType)} (hd : IsCellFlag l P d) :
    AffineIndependent ℝ ((↑) : ((d.image c.point : Finset E) : Set E) → E) := by
  classical
  have hind : AffineIndependent ℝ fun σ : d => c.point σ := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hvs
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hvs
    let m : (ι → SignType) → ℝ := fun σ => if h : σ ∈ d then w ⟨σ, h⟩ else 0
    have hm : ∀ i : d, m i = w i := fun i => by simp [m, i.2]
    have hm₀ : ∑ σ ∈ d, m σ = 0 := by
      rw [← Finset.sum_coe_sort d m]
      simp_rw [hm]
      exact hw
    have hmx : ∑ σ ∈ d, m σ • c.point σ = 0 := by
      rw [← Finset.sum_coe_sort d (fun σ => m σ • c.point σ)]
      simp_rw [hm]
      exact hvs
    intro i
    rw [← hm i]
    exact eq_zero_of_sum_smul_eq_zero l P c hd hm₀ hmx i i.2
  have hrange : Set.range (fun σ : d => c.point σ) =
      ((d.image c.point : Finset E) : Set E) := by
    ext y
    simp [Finset.coe_image]
  have h := hind.range
  rwa [hrange] at h

def derivedFaces : Set (Finset E) :=
  {f | ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧ f = d.image c.point}

omit [Finite ι] in
theorem derivedFaces_isRelLowerSet :
    IsRelLowerSet (derivedFaces l P c) Finset.Nonempty := by
  rintro f ⟨d, hd, hne, rfl⟩
  refine ⟨hne.image _, fun g hgf hg => ?_⟩
  refine ⟨d.filter fun σ => c.point σ ∈ g, hd.mono (Finset.filter_subset _ _), ?_,
    (image_filter_mem_eq hgf).symm⟩
  obtain ⟨p, hp⟩ := hg
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (hgf hp)
  exact ⟨σ, Finset.mem_filter.mpr ⟨hσ, hp⟩⟩

theorem derivedFaces_indep {f : Finset E} (hf : f ∈ derivedFaces l P c) :
    AffineIndependent ℝ ((↑) : f → E) := by
  obtain ⟨d, hd, -, rfl⟩ := hf
  exact affineIndependent_image l P c hd

theorem derivedFaces_inter {f g : Finset E} (hf : f ∈ derivedFaces l P c)
    (hg : g ∈ derivedFaces l P c) :
    convexHull ℝ (f : Set E) ∩ convexHull ℝ (g : Set E) ⊆ convexHull ℝ ((f : Set E) ∩ g) := by
  obtain ⟨d, hd, hne, rfl⟩ := hf
  obtain ⟨d', hd', hne', rfl⟩ := hg
  rintro x ⟨hxf, hxg⟩
  obtain ⟨T, hTf, hTne, hxT⟩ := exists_openSimplex_of_mem_convexHull hxf
  obtain ⟨T', hTg, hTne', hxT'⟩ := exists_openSimplex_of_mem_convexHull hxg
  rw [← image_filter_mem_eq hTf] at hxT
  rw [← image_filter_mem_eq hTg] at hxT'
  have heT : (d.filter fun σ => c.point σ ∈ T).Nonempty := by
    obtain ⟨p, hp⟩ := hTne
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (hTf hp)
    exact ⟨σ, Finset.mem_filter.mpr ⟨hσ, hp⟩⟩
  have heT' : (d'.filter fun σ => c.point σ ∈ T').Nonempty := by
    obtain ⟨p, hp⟩ := hTne'
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (hTg hp)
    exact ⟨σ, Finset.mem_filter.mpr ⟨hσ, hp⟩⟩
  have heq := eq_of_mem_openSimplex_image l P c (hd.mono (Finset.filter_subset _ _))
    (hd'.mono (Finset.filter_subset _ _)) heT heT' hxT hxT'
  refine convexHull_mono ?_ (openSimplex_subset_convexHull _ hxT)
  intro p hp
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
  refine ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_of_mem_filter σ hσ)), ?_⟩
  rw [heq] at hσ
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_of_mem_filter σ hσ))

noncomputable def derived : Geometry.SimplicialComplex ℝ E where
  faces := derivedFaces l P c
  isRelLowerSet_faces := derivedFaces_isRelLowerSet l P c
  indep hf := derivedFaces_indep l P c hf
  inter_subset_convexHull hf hg := derivedFaces_inter l P c hf hg

theorem mem_derived_faces_iff {f : Finset E} :
    f ∈ (derived l P c).faces ↔
      ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧ f = d.image c.point :=
  Iff.rfl

theorem finite_derived_faces : (derived l P c).faces.Finite := by
  classical
  cases nonempty_fintype ι
  refine Set.Finite.subset (Set.Finite.image (fun d : Finset (ι → SignType) => d.image c.point)
    (Set.toFinite (univ : Set (Finset (ι → SignType))))) ?_
  rintro f ⟨d, -, -, rfl⟩
  exact ⟨d, mem_univ d, rfl⟩

variable [FiniteDimensional ℝ E]

omit [DecidableEq E] in
theorem exists_step (hP : IsCellClosed l P) (hPc : IsCompact P) {x : E} (hx : x ∈ P) :
    x = c.point (signVec l x) ∨
      ∃ (a b : ℝ) (y : E), 0 ≤ a ∧ 0 < b ∧ a + b = 1 ∧ y ∈ P ∧
        SignLE (signVec l y) (signVec l x) ∧ signVec l y ≠ signVec l x ∧
        x = a • c.point (signVec l x) + b • y := by
  have hσ : signVec l x ∈ cellsOf l P := signVec_mem_cellsOf l P hx
  have hp : c.point (signVec l x) ∈ openCell l (signVec l x) := c.mem_openCell hσ
  by_cases hxp : x = c.point (signVec l x)
  · exact Or.inl hxp
  · right
    have hxc : x ∈ closedCell l (signVec l x) :=
      openCell_subset_closedCell l _ (mem_openCell_signVec l x)
    obtain ⟨T, hT1, hyc, hyo⟩ := exists_exit_of_mem_openCell l
      (isCompact_closedCell_of_mem_cellsOf l P hP hPc hσ) hp hxc hxp
    have hT : 0 < T := by linarith
    refine ⟨1 - T⁻¹, T⁻¹, c.point (signVec l x) + T • (x - c.point (signVec l x)),
      ?_, inv_pos.mpr hT, by ring, closedCell_subset_of_isCellClosed l P hP hσ hyc, hyc, ?_, ?_⟩
    · rw [sub_nonneg]
      exact inv_le_one_of_one_le₀ hT1
    · intro heq
      exact hyo ((mem_openCell_iff l).mpr heq)
    · rw [smul_add, smul_smul, inv_mul_cancel₀ hT.ne', one_smul, sub_smul, one_smul]
      abel

section FintypeIota

variable [Fintype ι]

theorem exists_cellFlag_aux (hP : IsCellClosed l P) (hPc : IsCompact P) :
    ∀ (n : ℕ) {x : E}, x ∈ P → (signSupport (signVec l x)).card ≤ n →
      ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧
        (∀ σ ∈ d, SignLE σ (signVec l x)) ∧
        x ∈ convexHull ℝ ((d.image c.point : Finset E) : Set E) := by
  have hsingle : ∀ {x : E}, x ∈ P → x = c.point (signVec l x) →
      ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧
        (∀ σ ∈ d, SignLE σ (signVec l x)) ∧
        x ∈ convexHull ℝ ((d.image c.point : Finset E) : Set E) := by
    intro x hx hxp
    refine ⟨{signVec l x}, IsCellFlag.singleton (signVec_mem_cellsOf l P hx),
      Finset.singleton_nonempty _, fun σ hσ => ?_, ?_⟩
    · rw [Finset.mem_singleton] at hσ
      exact hσ ▸ SignLE.refl _
    · rw [Finset.image_singleton, Finset.coe_singleton]
      exact subset_convexHull ℝ _ (Set.mem_singleton_iff.mpr hxp)
  intro n
  induction n with
  | zero =>
    intro x hx hcard
    rcases exists_step l P c hP hPc hx with h | ⟨a, b, y, -, -, -, -, hle, hne, -⟩
    · exact hsingle hx h
    · exfalso
      have := Finset.card_lt_card (signSupport_ssubset_of_signLE_ne hle hne)
      omega
  | succ n ih =>
    intro x hx hcard
    rcases exists_step l P c hP hPc hx with h | ⟨a, b, y, ha, hb, hab, hy, hle, hne, hxy⟩
    · exact hsingle hx h
    · have hcard' : (signSupport (signVec l y)).card ≤ n := by
        have := Finset.card_lt_card (signSupport_ssubset_of_signLE_ne hle hne)
        omega
      obtain ⟨d₁, hd₁, hne₁, htop₁, hyd₁⟩ := ih hy hcard'
      refine ⟨insert (signVec l x) d₁, ⟨fun σ hσ => ?_, fun σ hσ τ hτ => ?_⟩,
        Finset.insert_nonempty _ _, fun σ hσ => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hσ with hσx | hσ
        · rw [hσx]
          exact signVec_mem_cellsOf l P hx
        · exact hd₁.mem_cells hσ
      · rcases Finset.mem_insert.mp hσ with hσx | hσ <;>
          rcases Finset.mem_insert.mp hτ with hτx | hτ
        · rw [hσx, hτx]
          exact Or.inl (SignLE.refl _)
        · rw [hσx]
          exact Or.inr ((htop₁ τ hτ).trans hle)
        · rw [hτx]
          exact Or.inl ((htop₁ σ hσ).trans hle)
        · exact hd₁.le_or_le hσ hτ
      · rcases Finset.mem_insert.mp hσ with hσx | hσ
        · rw [hσx]
          exact SignLE.refl _
        · exact (htop₁ σ hσ).trans hle
      · have hmem : a • c.point (signVec l x) + b • y ∈
            convexHull ℝ (((insert (signVec l x) d₁).image c.point : Finset E) : Set E) := by
          refine (convex_convexHull ℝ _) ?_ ?_ ha hb.le hab
          · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr
              (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)))
          · exact convexHull_mono (Finset.coe_subset.mpr
              (Finset.image_subset_image (Finset.subset_insert _ _))) hyd₁
        rw [← hxy] at hmem
        exact hmem

end FintypeIota

theorem exists_cellFlag (hP : IsCellClosed l P) (hPc : IsCompact P) {x : E} (hx : x ∈ P) :
    ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧
      (∀ σ ∈ d, SignLE σ (signVec l x)) ∧
      x ∈ convexHull ℝ ((d.image c.point : Finset E) : Set E) := by
  cases nonempty_fintype ι
  exact exists_cellFlag_aux l P c hP hPc _ hx le_rfl

theorem space_derived (hP : IsCellClosed l P) (hPc : IsCompact P) :
    (derived l P c).space = P := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨f, ⟨d, hd, hne, rfl⟩, hxf⟩ := (derived l P c).mem_space_iff.mp hx
    obtain ⟨u, hu, htop⟩ := hd.exists_top hne
    exact closedCell_subset_of_isCellClosed l P hP (hd.mem_cells hu)
      (convexHull_image_subset_closedCell l P c hd htop hxf)
  · intro x hx
    obtain ⟨d, hd, hne, -, hxd⟩ := exists_cellFlag l P c hP hPc hx
    exact (derived l P c).convexHull_subset_space ⟨d, hd, hne, rfl⟩ hxd

theorem eq_biUnion_derived_faces (hP : IsCellClosed l P) (hPc : IsCompact P) {C : Set E}
    (hC : IsCellClosed l C) (hCP : C ⊆ P) :
    C = ⋃ s ∈ {s ∈ (derived l P c).faces | convexHull ℝ (s : Set E) ⊆ C},
      convexHull ℝ (s : Set E) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨d, hd, hne, htop, hxd⟩ := exists_cellFlag l P c hP hPc (hCP hx)
    refine mem_biUnion (s := {s ∈ (derived l P c).faces | convexHull ℝ (s : Set E) ⊆ C})
      (t := fun s : Finset E => convexHull ℝ (s : Set E)) ⟨⟨d, hd, hne, rfl⟩, ?_⟩ hxd
    exact (convexHull_image_subset_closedCell l P c hd htop).trans (hC x hx)
  · exact iUnion₂_subset fun s hs => hs.2

end FiniteIota

end CellCenters

theorem convexHull_image_cellPt_subset_closedCell [DecidableEq E] {d : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) {u : ι → SignType} (htop : ∀ σ ∈ d, SignLE σ u) :
    convexHull ℝ ((d.image (cellPt l P) : Finset E) : Set E) ⊆ closedCell l u :=
  CellCenters.convexHull_image_subset_closedCell l P (canonicalCellCenters l P) hd htop

section FiniteIota

variable [Finite ι]

theorem eq_zero_of_sum_smul_cellPt_eq_zero {d : Finset (ι → SignType)} (hd : IsCellFlag l P d)
    {m : (ι → SignType) → ℝ} (hm₀ : ∑ σ ∈ d, m σ = 0)
    (hmx : ∑ σ ∈ d, m σ • cellPt l P σ = 0) : ∀ σ ∈ d, m σ = 0 :=
  CellCenters.eq_zero_of_sum_smul_eq_zero l P (canonicalCellCenters l P) hd hm₀ hmx

variable [DecidableEq E]

theorem exists_decomp [DecidableEq (ι → SignType)] {d : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) {u : ι → SignType}
    (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u) {w : (ι → SignType) → ℝ}
    (hw₀ : ∀ σ ∈ d, 0 < w σ) (hw₁ : ∑ σ ∈ d, w σ = 1) (hrest : (d.erase u).Nonempty) :
    ∃ y : E, w u < 1 ∧ ∑ σ ∈ d, w σ • cellPt l P σ = w u • cellPt l P u + (1 - w u) • y ∧
      y ∈ closedCell l u ∧ y ∉ openCell l u ∧ y ∈ openSimplex ((d.erase u).image (cellPt l P)) :=
  CellCenters.exists_decomp l P (canonicalCellCenters l P) hd hu htop hw₀ hw₁ hrest

theorem mem_openCell_top {d : Finset (ι → SignType)} (hd : IsCellFlag l P d) {u : ι → SignType}
    (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u) {x : E}
    (hx : x ∈ openSimplex (d.image (cellPt l P))) : x ∈ openCell l u :=
  CellCenters.mem_openCell_top l P (canonicalCellCenters l P) hd hu htop hx

omit [DecidableEq E] in
theorem top_coeff_eq {d d' : Finset (ι → SignType)} (hd : IsCellFlag l P d)
    (hd' : IsCellFlag l P d') {u : ι → SignType} (hu : u ∈ d) (htop : ∀ σ ∈ d, SignLE σ u)
    (hu' : u ∈ d') (htop' : ∀ σ ∈ d', SignLE σ u) {w w' : (ι → SignType) → ℝ}
    (hw₀ : ∀ σ ∈ d, 0 < w σ) (hw₁ : ∑ σ ∈ d, w σ = 1) (hw'₀ : ∀ σ ∈ d', 0 < w' σ)
    (hw'₁ : ∑ σ ∈ d', w' σ = 1)
    (heq : ∑ σ ∈ d, w σ • cellPt l P σ = ∑ σ ∈ d', w' σ • cellPt l P σ) : w u = w' u :=
  CellCenters.top_coeff_eq l P (canonicalCellCenters l P)
    hd hd' hu htop hu' htop' hw₀ hw₁ hw'₀ hw'₁ heq

theorem eq_of_mem_openSimplex_image_cellPt_aux :
    ∀ (n : ℕ) {d d' : Finset (ι → SignType)}, d.card ≤ n → IsCellFlag l P d →
      IsCellFlag l P d' → d.Nonempty → d'.Nonempty → ∀ {x : E},
        x ∈ openSimplex (d.image (cellPt l P)) → x ∈ openSimplex (d'.image (cellPt l P)) →
          d = d' :=
  CellCenters.eq_of_mem_openSimplex_image_aux l P (canonicalCellCenters l P)

theorem eq_of_mem_openSimplex_image_cellPt {d d' : Finset (ι → SignType)}
    (hd : IsCellFlag l P d) (hd' : IsCellFlag l P d') (hne : d.Nonempty) (hne' : d'.Nonempty)
    {x : E} (hx : x ∈ openSimplex (d.image (cellPt l P)))
    (hx' : x ∈ openSimplex (d'.image (cellPt l P))) : d = d' :=
  CellCenters.eq_of_mem_openSimplex_image l P (canonicalCellCenters l P) hd hd' hne hne' hx hx'

theorem affineIndependent_image_cellPt {d : Finset (ι → SignType)} (hd : IsCellFlag l P d) :
    AffineIndependent ℝ ((↑) : ((d.image (cellPt l P) : Finset E) : Set E) → E) :=
  CellCenters.affineIndependent_image l P (canonicalCellCenters l P) hd

def cellDerivedFaces : Set (Finset E) :=
  {f | ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧ f = d.image (cellPt l P)}

omit [Finite ι] in
theorem cellDerivedFaces_isRelLowerSet :
    IsRelLowerSet (cellDerivedFaces l P) Finset.Nonempty :=
  CellCenters.derivedFaces_isRelLowerSet l P (canonicalCellCenters l P)

theorem cellDerivedFaces_indep {f : Finset E} (hf : f ∈ cellDerivedFaces l P) :
    AffineIndependent ℝ ((↑) : f → E) :=
  CellCenters.derivedFaces_indep l P (canonicalCellCenters l P) hf

theorem cellDerivedFaces_inter {f g : Finset E} (hf : f ∈ cellDerivedFaces l P)
    (hg : g ∈ cellDerivedFaces l P) :
    convexHull ℝ (f : Set E) ∩ convexHull ℝ (g : Set E) ⊆ convexHull ℝ ((f : Set E) ∩ g) :=
  CellCenters.derivedFaces_inter l P (canonicalCellCenters l P) hf hg

noncomputable def cellDerived : Geometry.SimplicialComplex ℝ E where
  faces := cellDerivedFaces l P
  isRelLowerSet_faces := cellDerivedFaces_isRelLowerSet l P
  indep hf := cellDerivedFaces_indep l P hf
  inter_subset_convexHull hf hg := cellDerivedFaces_inter l P hf hg

theorem mem_cellDerived_faces_iff {f : Finset E} :
    f ∈ (cellDerived l P).faces ↔
      ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧ f = d.image (cellPt l P) :=
  Iff.rfl

theorem finite_cellDerived_faces : (cellDerived l P).faces.Finite :=
  CellCenters.finite_derived_faces l P (canonicalCellCenters l P)

variable [FiniteDimensional ℝ E]

omit [DecidableEq E] in
theorem exists_step (hP : IsCellClosed l P) (hPc : IsCompact P) {x : E} (hx : x ∈ P) :
    x = cellPt l P (signVec l x) ∨
      ∃ (a b : ℝ) (y : E), 0 ≤ a ∧ 0 < b ∧ a + b = 1 ∧ y ∈ P ∧
        SignLE (signVec l y) (signVec l x) ∧ signVec l y ≠ signVec l x ∧
        x = a • cellPt l P (signVec l x) + b • y :=
  CellCenters.exists_step l P (canonicalCellCenters l P) hP hPc hx

section FintypeIota

variable [Fintype ι]

theorem exists_cellFlag_aux (hP : IsCellClosed l P) (hPc : IsCompact P) :
    ∀ (n : ℕ) {x : E}, x ∈ P → (signSupport (signVec l x)).card ≤ n →
      ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧
        (∀ σ ∈ d, SignLE σ (signVec l x)) ∧
        x ∈ convexHull ℝ ((d.image (cellPt l P) : Finset E) : Set E) :=
  CellCenters.exists_cellFlag_aux l P (canonicalCellCenters l P) hP hPc

end FintypeIota

theorem exists_cellFlag (hP : IsCellClosed l P) (hPc : IsCompact P) {x : E} (hx : x ∈ P) :
    ∃ d : Finset (ι → SignType), IsCellFlag l P d ∧ d.Nonempty ∧
      (∀ σ ∈ d, SignLE σ (signVec l x)) ∧
      x ∈ convexHull ℝ ((d.image (cellPt l P) : Finset E) : Set E) :=
  CellCenters.exists_cellFlag l P (canonicalCellCenters l P) hP hPc hx

theorem space_cellDerived (hP : IsCellClosed l P) (hPc : IsCompact P) :
    (cellDerived l P).space = P :=
  CellCenters.space_derived l P (canonicalCellCenters l P) hP hPc

theorem eq_biUnion_cellDerived_faces (hP : IsCellClosed l P) (hPc : IsCompact P) {C : Set E}
    (hC : IsCellClosed l C) (hCP : C ⊆ P) :
    C = ⋃ s ∈ {s ∈ (cellDerived l P).faces | convexHull ℝ (s : Set E) ⊆ C},
      convexHull ℝ (s : Set E) :=
  CellCenters.eq_biUnion_derived_faces l P (canonicalCellCenters l P) hP hPc hC hCP

end FiniteIota

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_CellComplex

section Mod_Triangulation
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isSubdivision_of_forall_convexHull_eq_biUnion (K' K : Geometry.SimplicialComplex ℝ E)
    (hspace : K'.space = K.space)
    (h : ∀ t ∈ K.faces, convexHull ℝ (t : Set E) =
      ⋃ s ∈ {s ∈ K'.faces | convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)},
        convexHull ℝ (s : Set E)) : IsSubdivision K' K := by
  refine ⟨hspace, fun f hf => ?_⟩
  have hx : (f.centroid ℝ id) ∈ openSimplex f :=
    centroid_mem_openSimplex (K'.nonempty_of_mem_faces hf)
  have hxK : f.centroid ℝ id ∈ K.space :=
    hspace ▸ K'.convexHull_subset_space hf (openSimplex_subset_convexHull f hx)
  obtain ⟨t, ht, hxt⟩ := K.mem_space_iff.mp hxK
  rw [h t ht] at hxt
  obtain ⟨f', ⟨hf', hf't⟩, hxf'⟩ := mem_iUnion₂.mp hxt
  refine ⟨t, ht, ?_⟩
  exact (convexHull_mono (Finset.coe_subset.mpr
    (face_subset_of_mem_openSimplex_of_mem_convexHull K' hf hf' hx hxf'))).trans hf't

variable [FiniteDimensional ℝ E]

theorem exists_simplicialComplex_of_forall_isHPolytope {J : Type*} [Finite J] (C : J → Set E)
    (hC : ∀ j, IsHPolytope (C j)) :
    ∃ K : Geometry.SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = ⋃ j, C j ∧
      ∀ j, C j = ⋃ s ∈ {s ∈ K.faces | convexHull ℝ (s : Set E) ⊆ C j},
        convexHull ℝ (s : Set E) := by
  classical
  choose κ hκ L c hCeq using fun j => (hC j).2
  have := hκ
  let l : (Σ j, κ j) → E →ᵃ[ℝ] ℝ := fun p =>
    (L p.1 p.2).toAffineMap - AffineMap.const ℝ E (c p.1 p.2)
  have hl : ∀ (p : Σ j, κ j) (x : E), l p x = L p.1 p.2 x - c p.1 p.2 := fun p x => by
    simp [l]
  have hcell : ∀ j, IsCellClosed l (C j) := by
    intro j x hx y hy
    rw [hCeq j] at hx ⊢
    intro k
    have hxk : l ⟨j, k⟩ x ≤ 0 := by
      rw [hl]
      linarith [hx k]
    have hyk := (mem_closedCell_iff_forall l).mp hy ⟨j, k⟩
    have hsign : SignType.sign (l ⟨j, k⟩ x) = 0 ∨ SignType.sign (l ⟨j, k⟩ x) = -1 := by
      rcases hxk.lt_or_eq with h | h
      · exact Or.inr (sign_eq_neg_one_iff.mpr h)
      · exact Or.inl (sign_eq_zero_iff.mpr h)
    have hyk' : l ⟨j, k⟩ y ≤ 0 := by
      rcases hsign with h | h
      · exact (hyk.1 h).le
      · exact hyk.2.2 h
    rw [hl] at hyk'
    linarith
  have hP : IsCellClosed l (⋃ j, C j) := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact (hcell j x hj).trans (subset_iUnion C j)
  have hPc : IsCompact (⋃ j, C j) := isCompact_iUnion fun j => (hC j).1
  refine ⟨cellDerived l (⋃ j, C j), finite_cellDerived_faces l _, space_cellDerived l _ hP hPc,
    fun j => eq_biUnion_cellDerived_faces l _ hP hPc (hcell j) (subset_iUnion C j)⟩

theorem IsPolyhedron.exists_simplicialComplex {P : Set E} (hP : IsPolyhedron P) :
    ∃ K : Geometry.SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = P := by
  classical
  obtain ⟨ι, hι, C, hC, rfl⟩ := hP
  have := hι
  obtain ⟨K, hfin, hspace, -⟩ := exists_simplicialComplex_of_forall_isHPolytope C hC
  exact ⟨K, hfin, hspace⟩

theorem exists_isSubdivision_subcomplexes (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {J : Type*} [Finite J] (Q : J → Set E) (hQ : ∀ j, IsPolyhedron (Q j))
    (hQK : ∀ j, Q j ⊆ K.space) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, IsSubdivision K' K ∧ K'.faces.Finite ∧
      ∀ j, Q j = ⋃ s ∈ {s ∈ K'.faces | convexHull ℝ (s : Set E) ⊆ Q j},
        convexHull ℝ (s : Set E) := by
  classical
  choose κ hκ C hC hQeq using hQ
  have := hκ
  let C' : K.faces ⊕ (Σ j, κ j) → Set E := fun p =>
    match p with
    | Sum.inl t => convexHull ℝ ((t : Finset E) : Set E)
    | Sum.inr ⟨j, i⟩ => C j i
  have hC' : ∀ p, IsHPolytope (C' p) := by
    rintro (t | ⟨j, i⟩)
    · exact isHPolytope_convexHull_of_affineIndependent _ (K.indep t.2)
    · exact hC j i
  obtain ⟨K', hfin, hspace, hunion⟩ := exists_simplicialComplex_of_forall_isHPolytope C' hC'
  have hspace' : K'.space = K.space := by
    rw [hspace]
    apply Subset.antisymm
    · refine iUnion_subset fun p => ?_
      rcases p with t | ⟨j, i⟩
      · exact K.convexHull_subset_space t.2
      · exact (subset_iUnion (C j) i).trans ((hQeq j).symm.subset.trans (hQK j))
    · intro x hx
      obtain ⟨t, ht, hxt⟩ := K.mem_space_iff.mp hx
      exact mem_iUnion.mpr ⟨Sum.inl ⟨t, ht⟩, hxt⟩
  refine ⟨K', isSubdivision_of_forall_convexHull_eq_biUnion K' K hspace'
    fun t ht => hunion (Sum.inl ⟨t, ht⟩), hfin, fun j => ?_⟩
  apply Subset.antisymm
  · intro x hx
    have hx' : x ∈ ⋃ i, C j i := (hQeq j).subset hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx'
    have hxi' : x ∈ C' (Sum.inr ⟨j, i⟩) := hxi
    rw [hunion (Sum.inr ⟨j, i⟩)] at hxi'
    obtain ⟨s, ⟨hs, hsC⟩, hxs⟩ := mem_iUnion₂.mp hxi'
    exact mem_biUnion (s := {s ∈ K'.faces | convexHull ℝ (s : Set E) ⊆ Q j})
      (t := fun s : Finset E => convexHull ℝ (s : Set E))
      ⟨hs, hsC.trans ((subset_iUnion (C j) i).trans (hQeq j).symm.subset)⟩ hxs
  · exact iUnion₂_subset fun s hs => hs.2

theorem exists_common_subdivision (K₁ K₂ : Geometry.SimplicialComplex ℝ E) [Finite K₁.faces]
    [Finite K₂.faces] (h : K₁.space = K₂.space) :
    ∃ K : Geometry.SimplicialComplex ℝ E, IsSubdivision K K₁ ∧ IsSubdivision K K₂ ∧
      K.faces.Finite := by
  classical
  obtain ⟨K, hK₁, hfin, hunion⟩ := exists_isSubdivision_subcomplexes K₁
    (fun t : K₂.faces => convexHull ℝ ((t : Finset E) : Set E))
    (fun t => isPolyhedron_convexHull_of_affineIndependent _ (K₂.indep t.2))
    (fun t => h ▸ K₂.convexHull_subset_space t.2)
  refine ⟨K, hK₁, isSubdivision_of_forall_convexHull_eq_biUnion K K₂ (hK₁.space_eq.trans h)
    fun t ht => hunion ⟨t, ht⟩, hfin⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Triangulation

section Mod_PiecewiseAffineSimplicial
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem IsPiecewiseAffineOn.exists_isSubdivision_affineOn_faces
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {f : E → F}
    (hf : IsPiecewiseAffineOn f K.space) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, IsSubdivision K' K ∧ K'.faces.Finite ∧
      ∀ s ∈ K'.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E)) := by
  classical
  choose! ι hι C A hCA hnhds using hf
  choose! u hu using fun x (hx : x ∈ K.space) => mem_nhdsWithin.mp (hnhds x hx)
  have hcomp : IsCompact K.space := (isPolyhedron_space K).isCompact
  obtain ⟨t, ht, hcover⟩ := hcomp.elim_nhds_subcover u
    fun x hx => (hu x hx).1.mem_nhds (hu x hx).2.1
  have hfin : ∀ x : t, Finite (ι x) := fun x => hι x (ht x x.2)
  let Q : (Σ x : t, ι x) → Set E := fun p => C p.1 p.2
  have hQ : ∀ p, IsPolyhedron (Q p) := fun p => (hCA p.1 (ht p.1 p.1.2) p.2).1.isPolyhedron
  have hQK : ∀ p, Q p ⊆ K.space := fun p => (hCA p.1 (ht p.1 p.1.2) p.2).2.1
  obtain ⟨K', hK', hfin', hunion⟩ := exists_isSubdivision_subcomplexes K Q hQ hQK
  refine ⟨K', hK', hfin', fun s hs => ?_⟩
  have hx₀ : s.centroid ℝ id ∈ openSimplex s :=
    centroid_mem_openSimplex (K'.nonempty_of_mem_faces hs)
  have hx₀K : s.centroid ℝ id ∈ K.space :=
    hK'.space_eq ▸ K'.convexHull_subset_space hs (openSimplex_subset_convexHull s hx₀)
  obtain ⟨x, hxt, hx₀u⟩ := mem_iUnion₂.mp (hcover hx₀K)
  have hxK : x ∈ K.space := ht x hxt
  obtain ⟨i, hx₀i⟩ := mem_iUnion.mp ((hu x hxK).2.2 ⟨hx₀u, hx₀K⟩)
  have hx₀Q : s.centroid ℝ id ∈ Q ⟨⟨x, hxt⟩, i⟩ := hx₀i
  rw [hunion ⟨⟨x, hxt⟩, i⟩] at hx₀Q
  obtain ⟨s', ⟨hs', hs'Q⟩, hx₀s'⟩ := mem_iUnion₂.mp hx₀Q
  have hss' : s ⊆ s' := face_subset_of_mem_openSimplex_of_mem_convexHull K' hs hs' hx₀ hx₀s'
  refine ⟨A x i, fun y hy => (hCA x hxK i).2.2 ?_⟩
  exact hs'Q (convexHull_mono (Finset.coe_subset.mpr hss') hy)

open Classical in
theorem exists_isSubdivision_affineOn_faces_finset
    {ι : Type*} (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (I : Finset ι) (f : ι → E → F)
    (hf : ∀ i ∈ I, IsPiecewiseAffineOn (f i) K.space) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, IsSubdivision K' K ∧ K'.faces.Finite ∧
      ∀ i ∈ I, ∀ s ∈ K'.faces,
        ∃ A : E →ᵃ[ℝ] F, EqOn (f i) A (convexHull ℝ (s : Set E)) := by
  induction I using Finset.induction_on with
  | empty =>
      refine ⟨K, IsSubdivision.refl K, Set.toFinite K.faces, ?_⟩
      simp
  | @insert i I hi ih =>
      have hfI : ∀ j ∈ I, IsPiecewiseAffineOn (f j) K.space :=
        fun j hj => hf j (Finset.mem_insert_of_mem hj)
      obtain ⟨K₁, hK₁, hfin₁, hface₁⟩ := ih hfI
      let _ : Finite K₁.faces := hfin₁.to_subtype
      have hfi : IsPiecewiseAffineOn (f i) K₁.space := by
        rw [hK₁.space_eq]
        exact hf i (Finset.mem_insert_self i I)
      obtain ⟨K₂, hK₂, hfin₂, hface₂⟩ :=
        hfi.exists_isSubdivision_affineOn_faces K₁
      refine ⟨K₂, hK₂.trans hK₁, hfin₂, ?_⟩
      intro j hj s hs
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hface₂ s hs
      · obtain ⟨t, ht, hst⟩ := hK₂.exists_face_subset hs
        obtain ⟨A, hA⟩ := hface₁ j hj t ht
        exact ⟨A, hA.mono hst⟩

open Classical in
theorem exists_isSubdivision_affineOn_faces_finite
    {ι : Type*} [Finite ι] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (f : ι → E → F) (hf : ∀ i, IsPiecewiseAffineOn (f i) K.space) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, IsSubdivision K' K ∧ K'.faces.Finite ∧
      ∀ i, ∀ s ∈ K'.faces,
        ∃ A : E →ᵃ[ℝ] F, EqOn (f i) A (convexHull ℝ (s : Set E)) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨K', hK', hfin, hface⟩ :=
    exists_isSubdivision_affineOn_faces_finset K Finset.univ f (fun i _ => hf i)
  exact ⟨K', hK', hfin, fun i => hface i (Finset.mem_univ i)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_PiecewiseAffineSimplicial

section Mod_Groupoid
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable (n : ℕ)

def plPregroupoid : Pregroupoid (EuclideanSpace ℝ (Fin n)) where
  property f u := IsPiecewiseAffineOn f u
  comp hf hg _ _ _ := hg.comp hf
  id_mem := isPiecewiseAffineOn_id isOpen_univ
  locality _ h := isPiecewiseAffineOn_of_locally h
  congr _ hfg hf := hf.congr fun x hx => hfg x hx

def plGroupoid : StructureGroupoid (EuclideanSpace ℝ (Fin n)) := (plPregroupoid n).groupoid

variable {n}

theorem mem_plGroupoid_iff
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} :
    e ∈ plGroupoid n ↔ IsPiecewiseAffineOn e e.source ∧ IsPiecewiseAffineOn e.symm e.target :=
  mem_groupoid_of_pregroupoid

theorem mem_plGroupoid_of_isPiecewiseAffineOn
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (he : IsPiecewiseAffineOn e e.source) : e ∈ plGroupoid n :=
  mem_plGroupoid_iff.mpr ⟨he, he.symm⟩

theorem ofSet_mem_plGroupoid {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsOpen s) :
    OpenPartialHomeomorph.ofSet s hs ∈ plGroupoid n :=
  mem_plGroupoid_of_isPiecewiseAffineOn (isPiecewiseAffineOn_id hs)

instance : ClosedUnderRestriction (plGroupoid n) :=
  (closedUnderRestriction_iff_id_le _).mpr <| by
    rw [StructureGroupoid.le_iff]
    rintro e ⟨s, hs, hes⟩
    exact (plGroupoid n).mem_of_eqOnSource (ofSet_mem_plGroupoid hs) hes

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Groupoid

section Mod_Incidence
open Finset

namespace DifferentialGeometry.Topology.SimplicialComplex

variable {ι : Type*}


def link [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (s : Finset ι) :
    PreAbstractSimplicialComplex ι where
  faces := {t | t.Nonempty ∧ Disjoint s t ∧ s ∪ t ∈ K}
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨ht.1, ?_⟩
    intro u hut hu
    refine ⟨hu, ht.2.1.mono_right hut, ?_⟩
    exact (K.isRelLowerSet_faces ht.2.2).2 (union_subset_union_right hut)
      (hu.mono subset_union_right)

@[simp]
theorem mem_link [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {s t : Finset ι} :
    t ∈ link K s ↔ t.Nonempty ∧ Disjoint s t ∧ s ∪ t ∈ K := Iff.rfl

theorem link_le [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (s : Finset ι) :
    link K s ≤ K := by
  intro t ht
  exact (K.isRelLowerSet_faces ht.2.2).2 subset_union_right ht.1

instance [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) [Finite K.faces]
    (s : Finset ι) : Finite (link K s).faces :=
  Set.Finite.to_subtype ((Set.toFinite K.faces).subset (link_le K s))

instance : Finite (⊥ : PreAbstractSimplicialComplex ι).faces :=
  Set.finite_empty.to_subtype

instance (K L : PreAbstractSimplicialComplex ι) [Finite K.faces] [Finite L.faces] :
    Finite (K ⊔ L).faces :=
  ((Set.toFinite K.faces).union (Set.toFinite L.faces)).to_subtype

instance (K : PreAbstractSimplicialComplex ι) [Finite K.faces]
    (L : PreAbstractSimplicialComplex ι) : Finite (K ⊓ L).faces :=
  ((Set.toFinite K.faces).subset Set.inter_subset_left).to_subtype

instance {κ : Type*} [DecidableEq κ] (K : PreAbstractSimplicialComplex ι) [Finite K.faces]
    (f : ι → κ) : Finite (K.map f).faces :=
  ((Set.toFinite K.faces).image (fun s => s.image f)).to_subtype

noncomputable section

variable (K : PreAbstractSimplicialComplex ι) [Finite K.faces]


def facesOfCard (n : ℕ) : Finset (Finset ι) :=
  (Set.toFinite K.faces).toFinset.filter (fun s => s.card = n)

@[simp]
theorem mem_facesOfCard {n : ℕ} {s : Finset ι} :
    s ∈ facesOfCard K n ↔ s ∈ K ∧ s.card = n := by
  classical
  change s ∈ (Set.toFinite K.faces).toFinset.filter (fun s => s.card = n) ↔
    s ∈ K.faces ∧ s.card = n
  simp

@[simp]
theorem facesOfCard_zero : facesOfCard K 0 = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨hs, hcard⟩ := (mem_facesOfCard K).mp hs
  exact (K.isRelLowerSet_faces hs).1.ne_empty (card_eq_zero.mp hcard)


def cofaces [DecidableEq ι] (s : Finset ι) (n : ℕ) : Finset (Finset ι) :=
  (facesOfCard K n).filter (s ⊆ ·)

@[simp]
theorem mem_cofaces [DecidableEq ι] {s t : Finset ι} {n : ℕ} :
    t ∈ cofaces K s n ↔ t ∈ K ∧ t.card = n ∧ s ⊆ t := by
  simp [cofaces, and_assoc]

def linkFaceEquiv [DecidableEq ι] (s : Finset ι) (n : ℕ) (hn : 0 < n) :
    {t // t ∈ facesOfCard (link K s) n} ≃
      {u // u ∈ cofaces K s (s.card + n)} where
  toFun t := ⟨s ∪ t.1, by
    obtain ⟨⟨_, hd, hface⟩, hc⟩ := (mem_facesOfCard (link K s)).mp t.2
    exact (mem_cofaces K).mpr ⟨hface, by rw [card_union_of_disjoint hd, hc],
      subset_union_left⟩⟩
  invFun u := ⟨u.1 \ s, by
    obtain ⟨hface, hc, hsu⟩ := (mem_cofaces K).mp u.2
    have hcard : (u.1 \ s).card = n := by
      rw [card_sdiff_of_subset hsu, hc, Nat.add_sub_cancel_left]
    apply (mem_facesOfCard (link K s)).mpr
    exact ⟨⟨card_pos.mp (by omega), disjoint_sdiff_self_right,
      by simpa only [union_sdiff_of_subset hsu] using hface⟩, hcard⟩⟩
  left_inv t := by
    apply Subtype.ext
    exact union_sdiff_cancel_left ((mem_facesOfCard (link K s)).mp t.2).1.2.1
  right_inv u := by
    apply Subtype.ext
    exact union_sdiff_of_subset ((mem_cofaces K).mp u.2).2.2

@[simp]
theorem linkFaceEquiv_apply [DecidableEq ι] (s : Finset ι) (n : ℕ) (hn : 0 < n)
    (t : {t // t ∈ facesOfCard (link K s) n}) :
    (linkFaceEquiv K s n hn t).1 = s ∪ t.1 := rfl

@[simp]
theorem linkFaceEquiv_symm_apply [DecidableEq ι] (s : Finset ι) (n : ℕ) (hn : 0 < n)
    (u : {u // u ∈ cofaces K s (s.card + n)}) :
    ((linkFaceEquiv K s n hn).symm u).1 = u.1 \ s := rfl


theorem card_facesOfCard_link [DecidableEq ι] (s : Finset ι) (n : ℕ) (hn : 0 < n) :
    (facesOfCard (link K s) n).card = (cofaces K s (s.card + n)).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (linkFaceEquiv K s n hn)

theorem sum_card_cofaces [DecidableEq ι] (k n : ℕ) (hk : 0 < k) :
    ∑ s ∈ facesOfCard K k, (cofaces K s n).card =
      n.choose k * (facesOfCard K n).card := by
  classical
  have hcount (t : Finset ι) (ht : t ∈ facesOfCard K n) :
      ((facesOfCard K k).filter (· ⊆ t)) = t.powersetCard k := by
    ext s
    simp only [mem_filter, mem_facesOfCard, mem_powersetCard]
    constructor
    · rintro ⟨⟨_, hs⟩, hst⟩
      exact ⟨hst, hs⟩
    · rintro ⟨hst, hs⟩
      exact ⟨⟨(K.isRelLowerSet_faces ((mem_facesOfCard K).mp ht).1).2 hst
        (card_pos.mp (hs ▸ hk)), hs⟩, hst⟩
  calc
    _ = ∑ t ∈ facesOfCard K n, ((facesOfCard K k).filter (· ⊆ t)).card := by
      exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun s t : Finset ι => s ⊆ t)
    _ = ∑ t ∈ facesOfCard K n, n.choose k := by
      apply sum_congr rfl
      intro t ht
      rw [hcount t ht, card_powersetCard, ((mem_facesOfCard K).mp ht).2]
    _ = _ := by simp [Nat.mul_comm]


theorem sum_card_facesOfCard_link [DecidableEq ι] (k n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    ∑ s ∈ facesOfCard K k, (facesOfCard (link K s) n).card =
      (k + n).choose k * (facesOfCard K (k + n)).card := by
  calc
    _ = ∑ s ∈ facesOfCard K k, (cofaces K s (k + n)).card := by
      apply sum_congr rfl
      intro s hs
      rw [card_facesOfCard_link K s n hn, ((mem_facesOfCard K).mp hs).2]
    _ = _ := sum_card_cofaces K k (k + n) hk

end

end DifferentialGeometry.Topology.SimplicialComplex
end Mod_Incidence

section Mod_MaximalFace
noncomputable section

namespace DifferentialGeometry.Topology.SimplicialComplex

variable {ι : Type*} (K : PreAbstractSimplicialComplex ι) (s : Finset ι)


def faceCostar : PreAbstractSimplicialComplex ι where
  faces := {t | t ∈ K ∧ ¬s ⊆ t}
  isRelLowerSet_faces := by
    intro t ht
    exact ⟨(K.isRelLowerSet_faces ht.1).1, fun u hut hu ↦
      ⟨(K.isRelLowerSet_faces ht.1).2 hut hu, fun hsu ↦ ht.2 (hsu.trans hut)⟩⟩


@[simp]
theorem mem_faceCostar (t : Finset ι) : t ∈ faceCostar K s ↔ t ∈ K ∧ ¬s ⊆ t := Iff.rfl


theorem faceCostar_le : faceCostar K s ≤ K := fun _ h ↦ h.1


theorem notMem_faceCostar_self : s ∉ faceCostar K s := fun h ↦ h.2 (Finset.Subset.refl _)

theorem faceCostar_faces_eq_diff_singleton (hs : s ∈ K) (hmax : IsMax (⟨s, hs⟩ : K.faces)) :
    (faceCostar K s).faces = K.faces \ {s} := by
  ext t
  constructor
  · rintro ⟨ht, hst⟩
    exact ⟨ht, fun he ↦ hst (by rw [Set.mem_singleton_iff.mp he])⟩
  · rintro ⟨ht, hts⟩
    refine ⟨ht, fun hst ↦ hts ?_⟩
    have hts' : t ⊆ s := hmax (show (⟨s, hs⟩ : K.faces) ≤ ⟨t, ht⟩ from hst)
    exact Finset.Subset.antisymm hts' hst


instance finite_faceCostar_faces [Finite K.faces] : Finite (faceCostar K s).faces :=
  Finite.of_injective (fun t : (faceCostar K s).faces ↦ (⟨t.val, t.prop.1⟩ : K.faces))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun t : K.faces ↦ t.val) h))


theorem card_faceCostar_lt [Finite K.faces] (hs : s ∈ K) :
    Nat.card (faceCostar K s).faces < Nat.card K.faces := by
  let := Fintype.ofFinite K.faces
  let := Fintype.ofFinite (faceCostar K s).faces
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective
    (fun t : (faceCostar K s).faces ↦ (⟨t.val, t.prop.1⟩ : K.faces))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun t : K.faces ↦ t.val) h))
  intro h
  obtain ⟨t, ht⟩ := h ⟨s, hs⟩
  have he : t.val = s := congrArg Subtype.val ht
  apply t.prop.2
  rw [he]

section Geometry

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  (K : Geometry.SimplicialComplex 𝕜 E) (s : Finset E)

def geometricFaceCostar : Geometry.SimplicialComplex 𝕜 E where
  toPreAbstractSimplicialComplex := faceCostar K.toPreAbstractSimplicialComplex s
  indep ht := K.indep ht.1
  inter_subset_convexHull ht hu := K.inter_subset_convexHull ht.1 hu.1


@[simp]
theorem geometricFaceCostar_toPreAbstractSimplicialComplex :
    (geometricFaceCostar K s).toPreAbstractSimplicialComplex =
      faceCostar K.toPreAbstractSimplicialComplex s := rfl


theorem geometricFaceCostar_le : geometricFaceCostar K s ≤ K := fun _ h ↦ h.1


instance finite_geometricFaceCostar_faces [Finite K.faces] : Finite (geometricFaceCostar K s).faces :=
  finite_faceCostar_faces K.toPreAbstractSimplicialComplex s

theorem space_geometricFaceCostar_union (hs : s ∈ K.facets) :
    K.space = (geometricFaceCostar K s).space ∪ convexHull 𝕜 (s : Set E) := by
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    by_cases hst : s ⊆ t
    · exact Or.inr ((hs.2 ht hst) ▸ hxt)
    · exact Or.inl (Geometry.SimplicialComplex.mem_space_iff.mpr ⟨t, ⟨ht, hst⟩, hxt⟩)
  · rintro (hx | hx)
    · obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
      exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨t, ht.1, hxt⟩
    · exact Geometry.SimplicialComplex.convexHull_subset_space hs.1 hx

end Geometry

end DifferentialGeometry.Topology.SimplicialComplex
end
end Mod_MaximalFace

section Mod_GeometricLink
noncomputable section

namespace DifferentialGeometry.Topology.SimplicialComplex

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [DecidableEq E] (K : Geometry.SimplicialComplex 𝕜 E) (s : Finset E)


def geometricLink : Geometry.SimplicialComplex 𝕜 E where
  toPreAbstractSimplicialComplex := link K.toPreAbstractSimplicialComplex s
  indep ht := K.indep (link_le K.toPreAbstractSimplicialComplex s ht)
  inter_subset_convexHull ht hu := K.inter_subset_convexHull
    (link_le K.toPreAbstractSimplicialComplex s ht)
    (link_le K.toPreAbstractSimplicialComplex s hu)


@[simp]
theorem geometricLink_toPreAbstractSimplicialComplex :
    (geometricLink K s).toPreAbstractSimplicialComplex = link K.toPreAbstractSimplicialComplex s := rfl


theorem geometricLink_le : geometricLink K s ≤ K := link_le K.toPreAbstractSimplicialComplex s


instance finite_geometricLink_faces [Finite K.faces] : Finite (geometricLink K s).faces :=
  inferInstanceAs (Finite (link K.toPreAbstractSimplicialComplex s).faces)


theorem mem_geometricLink_singleton (p : E) (t : Finset E) :
    t ∈ (geometricLink K {p}).faces ↔ t.Nonempty ∧ p ∉ t ∧ insert p t ∈ K.faces := by
  change (t.Nonempty ∧ Disjoint {p} t ∧ {p} ∪ t ∈ K.faces) ↔ _
  simp only [Finset.disjoint_singleton_left, Finset.singleton_union]


theorem geometricLink_singleton_le_costar (p : E) :
    geometricLink K {p} ≤ geometricFaceCostar K {p} := by
  intro t ht
  refine ⟨geometricLink_le K {p} ht, ?_⟩
  have hp := (mem_geometricLink_singleton K p t).mp ht |>.2.1
  simpa only [Finset.singleton_subset_iff] using hp


theorem geometricLink_singleton_space_subset_costar (p : E) :
    (geometricLink K {p}).space ⊆ (geometricFaceCostar K {p}).space := by
  intro x hx
  obtain ⟨t, ht, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  exact Geometry.SimplicialComplex.mem_space_iff.mpr
    ⟨t, geometricLink_singleton_le_costar K p ht, hx⟩

end DifferentialGeometry.Topology.SimplicialComplex
end
end Mod_GeometricLink

section Mod_Polyhedron
open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def IsPLHomeomorphOn (f : E → F) (P : Set E) (Q : Set F) : Prop :=
  BijOn f P Q ∧ IsPiecewiseAffineOn f P ∧ IsPiecewiseAffineOn (Function.invFunOn f P) Q

theorem isHPolytope_stdSimplex (ι : Type) [Fintype ι] : IsHPolytope (stdSimplex ℝ ι) := by
  refine ⟨isCompact_stdSimplex ℝ ι, ι ⊕ Bool, inferInstance,
    Sum.elim (fun i => -(LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ))
      (fun b => if b then ∑ i, (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)
        else -∑ i, (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)),
    Sum.elim (fun _ => 0) (fun b => if b then 1 else -1), ?_⟩
  ext x
  simp only [stdSimplex, mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    LinearMap.neg_apply, LinearMap.proj_apply, Bool.forall_bool, Bool.false_eq_true, if_false,
    if_true, LinearMap.sum_apply, neg_le_neg_iff]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨fun i => by linarith [h0 i], h1.ge, h1.le⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨fun i => by linarith [h0 i], le_antisymm h2 h1⟩

theorem isPLHomeomorphOn_id_of_isHPolytope {P : Set E} (hP : IsHPolytope P) :
    IsPLHomeomorphOn (id : E → E) P P :=
  ⟨bijOn_id P, isPiecewiseAffineOn_of_affine_of_isHPolytope (AffineMap.id ℝ E) hP,
    (isPiecewiseAffineOn_of_affine_of_isHPolytope (AffineMap.id ℝ E) hP).congr
      fun _ hy => (bijOn_id P).invOn_invFunOn.1 hy⟩

def stdSimplexBoundary (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin (n + 1)) ∧ ∃ i, x i = 0}

def IsPLBall (n : ℕ) (P : Set E) : Prop :=
  ∃ f : (Fin (n + 1) → ℝ) → E, IsPLHomeomorphOn f (stdSimplex ℝ (Fin (n + 1))) P

def IsPLSphere (n : ℕ) (P : Set E) : Prop :=
  ∃ f : (Fin (n + 2) → ℝ) → E, IsPLHomeomorphOn f (stdSimplexBoundary (n + 1)) P

theorem IsPLBall.nonempty {n : ℕ} {P : Set E} (hP : IsPLBall n P) : P.Nonempty := by
  obtain ⟨f, hf⟩ := hP
  exact ⟨f (Pi.single (0 : Fin (n + 1)) 1), hf.1.mapsTo (single_mem_stdSimplex ℝ _)⟩

theorem IsPLSphere.nonempty {n : ℕ} {P : Set E} (hP : IsPLSphere n P) : P.Nonempty := by
  obtain ⟨f, hf⟩ := hP
  refine ⟨f (Pi.single (0 : Fin (n + 2)) 1), hf.1.mapsTo ⟨single_mem_stdSimplex ℝ _, 1, ?_⟩⟩
  simp

theorem isPLBall_stdSimplex (n : ℕ) : IsPLBall n (stdSimplex ℝ (Fin (n + 1))) :=
  ⟨id, isPLHomeomorphOn_id_of_isHPolytope (isHPolytope_stdSimplex _)⟩

open Classical in
def IsCombinatorialManifold : ℕ → Geometry.SimplicialComplex ℝ E → Prop
  | 0, K => ∀ v, {v} ∈ K.faces → (SimplicialComplex.geometricLink K {v}).faces = ∅
  | n + 1, K => ∀ v, {v} ∈ K.faces → IsPLSphere n (SimplicialComplex.geometricLink K {v}).space


open Classical in
def CombinatorialManifoldPLStructure (n : ℕ) : Prop :=
  ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))), Finite K.faces →
    IsCombinatorialManifold n K →
    ∃ C : ChartedSpace (EuclideanSpace ℝ (Fin n)) K.space,
      letI := C
      HasGroupoid K.space (plGroupoid n) ∧
      ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) K.space,
        IsPiecewiseAffineOn (fun p => if h : p ∈ K.space then e ⟨p, h⟩ else 0)
          (Subtype.val '' e.source) ∧
        IsPiecewiseAffineOn (fun y => ((e.symm y : K.space) : EuclideanSpace ℝ (Fin N))) e.target

structure PLTriangulation (n : ℕ) (X : Type u) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] where
  ambientDim : ℕ
  complex : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin ambientDim))
  finite_faces : Finite complex.faces
  map : EuclideanSpace ℝ (Fin ambientDim) → X
  bijOn : BijOn map complex.space univ
  continuousOn : ContinuousOn map complex.space
  isPiecewiseAffineOn_chart : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) X,
    IsPiecewiseAffineOn (e ∘ map) (complex.space ∩ map ⁻¹' e.source)
  isPiecewiseAffineOn_chart_symm : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) X,
    IsPiecewiseAffineOn (Function.invFunOn map complex.space ∘ e.symm) e.target

def PLManifoldTriangulation (n : ℕ) : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    [Nonempty X] (C : ChartedSpace (EuclideanSpace ℝ (Fin n)) X),
    (letI := C; HasGroupoid X (plGroupoid n)) →
    letI := C
    ∃ T : PLTriangulation n X, IsCombinatorialManifold n T.complex

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Polyhedron

section Mod_SimplicialMap
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
noncomputable def carrierFace (K : Geometry.SimplicialComplex ℝ E) (x : E) : Finset E :=
  if h : x ∈ K.space then Classical.choose (exists_face_mem_openSimplex K h) else ∅

theorem carrierFace_spec {K : Geometry.SimplicialComplex ℝ E} {x : E} (hx : x ∈ K.space) :
    carrierFace K x ∈ K.faces ∧ x ∈ openSimplex (carrierFace K x) := by
  rw [carrierFace, dif_pos hx]
  exact Classical.choose_spec (exists_face_mem_openSimplex K hx)

theorem carrierFace_mem {K : Geometry.SimplicialComplex ℝ E} {x : E} (hx : x ∈ K.space) :
    carrierFace K x ∈ K.faces :=
  (carrierFace_spec hx).1

theorem mem_openSimplex_carrierFace {K : Geometry.SimplicialComplex ℝ E} {x : E}
    (hx : x ∈ K.space) : x ∈ openSimplex (carrierFace K x) :=
  (carrierFace_spec hx).2

theorem mem_convexHull_carrierFace {K : Geometry.SimplicialComplex ℝ E} {x : E}
    (hx : x ∈ K.space) : x ∈ convexHull ℝ ((carrierFace K x : Finset E) : Set E) :=
  openSimplex_subset_convexHull _ (mem_openSimplex_carrierFace hx)

theorem carrierFace_subset {K : Geometry.SimplicialComplex ℝ E} {x : E} (hx : x ∈ K.space)
    {s : Finset E} (hs : s ∈ K.faces) (hxs : x ∈ convexHull ℝ (s : Set E)) :
    carrierFace K x ⊆ s :=
  face_subset_of_mem_openSimplex_of_mem_convexHull K (carrierFace_mem hx) hs
    (mem_openSimplex_carrierFace hx) hxs

theorem weights_eq_of_subset [DecidableEq E] {s t : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hts : t ⊆ s) {x : E}
    (hxt : x ∈ convexHull ℝ (t : Set E)) :
    ∀ v ∈ s, weights s x v = if v ∈ t then weights t x v else 0 := by
  have hxs : x ∈ convexHull ℝ (s : Set E) := convexHull_mono (Finset.coe_subset.mpr hts) hxt
  refine weights_eq hs hxs ?_ ?_
  · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hts]
    exact sum_weights hxt
  · simp_rw [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hts]
    exact sum_weights_smul hxt

theorem weights_eq_of_subset_of_mem {s t : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (hts : t ⊆ s) {x : E} (hxt : x ∈ convexHull ℝ (t : Set E)) {v : E} (hv : v ∈ t) :
    weights s x v = weights t x v := by
  classical
  rw [weights_eq_of_subset hs hts hxt v (hts hv), if_pos hv]

theorem weights_eq_zero_of_subset_of_notMem {s t : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hts : t ⊆ s) {x : E}
    (hxt : x ∈ convexHull ℝ (t : Set E)) {v : E} (hvs : v ∈ s) (hvt : v ∉ t) :
    weights s x v = 0 := by
  classical
  rw [weights_eq_of_subset hs hts hxt v hvs, if_neg hvt]

noncomputable def simplicialMap (K : Geometry.SimplicialComplex ℝ E) (φ : E → F) (x : E) : F :=
  ∑ v ∈ carrierFace K x, weights (carrierFace K x) x v • φ v

theorem simplicialMap_eq_of_mem (K : Geometry.SimplicialComplex ℝ E) (φ : E → F) {s : Finset E}
    (hs : s ∈ K.faces) {x : E} (hxs : x ∈ convexHull ℝ (s : Set E)) :
    simplicialMap K φ x = ∑ v ∈ s, weights s x v • φ v := by
  classical
  have hx : x ∈ K.space := K.convexHull_subset_space hs hxs
  have hts := carrierFace_subset hx hs hxs
  have hxt := mem_convexHull_carrierFace hx
  unfold simplicialMap
  symm
  refine (Finset.sum_subset hts fun v hv hvt => ?_).symm.trans ?_
  · rw [weights_eq_zero_of_subset_of_notMem (K.indep hs) hts hxt hv hvt, zero_smul]
  · exact Finset.sum_congr rfl fun v hv => by
      rw [weights_eq_of_subset_of_mem (K.indep hs) hts hxt hv]

theorem simplicialMap_vertex (K : Geometry.SimplicialComplex ℝ E) (φ : E → F) {v : E}
    (hv : {v} ∈ K.faces) : simplicialMap K φ v = φ v := by
  have hmem : v ∈ convexHull ℝ (({v} : Finset E) : Set E) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self v))
  rw [simplicialMap_eq_of_mem K φ hv hmem]
  have h1 : weights {v} v v = 1 := by
    have := sum_weights hmem
    rwa [Finset.sum_singleton] at this
  rw [Finset.sum_singleton, h1, one_smul]

theorem exists_affineMap_eqOn_simplicialMap [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (φ : E → F) {s : Finset E} (hs : s ∈ K.faces) :
    ∃ A : E →ᵃ[ℝ] F, EqOn (simplicialMap K φ) A (convexHull ℝ (s : Set E)) := by
  obtain ⟨A, hA⟩ := exists_affineMap_eqOn (K.indep hs) φ
  refine ⟨A, fun x hx => ?_⟩
  rw [simplicialMap_eq_of_mem K φ hs hx]
  have hw := sum_weights hx
  have h1 : ∑ v ∈ s, weights s x v • v = s.affineCombination ℝ id (weights s x) :=
    (Finset.affineCombination_eq_linear_combination s id (weights s x) hw).symm
  have h2 : ∑ v ∈ s, weights s x v • A v = s.affineCombination ℝ (A ∘ id) (weights s x) :=
    (Finset.affineCombination_eq_linear_combination s (A ∘ id) (weights s x) hw).symm
  calc ∑ v ∈ s, weights s x v • φ v
      = ∑ v ∈ s, weights s x v • A v := Finset.sum_congr rfl fun v hv => by rw [hA v hv]
    _ = A (∑ v ∈ s, weights s x v • v) := by
        rw [h1, h2, Finset.map_affineCombination s id (weights s x) hw A]
    _ = A x := by rw [sum_weights_smul hx]

theorem isPiecewiseAffineOn_simplicialMap [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (φ : E → F) :
    IsPiecewiseAffineOn (simplicialMap K φ) K.space :=
  isPiecewiseAffineOn_space_of_forall_face K fun _ hs =>
    exists_affineMap_eqOn_simplicialMap K φ hs

theorem simplicialMap_mem_convexHull_image [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E)
    (φ : E → F) {s : Finset E} (hs : s ∈ K.faces) {x : E} (hxs : x ∈ convexHull ℝ (s : Set E)) :
    simplicialMap K φ x ∈ convexHull ℝ ((s.image φ : Finset F) : Set F) := by
  rw [simplicialMap_eq_of_mem K φ hs hxs]
  exact (convex_convexHull ℝ _).sum_mem (fun v hv => weights_nonneg hxs hv) (sum_weights hxs)
    fun v hv => subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hv))

theorem simplicialMap_mapsTo [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E)
    (L : Geometry.SimplicialComplex ℝ F) (φ : E → F) (hφ : ∀ s ∈ K.faces, s.image φ ∈ L.faces) :
    MapsTo (simplicialMap K φ) K.space L.space := fun _ hx =>
  L.convexHull_subset_space (hφ _ (carrierFace_mem hx))
    (simplicialMap_mem_convexHull_image K φ (carrierFace_mem hx) (mem_convexHull_carrierFace hx))

theorem simplicialMap_simplicialMap [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E)
    (L : Geometry.SimplicialComplex ℝ F) (φ : E → F) (ψ : F → E)
    (hφ : ∀ s ∈ K.faces, s.image φ ∈ L.faces) (hψφ : ∀ s ∈ K.faces, ∀ v ∈ s, ψ (φ v) = v)
    {x : E} (hx : x ∈ K.space) : simplicialMap L ψ (simplicialMap K φ x) = x := by
  classical
  have hs : carrierFace K x ∈ K.faces := carrierFace_mem hx
  have hxs : x ∈ convexHull ℝ ((carrierFace K x : Finset E) : Set E) :=
    mem_convexHull_carrierFace hx
  set s := carrierFace K x with hsdef
  have hinj : ∀ v ∈ s, ∀ w ∈ s, φ v = φ w → v = w := fun v hv w hw h => by
    rw [← hψφ s hs v hv, ← hψφ s hs w hw, h]
  have ht : s.image φ ∈ L.faces := hφ s hs
  have hfx : simplicialMap K φ x = ∑ v ∈ s, weights s x v • φ v :=
    simplicialMap_eq_of_mem K φ hs hxs
  have hfxt : simplicialMap K φ x ∈ convexHull ℝ ((s.image φ : Finset F) : Set F) :=
    simplicialMap_mem_convexHull_image K φ hs hxs
  have hwt : ∀ u ∈ s.image φ, weights (s.image φ) (simplicialMap K φ x) u = weights s x (ψ u) := by
    refine weights_eq (L.indep ht) hfxt ?_ ?_
    · rw [Finset.sum_image hinj, ← sum_weights hxs]
      exact Finset.sum_congr rfl fun v hv => by rw [hψφ s hs v hv]
    · rw [Finset.sum_image hinj, hfx]
      exact Finset.sum_congr rfl fun v hv => by rw [hψφ s hs v hv]
  rw [simplicialMap_eq_of_mem L ψ ht hfxt, Finset.sum_congr rfl fun u hu => by rw [hwt u hu],
    Finset.sum_image hinj]
  conv_rhs => rw [← sum_weights_smul hxs]
  exact Finset.sum_congr rfl fun v hv => by rw [hψφ s hs v hv]

theorem isPLHomeomorphOn_simplicialMap [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [DecidableEq E] [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (L : Geometry.SimplicialComplex ℝ F) [Finite L.faces] (φ : E → F) (ψ : F → E)
    (hφ : ∀ s ∈ K.faces, s.image φ ∈ L.faces) (hψ : ∀ t ∈ L.faces, t.image ψ ∈ K.faces)
    (hψφ : ∀ s ∈ K.faces, ∀ v ∈ s, ψ (φ v) = v) (hφψ : ∀ t ∈ L.faces, ∀ u ∈ t, φ (ψ u) = u) :
    IsPLHomeomorphOn (simplicialMap K φ) K.space L.space := by
  have hinv : InvOn (simplicialMap L ψ) (simplicialMap K φ) K.space L.space :=
    ⟨fun _ hx => simplicialMap_simplicialMap K L φ ψ hφ hψφ hx,
      fun _ hy => simplicialMap_simplicialMap L K ψ φ hψ hφψ hy⟩
  have hbij : BijOn (simplicialMap K φ) K.space L.space :=
    hinv.bijOn (simplicialMap_mapsTo K L φ hφ) (simplicialMap_mapsTo L K ψ hψ)
  refine ⟨hbij, isPiecewiseAffineOn_simplicialMap K φ,
    (isPiecewiseAffineOn_simplicialMap L ψ).congr fun y hy => ?_⟩
  have h1 := hbij.invOn_invFunOn
  exact hbij.injOn (hbij.surjOn.mapsTo_invFunOn hy) (simplicialMap_mapsTo L K ψ hψ hy)
    ((h1.2 hy).trans (hinv.2 hy).symm)

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_SimplicialMap

section Mod_SimplicialImage
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem injOn_of_injOn_simplicialMap (K : Geometry.SimplicialComplex ℝ E) (φ : E → F)
    (hinj : InjOn (simplicialMap K φ) K.space) {σ : Finset E} (hσ : σ ∈ K.faces) :
    InjOn φ (σ : Set E) := by
  intro v hv w hw hvw
  have hv' : {v} ∈ K.faces :=
    K.down_closed hσ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hw' : {w} ∈ K.faces :=
    K.down_closed hσ (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
  refine hinj (K.convexHull_subset_space hσ (subset_convexHull ℝ _ hv))
    (K.convexHull_subset_space hσ (subset_convexHull ℝ _ hw)) ?_
  rw [simplicialMap_vertex K φ hv', simplicialMap_vertex K φ hw', hvw]

theorem image_convexHull_simplicialMap [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E)
    (φ : E → F) {σ : Finset E} (hσ : σ ∈ K.faces) (hφ : InjOn φ (σ : Set E)) :
    simplicialMap K φ '' convexHull ℝ (σ : Set E) =
      convexHull ℝ ((σ.image φ : Finset F) : Set F) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact simplicialMap_mem_convexHull_image K φ hσ hx
  · intro y hy
    obtain ⟨μ, hμ₀, hμ₁, hμy⟩ := mem_convexHull_iff_exists_weights.mp hy
    have hinj : ∀ v ∈ σ, ∀ w ∈ σ, φ v = φ w → v = w := fun v hv w hw h => hφ hv hw h
    rw [Finset.sum_image hinj] at hμ₁ hμy
    have hx : ∑ v ∈ σ, μ (φ v) • v ∈ convexHull ℝ (σ : Set E) :=
      (convex_convexHull ℝ _).sum_mem (fun v hv => hμ₀ _ (Finset.mem_image_of_mem φ hv)) hμ₁
        fun v hv => subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
    refine ⟨_, hx, ?_⟩
    rw [simplicialMap_eq_of_mem K φ hσ hx, ← hμy]
    exact Finset.sum_congr rfl fun v hv => by rw [weights_eq (K.indep hσ) hx hμ₁ rfl v hv]

section Image

variable [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E) (φ : E → F)

def simplicialImageFaces : Set (Finset F) := {t | ∃ σ ∈ K.faces, t = σ.image φ}

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem simplicialImageFaces_isRelLowerSet :
    IsRelLowerSet (simplicialImageFaces K φ) Finset.Nonempty := by
  rintro t ⟨σ, hσ, rfl⟩
  refine ⟨(K.nonempty_of_mem_faces hσ).image φ, fun g hgt hg => ?_⟩
  refine ⟨σ.filter fun v => φ v ∈ g, ?_, (image_filter_mem_eq hgt).symm⟩
  refine K.down_closed hσ (Finset.filter_subset _ _) ?_
  obtain ⟨u, hu⟩ := hg
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hgt hu)
  exact ⟨v, Finset.mem_filter.mpr ⟨hv, hu⟩⟩

theorem simplicialImageFaces_inter (hinj : InjOn (simplicialMap K φ) K.space) {t₁ t₂ : Finset F}
    (h₁ : t₁ ∈ simplicialImageFaces K φ) (h₂ : t₂ ∈ simplicialImageFaces K φ) :
    convexHull ℝ (t₁ : Set F) ∩ convexHull ℝ (t₂ : Set F) ⊆
      convexHull ℝ ((t₁ : Set F) ∩ (t₂ : Set F)) := by
  classical
  obtain ⟨σ₁, hσ₁, rfl⟩ := h₁
  obtain ⟨σ₂, hσ₂, rfl⟩ := h₂
  rintro y ⟨hy₁, hy₂⟩
  rw [← image_convexHull_simplicialMap K φ hσ₁ (injOn_of_injOn_simplicialMap K φ hinj hσ₁)] at hy₁
  rw [← image_convexHull_simplicialMap K φ hσ₂ (injOn_of_injOn_simplicialMap K φ hinj hσ₂)] at hy₂
  obtain ⟨x₁, hx₁, rfl⟩ := hy₁
  obtain ⟨x₂, hx₂, hx⟩ := hy₂
  have heq : x₂ = x₁ :=
    hinj (K.convexHull_subset_space hσ₂ hx₂) (K.convexHull_subset_space hσ₁ hx₁) hx
  rw [heq] at hx₂
  have hxν : x₁ ∈ convexHull ℝ ((σ₁ ∩ σ₂ : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hσ₁ hσ₂ ⟨hx₁, hx₂⟩
  have hν : σ₁ ∩ σ₂ ∈ K.faces := by
    refine K.down_closed hσ₁ Finset.inter_subset_left ?_
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.coe_empty, convexHull_empty] at hxν
    exact hxν
  rw [← Finset.coe_inter]
  exact convexHull_mono (Finset.coe_subset.mpr (Finset.image_inter_subset φ σ₁ σ₂))
    (simplicialMap_mem_convexHull_image K φ hν hxν)

variable (hind : ∀ σ ∈ K.faces, AffineIndependent ℝ ((↑) : {u // u ∈ σ.image φ} → F))
  (hinj : InjOn (simplicialMap K φ) K.space)

def simplicialImage : Geometry.SimplicialComplex ℝ F where
  faces := simplicialImageFaces K φ
  isRelLowerSet_faces := simplicialImageFaces_isRelLowerSet K φ
  indep := by
    rintro t ⟨σ, hσ, rfl⟩
    exact hind σ hσ
  inter_subset_convexHull h₁ h₂ := simplicialImageFaces_inter K φ hinj h₁ h₂

theorem mem_simplicialImage_faces_iff {t : Finset F} :
    t ∈ (simplicialImage K φ hind hinj).faces ↔ ∃ σ ∈ K.faces, t = σ.image φ := Iff.rfl

theorem simplicialImage_faces_finite [Finite K.faces] :
    (simplicialImage K φ hind hinj).faces.Finite := by
  refine ((Set.toFinite K.faces).image fun σ => σ.image φ).subset ?_
  rintro t ⟨σ, hσ, rfl⟩
  exact ⟨σ, hσ, rfl⟩

theorem simplicialImage_space :
    (simplicialImage K φ hind hinj).space = simplicialMap K φ '' K.space := by
  apply Subset.antisymm
  · intro y hy
    obtain ⟨t, ⟨σ, hσ, rfl⟩, hyt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hy
    rw [← image_convexHull_simplicialMap K φ hσ (injOn_of_injOn_simplicialMap K φ hinj hσ)] at hyt
    obtain ⟨x, hx, rfl⟩ := hyt
    exact ⟨x, K.convexHull_subset_space hσ hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨_, ⟨_, carrierFace_mem hx, rfl⟩,
      simplicialMap_mem_convexHull_image K φ (carrierFace_mem hx) (mem_convexHull_carrierFace hx)⟩

theorem isPLHomeomorphOn_simplicialImage [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [Finite K.faces] :
    IsPLHomeomorphOn (simplicialMap K φ) K.space (simplicialImage K φ hind hinj).space := by
  classical
  have : Finite (simplicialImage K φ hind hinj).faces :=
    (simplicialImage_faces_finite K φ hind hinj).to_subtype
  let V : Set E := {v | {v} ∈ K.faces}
  have hV : ∀ v ∈ V, v ∈ K.space := fun v hv =>
    K.convexHull_subset_space hv (subset_convexHull ℝ _ (by simp))
  have hφV : InjOn φ V := by
    intro v hv w hw hvw
    refine hinj (hV v hv) (hV w hw) ?_
    rw [simplicialMap_vertex K φ hv, simplicialMap_vertex K φ hw, hvw]
  have hmemV : ∀ σ ∈ K.faces, ∀ v ∈ σ, v ∈ V := fun σ hσ v hv =>
    K.down_closed hσ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hψφ : ∀ σ ∈ K.faces, ∀ v ∈ σ, Function.invFunOn φ V (φ v) = v := fun σ hσ v hv =>
    hφV.leftInvOn_invFunOn (hmemV σ hσ v hv)
  refine isPLHomeomorphOn_simplicialMap K (simplicialImage K φ hind hinj) φ
    (Function.invFunOn φ V) (fun σ hσ => ⟨σ, hσ, rfl⟩) ?_ hψφ ?_
  · rintro t ⟨σ, hσ, rfl⟩
    rw [Finset.image_image]
    have : σ.image (Function.invFunOn φ V ∘ φ) = σ.image id :=
      Finset.image_congr fun v hv => hψφ σ hσ v hv
    rw [this, Finset.image_id]
    exact hσ
  · rintro t ⟨σ, hσ, rfl⟩ u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    rw [hψφ σ hσ v hv]

end Image

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_SimplicialImage

section Mod_PLHomeomorph
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem isPiecewiseAffineOn_of_forall_isHPolytope {ι : Type*} [Finite ι] (C : ι → Set E)
    (hC : ∀ i, IsHPolytope (C i)) {f : E → F}
    (hf : ∀ i, ∃ A : E →ᵃ[ℝ] F, EqOn f A (C i)) : IsPiecewiseAffineOn f (⋃ i, C i) := by
  intro x _
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  choose A hA using hf
  refine ⟨Fin n, inferInstance, fun j => C (e.symm j), fun j => A (e.symm j),
    fun j => ⟨hC _, subset_iUnion C _, hA _⟩, ?_⟩
  rw [e.symm.surjective.iUnion_comp C]
  exact self_mem_nhdsWithin

theorem IsPiecewiseAffineWithinAt.mono_of_isPolyhedron {f : E → F} {u v : Set E} {x : E}
    (hf : IsPiecewiseAffineWithinAt f u x) (hv : IsPolyhedron v) (hvu : v ⊆ u) :
    IsPiecewiseAffineWithinAt f v x := by
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hf
  obtain ⟨κ, hκ, D, hD, rfl⟩ := hv
  have := hι
  have := hκ
  refine ⟨ι × κ, inferInstance, fun q => C q.1 ∩ D q.2, fun q => A q.1,
    fun q => ⟨(hC q.1).1.inter (hD q.2), inter_subset_right.trans (subset_iUnion D q.2),
      (hC q.1).2.2.mono inter_subset_left⟩, ?_⟩
  have hU : (⋃ q : ι × κ, C q.1 ∩ D q.2) = (⋃ i, C i) ∩ ⋃ j, D j := by
    ext y
    simp only [mem_iUnion, mem_inter_iff, Prod.exists]
    exact ⟨fun ⟨i, j, hi, hj⟩ => ⟨⟨i, hi⟩, ⟨j, hj⟩⟩, fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => ⟨i, j, hi, hj⟩⟩
  rw [hU]
  exact Filter.inter_mem (nhdsWithin_mono x hvu hCx) self_mem_nhdsWithin

theorem IsPiecewiseAffineOn.mono_of_isPolyhedron {f : E → F} {u v : Set E}
    (hf : IsPiecewiseAffineOn f u) (hv : IsPolyhedron v) (hvu : v ⊆ u) :
    IsPiecewiseAffineOn f v := fun x hx => (hf x (hvu hx)).mono_of_isPolyhedron hv hvu

theorem IsPolyhedron.isPLHomeomorphOn_id {P : Set E} (hP : IsPolyhedron P) :
    IsPLHomeomorphOn (id : E → E) P P := by
  have hpl : IsPiecewiseAffineOn (id : E → E) P := by
    obtain ⟨ι, hι, C, hC, rfl⟩ := hP
    let _ : Finite ι := hι
    exact isPiecewiseAffineOn_of_forall_isHPolytope C hC
      (fun _ => ⟨AffineMap.id ℝ E, fun _ _ => rfl⟩)
  exact ⟨bijOn_id P, hpl, hpl.congr fun _ hx => (bijOn_id P).invOn_invFunOn.1 hx⟩

namespace IsPLHomeomorphOn

variable {f : E → F} {g : F → G} {P : Set E} {Q : Set F} {R : Set G}

theorem bijOn (h : IsPLHomeomorphOn f P Q) : BijOn f P Q := h.1

theorem isPiecewiseAffineOn (h : IsPLHomeomorphOn f P Q) : IsPiecewiseAffineOn f P := h.2.1

theorem isPiecewiseAffineOn_invFunOn (h : IsPLHomeomorphOn f P Q) :
    IsPiecewiseAffineOn (Function.invFunOn f P) Q := h.2.2

theorem image_eq (h : IsPLHomeomorphOn f P Q) : f '' P = Q := h.1.image_eq

theorem symm (h : IsPLHomeomorphOn f P Q) : IsPLHomeomorphOn (Function.invFunOn f P) Q P := by
  have hinv : InvOn (Function.invFunOn f P) f P Q := h.1.invOn_invFunOn
  have hbij : BijOn (Function.invFunOn f P) Q P :=
    hinv.symm.bijOn h.1.surjOn.mapsTo_invFunOn h.1.mapsTo
  refine ⟨hbij, h.2.2, h.2.1.congr fun x hx => ?_⟩
  have hy : Function.invFunOn (Function.invFunOn f P) Q x ∈ Q := hbij.surjOn.mapsTo_invFunOn hx
  have hxy : Function.invFunOn f P (Function.invFunOn (Function.invFunOn f P) Q x) = x :=
    hbij.invOn_invFunOn.2 hx
  calc Function.invFunOn (Function.invFunOn f P) Q x
      = f (Function.invFunOn f P (Function.invFunOn (Function.invFunOn f P) Q x)) :=
        (hinv.2 hy).symm
    _ = f x := by rw [hxy]

theorem trans [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    (hf : IsPLHomeomorphOn f P Q) (hg : IsPLHomeomorphOn g Q R) :
    IsPLHomeomorphOn (g ∘ f) P R := by
  have hgf : BijOn (g ∘ f) P R := hg.1.comp hf.1
  refine ⟨hgf, ?_, ?_⟩
  · have h := hg.2.1.comp hf.2.1
    have hsub : P ⊆ f ⁻¹' Q := fun x hx => hf.1.mapsTo hx
    rwa [inter_eq_left.mpr hsub] at h
  · have h := hf.2.2.comp hg.2.2
    have hsub : R ⊆ Function.invFunOn g Q ⁻¹' Q := fun y hy => hg.1.surjOn.mapsTo_invFunOn hy
    rw [inter_eq_left.mpr hsub] at h
    refine h.congr fun z hz => ?_
    have h1 : Function.invFunOn (g ∘ f) P z ∈ P := hgf.surjOn.mapsTo_invFunOn hz
    have h2 : (g ∘ f) (Function.invFunOn (g ∘ f) P z) = z := hgf.invOn_invFunOn.2 hz
    have h3 : Function.invFunOn g Q z ∈ Q := hg.1.surjOn.mapsTo_invFunOn hz
    have h4 : g (Function.invFunOn g Q z) = z := hg.1.invOn_invFunOn.2 hz
    have h5 : Function.invFunOn f P (Function.invFunOn g Q z) ∈ P :=
      hf.1.surjOn.mapsTo_invFunOn h3
    have h6 : f (Function.invFunOn f P (Function.invFunOn g Q z)) = Function.invFunOn g Q z :=
      hf.1.invOn_invFunOn.2 h3
    refine hgf.injOn h1 h5 ?_
    simp only [Function.comp_apply] at h2 ⊢
    rw [h2, h6, h4]

end IsPLHomeomorphOn

theorem IsPLBall.of_isPLHomeomorphOn [FiniteDimensional ℝ F] {n : ℕ}
    {P : Set E} (hP : IsPLBall n P) {f : E → F} {Q : Set F} (hf : IsPLHomeomorphOn f P Q) :
    IsPLBall n Q := by
  obtain ⟨g, hg⟩ := hP
  exact ⟨f ∘ g, hg.trans hf⟩

theorem IsPLSphere.of_isPLHomeomorphOn [FiniteDimensional ℝ F] {n : ℕ}
    {P : Set E} (hP : IsPLSphere n P) {f : E → F} {Q : Set F} (hf : IsPLHomeomorphOn f P Q) :
    IsPLSphere n Q := by
  obtain ⟨g, hg⟩ := hP
  exact ⟨f ∘ g, hg.trans hf⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_PLHomeomorph

section Snip_RadialProjection
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem eq_zero_of_sum_eq_zero_of_affineIndependent {t : Finset E}
    (ht : AffineIndependent ℝ ((↑) : t → E)) {a : E → ℝ} (h₀ : ∑ v ∈ t, a v = 0)
    (h₁ : ∑ v ∈ t, a v • v = 0) : ∀ v ∈ t, a v = 0 := by
  have h := affineIndependent_iff.mp ht Finset.univ (fun i : t => a i) ?_ ?_
  · intro v hv
    exact h ⟨v, hv⟩ (Finset.mem_univ _)
  · rw [Finset.sum_coe_sort t a]
    exact h₀
  · rw [Finset.sum_coe_sort t fun v => a v • v]
    exact h₁

theorem affineIndependent_of_forall_eq_zero {t : Finset E}
    (h : ∀ a : E → ℝ, ∑ v ∈ t, a v = 0 → ∑ v ∈ t, a v • v = 0 → ∀ v ∈ t, a v = 0) :
    AffineIndependent ℝ ((↑) : t → E) := by
  classical
  rw [affineIndependent_iff_of_fintype]
  intro w hw hvs
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hvs
  let m : E → ℝ := fun v => if hv : v ∈ t then w ⟨v, hv⟩ else 0
  have hm : ∀ i : t, m i = w i := fun i => by simp [m, i.2]
  have hm₀ : ∑ v ∈ t, m v = 0 := by
    rw [← Finset.sum_coe_sort t m]
    simp_rw [hm]
    exact hw
  have hm₁ : ∑ v ∈ t, m v • v = 0 := by
    rw [← Finset.sum_coe_sort t fun v => m v • v]
    simp_rw [hm]
    exact hvs
  intro i
  rw [← hm i]
  exact h m hm₀ hm₁ i i.2
end DifferentialGeometry.Topology.PiecewiseLinear
end Snip_RadialProjection

section Snip_ConeSingleton
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem mem_openSimplex_singleton (p : E) : p ∈ openSimplex ({p} : Finset E) :=
  ⟨fun _ => 1, fun _ _ => one_pos, by simp, by simp⟩

theorem mem_of_mem_convexHull_of_singleton_mem (K : Geometry.SimplicialComplex ℝ E) {p : E}
    (hp : {p} ∈ K.faces) {t : Finset E} (ht : t ∈ K.faces)
    (h : p ∈ convexHull ℝ (t : Set E)) : p ∈ t :=
  Finset.singleton_subset_iff.mp
    (face_subset_of_mem_openSimplex_of_mem_convexHull K hp ht (mem_openSimplex_singleton p) h)
end DifferentialGeometry.Topology.PiecewiseLinear
end Snip_ConeSingleton

section Mod_PLImage
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem affineMap_apply_sum_smul (A : E →ᵃ[ℝ] F) {σ : Finset E} {μ : E → ℝ}
    (hμ : ∑ v ∈ σ, μ v = 1) : A (∑ v ∈ σ, μ v • v) = ∑ v ∈ σ, μ v • A v := by
  have h1 : ∑ v ∈ σ, μ v • v = σ.affineCombination ℝ id μ :=
    (Finset.affineCombination_eq_linear_combination σ id μ hμ).symm
  have h2 : ∑ v ∈ σ, μ v • A v = σ.affineCombination ℝ (A ∘ id) μ :=
    (Finset.affineCombination_eq_linear_combination σ (A ∘ id) μ hμ).symm
  rw [h1, h2, Finset.map_affineCombination σ id μ hμ A]

theorem affineIndependent_image_of_injOn_convexHull [DecidableEq F] (A : E →ᵃ[ℝ] F)
    {σ : Finset E} (hσ : AffineIndependent ℝ ((↑) : σ → E))
    (hinj : InjOn A (convexHull ℝ (σ : Set E))) :
    AffineIndependent ℝ ((↑) : {u // u ∈ σ.image A} → F) := by
  have hinjσ : ∀ v ∈ σ, ∀ w ∈ σ, A v = A w → v = w := fun v hv w hw h =>
    hinj (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw)) h
  refine affineIndependent_of_forall_eq_zero fun a ha₀ ha₁ => ?_
  rw [Finset.sum_image hinjσ] at ha₀ ha₁
  have hsplit : ∀ v, max (-a (A v)) 0 = max (a (A v)) 0 - a (A v) := fun v => by
    linarith [max_zero_sub_max_neg_zero_eq_self (a (A v))]
  have hc' : ∑ v ∈ σ, max (-a (A v)) 0 = ∑ v ∈ σ, max (a (A v)) 0 := by
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, ha₀, sub_zero]
  have hc0 : 0 ≤ ∑ v ∈ σ, max (a (A v)) 0 := Finset.sum_nonneg fun v _ => le_max_right _ _
  rcases hc0.lt_or_eq with hpos | hzero
  · set c := ∑ v ∈ σ, max (a (A v)) 0 with hc
    have hμ₁ : ∑ v ∈ σ, max (a (A v)) 0 * c⁻¹ = 1 := by
      rw [← Finset.sum_mul, mul_inv_cancel₀ hpos.ne']
    have hν₁ : ∑ v ∈ σ, max (-a (A v)) 0 * c⁻¹ = 1 := by
      rw [← Finset.sum_mul, hc', mul_inv_cancel₀ hpos.ne']
    have hx₁ : ∑ v ∈ σ, (max (a (A v)) 0 * c⁻¹) • v ∈ convexHull ℝ (σ : Set E) :=
      (convex_convexHull ℝ _).sum_mem
        (fun v _ => mul_nonneg (le_max_right _ _) (inv_pos.mpr hpos).le) hμ₁
        fun v hv => subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
    have hx₂ : ∑ v ∈ σ, (max (-a (A v)) 0 * c⁻¹) • v ∈ convexHull ℝ (σ : Set E) :=
      (convex_convexHull ℝ _).sum_mem
        (fun v _ => mul_nonneg (le_max_right _ _) (inv_pos.mpr hpos).le) hν₁
        fun v hv => subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
    have hdiff : ∀ v, max (a (A v)) 0 * c⁻¹ - max (-a (A v)) 0 * c⁻¹ = a (A v) * c⁻¹ := fun v => by
      rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
    have hAeq : A (∑ v ∈ σ, (max (a (A v)) 0 * c⁻¹) • v) =
        A (∑ v ∈ σ, (max (-a (A v)) 0 * c⁻¹) • v) := by
      rw [affineMap_apply_sum_smul A hμ₁, affineMap_apply_sum_smul A hν₁, ← sub_eq_zero,
        ← Finset.sum_sub_distrib]
      simp_rw [← sub_smul, hdiff, mul_comm _ c⁻¹, mul_smul]
      rw [← Finset.smul_sum, ha₁, smul_zero]
    have hxx := hinj hx₁ hx₂ hAeq
    have h0 := eq_zero_of_sum_eq_zero_of_affineIndependent hσ
      (a := fun v => max (a (A v)) 0 * c⁻¹ - max (-a (A v)) 0 * c⁻¹)
      (by rw [Finset.sum_sub_distrib, hμ₁, hν₁, sub_self])
      (by simp_rw [sub_smul]; rw [Finset.sum_sub_distrib, hxx, sub_self])
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    have h := h0 v hv
    rw [hdiff, mul_eq_zero] at h
    rcases h with h | h
    · exact h
    · exact absurd h (inv_pos.mpr hpos).ne'
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    have h1 : max (a (A v)) 0 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ => le_max_right _ _).mp hzero.symm v hv
    have h2 : max (-a (A v)) 0 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ => le_max_right _ _).mp
        (hc'.trans hzero.symm) v hv
    have h := max_zero_sub_max_neg_zero_eq_self (a (A v))
    rw [h1, h2, sub_self] at h
    exact h.symm

theorem IsPLHomeomorphOn.congr {f g : E → F} {P : Set E} {Q : Set F} (h : IsPLHomeomorphOn f P Q)
    (hfg : EqOn g f P) : IsPLHomeomorphOn g P Q := by
  have hbij : BijOn g P Q := h.bijOn.congr hfg.symm
  refine ⟨hbij, h.isPiecewiseAffineOn.congr hfg,
    h.isPiecewiseAffineOn_invFunOn.congr fun y hy => ?_⟩
  have h1 : Function.invFunOn g P y ∈ P := hbij.surjOn.mapsTo_invFunOn hy
  have h2 : g (Function.invFunOn g P y) = y := hbij.invOn_invFunOn.2 hy
  have h3 : Function.invFunOn f P y ∈ P := h.bijOn.surjOn.mapsTo_invFunOn hy
  have h4 : f (Function.invFunOn f P y) = y := h.bijOn.invOn_invFunOn.2 hy
  exact h.bijOn.injOn h1 h3 (by rw [← hfg h1, h2, h4])

theorem IsPLHomeomorphOn.homeomorph_symm {e : E ≃ₜ F} {P : Set E} {Q : Set F}
    (h : IsPLHomeomorphOn e P Q) : IsPLHomeomorphOn e.symm Q P := by
  refine h.symm.congr fun y hy => ?_
  exact e.injective ((e.apply_symm_apply y).trans (h.bijOn.invOn_invFunOn.2 hy).symm)

theorem simplicialMap_eq_of_forall_affineOn (K : Geometry.SimplicialComplex ℝ E) (f : E → F)
    (hf : ∀ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E))) :
    EqOn (simplicialMap K f) f K.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
  obtain ⟨A, hA⟩ := hf s hs
  rw [simplicialMap_eq_of_mem K f hs hxs, hA hxs]
  calc ∑ v ∈ s, weights s x v • f v = ∑ v ∈ s, weights s x v • A v :=
        Finset.sum_congr rfl fun v hv => by
          rw [hA (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))]
    _ = A (∑ v ∈ s, weights s x v • v) := (affineMap_apply_sum_smul A (sum_weights hxs)).symm
    _ = A x := by rw [sum_weights_smul hxs]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem exists_simplicialComplex_image_of_affineOn_faces [DecidableEq F]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {f : E → F}
    (hAff : ∀ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E)))
    (hinj : InjOn f K.space) :
    ∃ L : Geometry.SimplicialComplex ℝ F, L.faces.Finite ∧ L.space = f '' K.space ∧
      (∀ t : Finset F, t ∈ L.faces ↔ ∃ s ∈ K.faces, t = s.image f) ∧
      IsPLHomeomorphOn f K.space L.space := by
  classical
  have hsm := simplicialMap_eq_of_forall_affineOn K f hAff
  choose A hA using hAff
  have hind : ∀ σ ∈ K.faces, AffineIndependent ℝ ((↑) : {u // u ∈ σ.image f} → F) := by
    intro σ hσ
    have himg : σ.image f = σ.image (A σ hσ) :=
      Finset.image_congr fun v hv => hA σ hσ (subset_convexHull ℝ _ hv)
    rw [himg]
    refine affineIndependent_image_of_injOn_convexHull (A σ hσ) (K.indep hσ) ?_
    intro x hx y hy hxy
    exact hinj (K.convexHull_subset_space hσ hx) (K.convexHull_subset_space hσ hy)
      (by rw [hA σ hσ hx, hA σ hσ hy, hxy])
  have hinj' : InjOn (simplicialMap K f) K.space := by
    intro x hx y hy hxy
    rw [hsm hx, hsm hy] at hxy
    exact hinj hx hy hxy
  refine ⟨simplicialImage K f hind hinj', simplicialImage_faces_finite K f hind hinj', ?_,
    fun _ => Iff.rfl, ?_⟩
  · rw [simplicialImage_space, hsm.image_eq]
  · exact (isPLHomeomorphOn_simplicialImage K f hind hinj').congr fun x hx => (hsm hx).symm

theorem exists_isPLHomeomorphOn_image (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {f : E → F} (hf : IsPiecewiseAffineOn f K.space) (hinj : InjOn f K.space) :
    ∃ L : Geometry.SimplicialComplex ℝ F, L.faces.Finite ∧ L.space = f '' K.space ∧
      IsPLHomeomorphOn f K.space L.space := by
  classical
  obtain ⟨K', hK', hfin', hAff⟩ := hf.exists_isSubdivision_affineOn_faces K
  have : Finite K'.faces := hfin'.to_subtype
  have hspace : K'.space = K.space := hK'.space_eq
  obtain ⟨L, hfinL, hL, -, hpl⟩ := exists_simplicialComplex_image_of_affineOn_faces K' hAff
    (hspace.symm ▸ hinj)
  exact ⟨L, hfinL, by simpa only [hspace] using hL, by simpa only [hspace] using hpl⟩

theorem IsPolyhedron.image_of_isPiecewiseAffineOn {P : Set E} (hP : IsPolyhedron P) {f : E → F}
    (hf : IsPiecewiseAffineOn f P) (hinj : InjOn f P) : IsPolyhedron (f '' P) := by
  classical
  obtain ⟨K, hfin, rfl⟩ := hP.exists_simplicialComplex
  have := hfin.to_subtype
  obtain ⟨L, hfinL, hL, -⟩ := exists_isPLHomeomorphOn_image K hf hinj
  rw [← hL]
  have := hfinL.to_subtype
  exact isPolyhedron_space L

theorem IsPLBall.isPolyhedron {n : ℕ} {P : Set E} (hP : IsPLBall n P) : IsPolyhedron P := by
  obtain ⟨f, hf⟩ := hP
  rw [← hf.image_eq]
  exact (isHPolytope_stdSimplex _).isPolyhedron.image_of_isPiecewiseAffineOn
    hf.isPiecewiseAffineOn hf.bijOn.injOn

theorem IsPLHomeomorphOn.restrict {f : E → F} {P : Set E} {Q : Set F} (h : IsPLHomeomorphOn f P Q)
    {P₀ : Set E} (hP₀ : IsPolyhedron P₀) (hsub : P₀ ⊆ P) : IsPLHomeomorphOn f P₀ (f '' P₀) := by
  have hpl : IsPiecewiseAffineOn f P₀ := h.isPiecewiseAffineOn.mono_of_isPolyhedron hP₀ hsub
  have hinj : InjOn f P₀ := h.bijOn.injOn.mono hsub
  have himg : IsPolyhedron (f '' P₀) := hP₀.image_of_isPiecewiseAffineOn hpl hinj
  have himgQ : f '' P₀ ⊆ Q := (image_mono hsub).trans h.image_eq.subset
  refine ⟨hinj.bijOn_image, hpl, ?_⟩
  refine (h.isPiecewiseAffineOn_invFunOn.mono_of_isPolyhedron himg himgQ).congr fun y hy => ?_
  have hbij : BijOn f P₀ (f '' P₀) := hinj.bijOn_image
  have h1 : Function.invFunOn f P₀ y ∈ P₀ := hbij.surjOn.mapsTo_invFunOn hy
  have h2 : f (Function.invFunOn f P₀ y) = y := hbij.invOn_invFunOn.2 hy
  have h3 : Function.invFunOn f P y ∈ P := h.bijOn.surjOn.mapsTo_invFunOn (himgQ hy)
  have h4 : f (Function.invFunOn f P y) = y := h.bijOn.invOn_invFunOn.2 (himgQ hy)
  exact h.bijOn.injOn (hsub h1) h3 (h2.trans h4.symm)

theorem IsPLHomeomorphOn.isPolyhedron_preimage {f : E → F} {P : Set E} {Q : Set F}
    (h : IsPLHomeomorphOn f P Q) {R : Set F} (hR : IsPolyhedron R) (hRQ : R ⊆ Q) :
    IsPolyhedron (P ∩ f ⁻¹' R) := by
  have hsymm := h.symm
  have heq : P ∩ f ⁻¹' R = Function.invFunOn f P '' R := by
    ext x
    constructor
    · rintro ⟨hxP, hxR⟩
      exact ⟨f x, hxR, h.bijOn.invOn_invFunOn.1 hxP⟩
    · rintro ⟨y, hyR, rfl⟩
      refine ⟨h.bijOn.surjOn.mapsTo_invFunOn (hRQ hyR), ?_⟩
      rw [mem_preimage, h.bijOn.invOn_invFunOn.2 (hRQ hyR)]
      exact hyR
  rw [heq]
  exact hR.image_of_isPiecewiseAffineOn
    (hsymm.isPiecewiseAffineOn.mono_of_isPolyhedron hR hRQ) (hsymm.bijOn.injOn.mono hRQ)

theorem isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn {f : E → F} {P : Set E}
    {Q : Set F} (hP : IsPolyhedron P) (hf : IsPiecewiseAffineOn f P) (hbij : BijOn f P Q) :
    IsPLHomeomorphOn f P Q := by
  obtain ⟨K, hKfin, hK⟩ := hP.exists_simplicialComplex
  have : Finite K.faces := hKfin.to_subtype
  obtain ⟨L, -, hL, h⟩ := exists_isPLHomeomorphOn_image K (hK.symm ▸ hf)
    (hK.symm ▸ hbij.injOn)
  rwa [hL, hK, hbij.image_eq] at h

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_PLImage

section Mod_Subcomplex
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Restrict

variable (K : Geometry.SimplicialComplex ℝ E) (Q : Set E)

def restrict : Geometry.SimplicialComplex ℝ E where
  faces := {s ∈ K.faces | convexHull ℝ (s : Set E) ⊆ Q}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hsQ⟩
    exact ⟨K.nonempty_of_mem_faces hs, fun t hts ht => ⟨K.down_closed hs hts ht,
      (convexHull_mono (Finset.coe_subset.mpr hts)).trans hsQ⟩⟩
  indep hs := K.indep hs.1
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1

theorem mem_restrict_faces_iff {s : Finset E} :
    s ∈ (restrict K Q).faces ↔ s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ Q := Iff.rfl

theorem restrict_faces_subset : (restrict K Q).faces ⊆ K.faces := fun _ hs => hs.1

theorem restrict_faces_finite [Finite K.faces] : (restrict K Q).faces.Finite :=
  (Set.toFinite K.faces).subset (restrict_faces_subset K Q)

theorem restrict_space_subset : (restrict K Q).space ⊆ Q := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := (restrict K Q).mem_space_iff.mp hx
  exact hs.2 hxs

theorem restrict_space_of_eq_biUnion
    (h : Q = ⋃ s ∈ {s ∈ K.faces | convexHull ℝ (s : Set E) ⊆ Q}, convexHull ℝ (s : Set E)) :
    (restrict K Q).space = Q :=
  h.symm

theorem restrict_restrict (R : Set E) : restrict (restrict K Q) R = restrict K (Q ∩ R) := by
  ext s
  change ((s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ Q) ∧
    convexHull ℝ (s : Set E) ⊆ R) ↔ s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ Q ∩ R
  rw [subset_inter_iff]
  tauto

variable {K Q}

theorem restrict_space_mono {R : Set E} (hQR : Q ⊆ R) :
    (restrict K Q).space ⊆ (restrict K R).space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := (restrict K Q).mem_space_iff.mp hx
  exact (restrict K R).convexHull_subset_space ⟨hs.1, hs.2.trans hQR⟩ hxs

theorem restrict_convexHull_space {s : Finset E} (hs : s ∈ K.faces) :
    (restrict K (convexHull ℝ (s : Set E))).space = convexHull ℝ (s : Set E) :=
  Subset.antisymm (restrict_space_subset _ _)
    ((restrict K _).convexHull_subset_space ⟨hs, subset_rfl⟩)

theorem restrict_union_space {P : Set E} (hP : (restrict K P).space = P)
    (hQ : (restrict K Q).space = Q) : (restrict K (P ∪ Q)).space = P ∪ Q := by
  refine Subset.antisymm (restrict_space_subset _ _) (union_subset ?_ ?_)
  · exact hP.symm.subset.trans (restrict_space_mono subset_union_left)
  · exact hQ.symm.subset.trans (restrict_space_mono subset_union_right)

theorem restrict_isSubdivision (L : Geometry.SimplicialComplex ℝ E)
    (hL : ∀ t ∈ L.faces, convexHull ℝ (t : Set E) =
      ⋃ s ∈ {s ∈ K.faces | convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)},
        convexHull ℝ (s : Set E)) :
    IsSubdivision (restrict K L.space) L := by
  refine ⟨Subset.antisymm (restrict_space_subset K L.space) fun x hx => ?_, ?_⟩
  · obtain ⟨t, ht, hxt⟩ := L.mem_space_iff.mp hx
    rw [hL t ht] at hxt
    obtain ⟨s, ⟨hs, hst⟩, hxs⟩ := mem_iUnion₂.mp hxt
    exact (restrict K L.space).convexHull_subset_space
      ⟨hs, hst.trans (L.convexHull_subset_space ht)⟩ hxs
  · rintro s ⟨hs, hsL⟩
    have hx : s.centroid ℝ id ∈ openSimplex s := centroid_mem_openSimplex (K.nonempty_of_mem_faces
        hs)
    have hxL : s.centroid ℝ id ∈ L.space := hsL (openSimplex_subset_convexHull s hx)
    obtain ⟨t, ht, hxt⟩ := L.mem_space_iff.mp hxL
    rw [hL t ht] at hxt
    obtain ⟨s', ⟨hs', hs't⟩, hxs'⟩ := mem_iUnion₂.mp hxt
    refine ⟨t, ht, (convexHull_mono ?_).trans hs't⟩
    exact Finset.coe_subset.mpr (face_subset_of_mem_openSimplex_of_mem_convexHull K hs hs' hx hxs')

theorem exists_isSubdivision_restrict_space [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {Q : Set E} (hQ : IsPolyhedron Q)
    (hQK : Q ⊆ K.space) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, IsSubdivision K' K ∧ K'.faces.Finite ∧
      (restrict K' Q).space = Q := by
  obtain ⟨K', hK', hfin, hQ'⟩ :=
    exists_isSubdivision_subcomplexes K (fun _ : Unit => Q) (fun _ => hQ) fun _ => hQK
  exact ⟨K', hK', hfin, restrict_space_of_eq_biUnion K' Q (hQ' ())⟩

theorem exists_isSubdivision_restrict_isSubdivision [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (L : Geometry.SimplicialComplex ℝ E)
    [Finite L.faces] (hLK : L.space ⊆ K.space) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, IsSubdivision K' K ∧ K'.faces.Finite ∧
      IsSubdivision (restrict K' L.space) L := by
  obtain ⟨K', hK', hfin, hQ'⟩ := exists_isSubdivision_subcomplexes K
    (fun t : L.faces => convexHull ℝ ((t : Finset E) : Set E))
    (fun t => isPolyhedron_convexHull_of_affineIndependent _ (L.indep t.2))
    fun t => (L.convexHull_subset_space t.2).trans hLK
  exact ⟨K', hK', hfin, restrict_isSubdivision L fun t ht => hQ' ⟨t, ht⟩⟩

theorem IsSubdivision.restrict {R : Geometry.SimplicialComplex ℝ E}
    (hR : IsSubdivision R K) (L : Geometry.SimplicialComplex ℝ E) (hLK : L.faces ⊆ K.faces) :
    IsSubdivision (restrict R L.space) L :=
  restrict_isSubdivision L fun _ ht => hR.convexHull_eq_biUnion (hLK ht)

theorem exists_isSubdivision_subcomplexes_closedStars_subset_cover [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {J : Type*} [Finite J] (Q : J → Set E) (hQ : ∀ j, IsPolyhedron (Q j))
    (hQK : ∀ j, Q j ⊆ K.space) {ι : Type*} (U : ι → Set E)
    (hU : ∀ i, IsOpen (((↑) : K.space → E) ⁻¹' U i)) (hcover : K.space ⊆ ⋃ i, U i) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      (∀ j, (restrict R (Q j)).space = Q j) ∧
      ∀ s ∈ R.faces, ∃ i, (⋃ v ∈ s, closedStar R v) ⊆ U i := by
  obtain ⟨K₀, hK₀, hfinite₀, hQ₀⟩ := exists_isSubdivision_subcomplexes K Q hQ hQK
  have : Finite K₀.faces := hfinite₀.to_subtype
  have hU₀ : ∀ i, IsOpen (((↑) : K₀.space → E) ⁻¹' U i) := by
    rw [hK₀.space_eq]
    exact hU
  have hcover₀ : K₀.space ⊆ ⋃ i, U i := by rwa [hK₀.space_eq]
  obtain ⟨R, hR, hfinite, hstars⟩ :=
    exists_isSubdivision_closedStars_subset_cover K₀ U hU₀ hcover₀
  refine ⟨R, hR.trans hK₀, hfinite, fun j => ?_, hstars⟩
  have hsub := hR.restrict (restrict K₀ (Q j)) (restrict_faces_subset K₀ (Q j))
  rw [restrict_space_of_eq_biUnion K₀ (Q j) (hQ₀ j)] at hsub
  exact hsub.space_eq.trans (restrict_space_of_eq_biUnion K₀ (Q j) (hQ₀ j))

end Restrict

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Subcomplex

section Mod_PLPiece
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem IsPiecewiseAffineWithinAt.union {f : E → F} {s t : Set E} {x : E}
    (hs : IsPiecewiseAffineWithinAt f s x) (ht : IsPiecewiseAffineWithinAt f t x) :
    IsPiecewiseAffineWithinAt f (s ∪ t) x := by
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hs
  obtain ⟨κ, hκ, D, B, hD, hDx⟩ := ht
  have := hι
  have := hκ
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim C D, Sum.elim A B, ?_, ?_⟩
  · rintro (i | j)
    · exact ⟨(hC i).1, (hC i).2.1.trans subset_union_left, (hC i).2.2⟩
    · exact ⟨(hD j).1, (hD j).2.1.trans subset_union_right, (hD j).2.2⟩
  · rw [iUnion_sum, nhdsWithin_union, Filter.mem_sup]
    exact ⟨Filter.mem_of_superset hCx subset_union_left,
      Filter.mem_of_superset hDx subset_union_right⟩

theorem IsPiecewiseAffineOn.union_of_open [FiniteDimensional ℝ E] {f : E → F} {s t : Set E}
    (hs : IsPiecewiseAffineOn f s) (ht : IsPiecewiseAffineOn f t)
    (hs' : ∀ x ∈ s, x ∉ t → ∃ O, IsOpen O ∧ x ∈ O ∧ (s ∪ t) ∩ O ⊆ s)
    (ht' : ∀ x ∈ t, x ∉ s → ∃ O, IsOpen O ∧ x ∈ O ∧ (s ∪ t) ∩ O ⊆ t) :
    IsPiecewiseAffineOn f (s ∪ t) := by
  intro x hx
  by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t
  · exact (hs x hxs).union (ht x hxt)
  · obtain ⟨O, hO, hxO, hsub⟩ := hs' x hxs hxt
    have h := (hs x hxs).inter_of_mem_nhds (hO.mem_nhds hxO)
    have heq : s ∩ O = (s ∪ t) ∩ O :=
      Subset.antisymm (inter_subset_inter_left _ subset_union_left) fun y hy => ⟨hsub hy, hy.2⟩
    rw [heq] at h
    exact h.of_inter_of_mem_nhds (hO.mem_nhds hxO)
  · obtain ⟨O, hO, hxO, hsub⟩ := ht' x hxt hxs
    have h := (ht x hxt).inter_of_mem_nhds (hO.mem_nhds hxO)
    have heq : t ∩ O = (s ∪ t) ∩ O :=
      Subset.antisymm (inter_subset_inter_left _ subset_union_right) fun y hy => ⟨hsub hy, hy.2⟩
    rw [heq] at h
    exact h.of_inter_of_mem_nhds (hO.mem_nhds hxO)
  · exact absurd hx (by simp [hxs, hxt])

theorem IsPiecewiseAffineOn.union_of_isClosed [FiniteDimensional ℝ E] {f : E → F} {s t : Set E}
    (hs : IsPiecewiseAffineOn f s) (ht : IsPiecewiseAffineOn f t) (hsc : IsClosed s)
    (htc : IsClosed t) : IsPiecewiseAffineOn f (s ∪ t) := by
  refine hs.union_of_open ht (fun x _ hxt => ⟨tᶜ, htc.isOpen_compl, hxt, ?_⟩)
    fun x _ hxs => ⟨sᶜ, hsc.isOpen_compl, hxs, ?_⟩
  · rintro y ⟨hy | hy, hyt⟩
    · exact hy
    · exact absurd hy hyt
  · rintro y ⟨hy | hy, hys⟩
    · exact absurd hy hys
    · exact hy

theorem IsPLHomeomorphOn.union [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → F} {P Q : Set E} {R S : Set F}
    (hf : IsPLHomeomorphOn f P R) (hg : IsPLHomeomorphOn f Q S)
    (hP : IsPolyhedron P) (hQ : IsPolyhedron Q) (hmeet : f '' (P ∩ Q) = R ∩ S) :
    IsPLHomeomorphOn f (P ∪ Q) (R ∪ S) := by
  have hcross : ∀ x ∈ P, ∀ y ∈ Q, f x = f y → x = y := by
    intro x hx y hy hxy
    have hfy : f y ∈ R ∩ S := ⟨hxy ▸ hf.bijOn.mapsTo hx, hg.bijOn.mapsTo hy⟩
    obtain ⟨z, hz, hfz⟩ := hmeet.symm.subset hfy
    exact (hf.bijOn.injOn hx hz.1 (hxy.trans hfz.symm)).trans
      (hg.bijOn.injOn hz.2 hy hfz)
  have hinj : InjOn f (P ∪ Q) := by
    intro x hx y hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hf.bijOn.injOn hx hy hxy
    · exact hcross x hx y hy hxy
    · exact (hcross y hy x hx hxy.symm).symm
    · exact hg.bijOn.injOn hx hy hxy
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn (hP.union hQ)
    (hf.isPiecewiseAffineOn.union_of_isClosed hg.isPiecewiseAffineOn hP.isClosed hQ.isClosed)
    (hf.bijOn.union hg.bijOn hinj)

open Classical in
theorem IsPLHomeomorphOn.piecewise [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f g : E → F} {P Q : Set E} {R S : Set F}
    (hf : IsPLHomeomorphOn f P R) (hg : IsPLHomeomorphOn g Q S)
    (hP : IsPolyhedron P) (hQ : IsPolyhedron Q) (hfg : EqOn f g (P ∩ Q))
    (hmeet : f '' (P ∩ Q) = R ∩ S) :
    IsPLHomeomorphOn (P.piecewise f g) (P ∪ Q) (R ∪ S) := by
  have hleft : EqOn (P.piecewise f g) f P := P.piecewise_eqOn f g
  have hright : EqOn (P.piecewise f g) g Q := by
    intro x hx
    by_cases hxP : x ∈ P
    · rw [P.piecewise_eq_of_mem f g hxP, hfg ⟨hxP, hx⟩]
    · exact P.piecewise_eq_of_notMem f g hxP
  exact (hf.congr hleft).union (hg.congr hright) hP hQ
    (((hleft.mono inter_subset_left).image_eq).trans hmeet)

theorem IsPiecewiseAffineWithinAt.inter_preimage_of_isHPolytope [FiniteDimensional ℝ E]
    {f : E → F} {s : Set E} {x : E} (hf : IsPiecewiseAffineWithinAt f s x) {C : Set F}
    (hC : IsHPolytope C) : IsPiecewiseAffineWithinAt f (s ∩ f ⁻¹' C) x := by
  obtain ⟨ι, hι, Cs, A, hCA, hnhds⟩ := hf
  have := hι
  refine ⟨ι, inferInstance, fun i => Cs i ∩ A i ⁻¹' C, A, fun i =>
    ⟨(hCA i).1.inter_preimage hC _, ?_, (hCA i).2.2.mono inter_subset_left⟩, ?_⟩
  · rintro y ⟨hy, hyA⟩
    refine ⟨(hCA i).2.1 hy, ?_⟩
    rw [mem_preimage, (hCA i).2.2 hy]
    exact hyA
  · have heq : (⋃ i, Cs i ∩ A i ⁻¹' C) = (⋃ i, Cs i) ∩ f ⁻¹' C := by
      ext y
      simp only [mem_iUnion, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨i, hy, hyA⟩
        refine ⟨⟨i, hy⟩, ?_⟩
        rw [(hCA i).2.2 hy]
        exact hyA
      · rintro ⟨⟨i, hy⟩, hyf⟩
        refine ⟨i, hy, ?_⟩
        rw [← (hCA i).2.2 hy]
        exact hyf
    rw [heq]
    exact Filter.inter_mem (nhdsWithin_mono x inter_subset_left hnhds)
      (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_right)

theorem IsPiecewiseAffineOn.inter_preimage_of_isHPolytope [FiniteDimensional ℝ E] {f : E → F}
    {s : Set E} (hf : IsPiecewiseAffineOn f s) {C : Set F} (hC : IsHPolytope C) :
    IsPiecewiseAffineOn f (s ∩ f ⁻¹' C) :=
  fun x hx => (hf x hx.1).inter_preimage_of_isHPolytope hC

theorem IsPiecewiseAffineWithinAt.inter_of_isHPolytope {f : E → F}
    {s : Set E} {x : E} (hf : IsPiecewiseAffineWithinAt f s x) {C : Set E} (hC : IsHPolytope C) :
    IsPiecewiseAffineWithinAt f (s ∩ C) x := by
  obtain ⟨ι, hι, Cs, A, hCA, hnhds⟩ := hf
  have := hι
  refine ⟨ι, inferInstance, fun i => Cs i ∩ C, A, fun i => ⟨(hCA i).1.inter hC,
    inter_subset_inter_left _ (hCA i).2.1, (hCA i).2.2.mono inter_subset_left⟩, ?_⟩
  rw [← iUnion_inter]
  exact Filter.inter_mem (nhdsWithin_mono x inter_subset_left hnhds)
    (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_right)

theorem IsPiecewiseAffineOn.inter_of_isHPolytope {f : E → F} {s : Set E}
    (hf : IsPiecewiseAffineOn f s) {C : Set E} (hC : IsHPolytope C) :
    IsPiecewiseAffineOn f (s ∩ C) :=
  fun x hx => (hf x hx.1).inter_of_isHPolytope hC

theorem isPolyhedron_inter_preimage_of_isCompact [FiniteDimensional ℝ E] {f : E → F} {S : Set E}
    (hf : IsPiecewiseAffineOn f S) {C : Set F} (hC : IsHPolytope C)
    (hcomp : IsCompact (S ∩ f ⁻¹' C)) : IsPolyhedron (S ∩ f ⁻¹' C) := by
  classical
  choose! ι hι Cs A hCA hnhds using hf
  choose! u hu using fun x (hx : x ∈ S) => mem_nhdsWithin.mp (hnhds x hx)
  obtain ⟨t, ht, hcover⟩ := hcomp.elim_nhds_subcover u
    fun x hx => (hu x hx.1).1.mem_nhds (hu x hx.1).2.1
  have hfin : ∀ x : t, Finite (ι x) := fun x => hι x (ht x x.2).1
  have heq : S ∩ f ⁻¹' C = ⋃ p : (Σ x : t, ι x), Cs p.1 p.2 ∩ A p.1 p.2 ⁻¹' C := by
    apply Subset.antisymm
    · rintro y ⟨hyS, hyC⟩
      obtain ⟨x, hxt, hyu⟩ := mem_iUnion₂.mp (hcover ⟨hyS, hyC⟩)
      obtain ⟨i, hyi⟩ := mem_iUnion.mp ((hu x (ht x hxt).1).2.2 ⟨hyu, hyS⟩)
      refine mem_iUnion.mpr ⟨⟨⟨x, hxt⟩, i⟩, hyi, ?_⟩
      rw [mem_preimage, ← (hCA x (ht x hxt).1 i).2.2 hyi]
      exact hyC
    · refine iUnion_subset fun p => ?_
      rintro y ⟨hyC, hyA⟩
      refine ⟨(hCA p.1 (ht p.1 p.1.2).1 p.2).2.1 hyC, ?_⟩
      rw [mem_preimage, (hCA p.1 (ht p.1 p.1.2).1 p.2).2.2 hyC]
      exact hyA
  rw [heq]
  exact IsPolyhedron.iUnion fun p =>
    ((hCA p.1 (ht p.1 p.1.2).1 p.2).1.inter_preimage hC _).isPolyhedron


structure PLPieceIn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (X : Type u)
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (Y : Set X) where
  complex : Geometry.SimplicialComplex ℝ E
  finite_faces : complex.faces.Finite
  map : E → X
  bijOn : BijOn map complex.space Y
  continuousOn : ContinuousOn map complex.space
  isPiecewiseAffineOn_chart : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) X,
    IsPiecewiseAffineOn (e ∘ map) (complex.space ∩ map ⁻¹' e.source)
  isPiecewiseAffineOn_chart_symm : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) X,
    IsPiecewiseAffineOn (Function.invFunOn map complex.space ∘ e.symm)
      (e.target ∩ e.symm ⁻¹' Y)

structure PLPiece (n : ℕ) (X : Type u) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (Y : Set X) where
  ambientDim : ℕ
  piece : PLPieceIn (EuclideanSpace ℝ (Fin ambientDim)) n X Y

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

def PLPiece.toPLTriangulation (T : PLPiece n X univ) : PLTriangulation n X where
  ambientDim := T.ambientDim
  complex := T.piece.complex
  finite_faces := T.piece.finite_faces.to_subtype
  map := T.piece.map
  bijOn := T.piece.bijOn
  continuousOn := T.piece.continuousOn
  isPiecewiseAffineOn_chart := T.piece.isPiecewiseAffineOn_chart
  isPiecewiseAffineOn_chart_symm := fun e he => by
    have := T.piece.isPiecewiseAffineOn_chart_symm e he
    rwa [preimage_univ, inter_univ] at this

def PLPieceIn.subdivide {Y : Set X} (T : PLPieceIn E n X Y)
    (K' : Geometry.SimplicialComplex ℝ E) (h : IsSubdivision K' T.complex)
    (hfin : K'.faces.Finite) : PLPieceIn E n X Y where
  complex := K'
  finite_faces := hfin
  map := T.map
  bijOn := by
    rw [h.space_eq]
    exact T.bijOn
  continuousOn := by
    rw [h.space_eq]
    exact T.continuousOn
  isPiecewiseAffineOn_chart := fun e he => by
    rw [h.space_eq]
    exact T.isPiecewiseAffineOn_chart e he
  isPiecewiseAffineOn_chart_symm := fun e he => by
    rw [h.space_eq]
    exact T.isPiecewiseAffineOn_chart_symm e he

theorem space_bot : (⊥ : Geometry.SimplicialComplex ℝ E).space = ∅ := by
  ext x
  simp only [Geometry.SimplicialComplex.space, mem_iUnion, mem_empty_iff_false, iff_false,
    not_exists]
  intro s hs
  exact absurd hs (Set.notMem_empty s)

noncomputable def PLPieceIn.empty (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nonempty X]
    :
    PLPieceIn E n X ∅ where
  complex := ⊥
  finite_faces := Set.finite_empty
  map := fun _ => Classical.arbitrary X
  bijOn := by
    rw [space_bot]
    exact ⟨fun x hx => absurd hx (Set.notMem_empty x), fun x hx => absurd hx (Set.notMem_empty x),
      fun y hy => absurd hy (Set.notMem_empty y)⟩
  continuousOn := by
    rw [space_bot]
    exact continuousOn_empty _
  isPiecewiseAffineOn_chart := fun e _ => by
    rw [space_bot, empty_inter]
    exact fun x hx => absurd hx (Set.notMem_empty x)
  isPiecewiseAffineOn_chart_symm := fun e _ => by
    rw [preimage_empty, inter_empty]
    exact fun x hx => absurd hx (Set.notMem_empty x)

theorem PLPieceIn.isCompact [FiniteDimensional ℝ E] {Y : Set X} (T : PLPieceIn E n X Y) :
    IsCompact Y := by
  rw [← T.bijOn.image_eq]
  have := T.finite_faces.to_subtype
  exact (PiecewiseLinear.isPolyhedron_space T.complex).isCompact.image_of_continuousOn
    T.continuousOn

theorem PLPieceIn.isPolyhedron_space [FiniteDimensional ℝ E] {Y : Set X}
    (T : PLPieceIn E n X Y) : IsPolyhedron T.complex.space := by
  have := T.finite_faces.to_subtype
  exact PiecewiseLinear.isPolyhedron_space T.complex

theorem PLPieceIn.exists_transport [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [DecidableEq F] {Y : Set X} (T : PLPieceIn E n X Y) (L : E ≃ₗ[ℝ] F) :
    ∃ T' : PLPieceIn F n X Y, T'.complex.faces = simplicialImageFaces T.complex L ∧
      ∀ x ∈ T.complex.space, T'.map (L x) = T.map x := by
  classical
  have := T.finite_faces.to_subtype
  have hind : ∀ s ∈ T.complex.faces,
      AffineIndependent ℝ ((↑) : {u // u ∈ s.image L} → F) := fun _ hs =>
    affineIndependent_image_of_injOn_convexHull (L : E →ₗ[ℝ] F).toAffineMap (T.complex.indep hs)
      L.injective.injOn
  have hmap : EqOn (simplicialMap T.complex L) L T.complex.space :=
    simplicialMap_eq_of_forall_affineOn T.complex L fun _ _ =>
      ⟨(L : E →ₗ[ℝ] F).toAffineMap, fun _ _ => rfl⟩
  have hinj : InjOn (simplicialMap T.complex L) T.complex.space := fun x hx y hy hxy =>
    L.injective ((hmap hx).symm.trans (hxy.trans (hmap hy)))
  let K' := simplicialImage T.complex L hind hinj
  have hfin' : K'.faces.Finite := simplicialImage_faces_finite T.complex L hind hinj
  have hpl : IsPLHomeomorphOn L T.complex.space K'.space :=
    (isPLHomeomorphOn_simplicialImage T.complex L hind hinj).congr hmap.symm
  set Linv := Function.invFunOn (⇑L) T.complex.space with hLinv
  have hinvpl : IsPiecewiseAffineOn Linv K'.space := hpl.symm.isPiecewiseAffineOn
  have hinvbij : BijOn Linv K'.space T.complex.space := hpl.symm.bijOn
  have hinv_mem : ∀ z ∈ K'.space, Linv z ∈ T.complex.space := fun z hz => hinvbij.mapsTo hz
  refine ⟨⟨K', hfin', T.map ∘ Linv, T.bijOn.comp hinvbij,
    T.continuousOn.comp hinvpl.continuousOn hinvbij.mapsTo, fun e he => ?_, fun e he => ?_⟩, rfl,
        ?_⟩
  · have h := (T.isPiecewiseAffineOn_chart e he).comp hinvpl
    have heq : K'.space ∩ Linv ⁻¹' (T.complex.space ∩ T.map ⁻¹' e.source) =
        K'.space ∩ (T.map ∘ Linv) ⁻¹' e.source := by
      ext z
      constructor
      · rintro ⟨hz, -, hz'⟩
        exact ⟨hz, hz'⟩
      · rintro ⟨hz, hz'⟩
        exact ⟨hz, hinv_mem z hz, hz'⟩
    rw [heq] at h
    exact h.congr fun _ _ => rfl
  · have h := hpl.isPiecewiseAffineOn.comp (T.isPiecewiseAffineOn_chart_symm e he)
    have hsub : e.target ∩ e.symm ⁻¹' Y ⊆
        (Function.invFunOn T.map T.complex.space ∘ e.symm) ⁻¹' T.complex.space := fun y hy =>
      T.bijOn.surjOn.mapsTo_invFunOn hy.2
    rw [inter_eq_left.mpr hsub] at h
    refine h.congr fun y hy => ?_
    have hbij : BijOn (T.map ∘ Linv) K'.space Y := T.bijOn.comp hinvbij
    have h1 : Function.invFunOn (T.map ∘ Linv) K'.space (e.symm y) ∈ K'.space :=
      hbij.surjOn.mapsTo_invFunOn hy.2
    have h2 : (T.map ∘ Linv) (Function.invFunOn (T.map ∘ Linv) K'.space (e.symm y)) = e.symm y :=
      hbij.invOn_invFunOn.2 hy.2
    have h3 : Function.invFunOn T.map T.complex.space (e.symm y) ∈ T.complex.space :=
      T.bijOn.surjOn.mapsTo_invFunOn hy.2
    have h4 : T.map (Function.invFunOn T.map T.complex.space (e.symm y)) = e.symm y :=
      T.bijOn.invOn_invFunOn.2 hy.2
    have h5 : Linv (Function.invFunOn (T.map ∘ Linv) K'.space (e.symm y)) =
        Function.invFunOn T.map T.complex.space (e.symm y) :=
      T.bijOn.injOn (hinv_mem _ h1) h3 (h2.trans h4.symm)
    have h6 : L (Linv (Function.invFunOn (T.map ∘ Linv) K'.space (e.symm y))) =
        Function.invFunOn (T.map ∘ Linv) K'.space (e.symm y) := hpl.bijOn.invOn_invFunOn.2 h1
    change Function.invFunOn (T.map ∘ Linv) K'.space (e.symm y) =
      L (Function.invFunOn T.map T.complex.space (e.symm y))
    rw [← h5, h6]
  · intro x hx
    exact congrArg T.map (hpl.bijOn.invOn_invFunOn.1 hx)

theorem PLPieceIn.transport [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {Y : Set X}
    (T : PLPieceIn E n X Y) (L : E ≃ₗ[ℝ] F) : Nonempty (PLPieceIn F n X Y) := by
  classical
  obtain ⟨T', -, -⟩ := T.exists_transport L
  exact ⟨T'⟩

theorem PLPieceIn.exists_pLPiece [FiniteDimensional ℝ E] {Y : Set X} (T : PLPieceIn E n X Y) :
    Nonempty (PLPiece n X Y) := by
  let L : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm
  obtain ⟨T'⟩ := T.transport L
  exact ⟨⟨_, T'⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_PLPiece

section Snip_ConeBase
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section Insert

variable [DecidableEq E]

theorem affineIndependent_insert_iff {p : E} {τ : Finset E} (hpτ : p ∉ τ)
    (hτ : AffineIndependent ℝ ((↑) : τ → E)) :
    AffineIndependent ℝ ((↑) : {x // x ∈ (insert p τ : Finset E)} → E) ↔
      ¬ ∃ c : E → ℝ, ∑ v ∈ τ, c v = 1 ∧ ∑ v ∈ τ, c v • v = p := by
  constructor
  · rintro h ⟨c, hc₁, hcp⟩
    let e : E → ℝ := fun u => if u = p then 1 else -c u
    have he : ∀ u ∈ τ, e u = -c u := fun u hu => by
      simp only [e, if_neg (ne_of_mem_of_not_mem hu hpτ)]
    have h₀ : ∑ u ∈ insert p τ, e u = 0 := by
      rw [Finset.sum_insert hpτ, Finset.sum_congr rfl he, Finset.sum_neg_distrib, hc₁]
      simp [e]
    have h₁ : ∑ u ∈ insert p τ, e u • u = 0 := by
      rw [Finset.sum_insert hpτ, Finset.sum_congr rfl fun u hu => by rw [he u hu]]
      simp only [e, if_true, one_smul, neg_smul, Finset.sum_neg_distrib, hcp, add_neg_cancel]
    have := eq_zero_of_sum_eq_zero_of_affineIndependent h h₀ h₁ p (Finset.mem_insert_self p τ)
    simp [e] at this
  · intro hnot
    refine affineIndependent_of_forall_eq_zero fun a ha₀ ha₁ => ?_
    rw [Finset.sum_insert hpτ] at ha₀ ha₁
    by_cases hap : a p = 0
    · rw [hap, zero_add] at ha₀
      rw [hap, zero_smul, zero_add] at ha₁
      have := eq_zero_of_sum_eq_zero_of_affineIndependent hτ ha₀ ha₁
      intro u hu
      rcases Finset.mem_insert.mp hu with h | h
      · rw [h]
        exact hap
      · exact this u h
    · exfalso
      refine hnot ⟨fun v => -(a p)⁻¹ * a v, ?_, ?_⟩
      · rw [← Finset.mul_sum]
        have : ∑ v ∈ τ, a v = -a p := by linarith
        rw [this, neg_mul, mul_neg, neg_neg, inv_mul_cancel₀ hap]
      · simp_rw [mul_smul]
        rw [← Finset.smul_sum, eq_neg_of_add_eq_zero_right ha₁, neg_smul, smul_neg, neg_neg,
          smul_smul, inv_mul_cancel₀ hap, one_smul]

end Insert
end DifferentialGeometry.Topology.PiecewiseLinear
end Snip_ConeBase

section Snip_UnionComplex
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section UnionComplex

variable (K₁ K₂ : Geometry.SimplicialComplex ℝ E)
  (h : ∀ s ∈ K₁.faces, ∀ t ∈ K₂.faces,
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆ convexHull ℝ ((s : Set E) ∩ (t : Set E)))

def unionComplex : Geometry.SimplicialComplex ℝ E where
  faces := K₁.faces ∪ K₂.faces
  isRelLowerSet_faces := K₁.isRelLowerSet_faces.union K₂.isRelLowerSet_faces
  indep := by
    rintro s (hs | hs)
    · exact K₁.indep hs
    · exact K₂.indep hs
  inter_subset_convexHull := by
    rintro s t (hs | hs) (ht | ht)
    · exact K₁.inter_subset_convexHull hs ht
    · exact h s hs t ht
    · rw [Set.inter_comm (convexHull ℝ (s : Set E)), Set.inter_comm (s : Set E)]
      exact h t ht s hs
    · exact K₂.inter_subset_convexHull hs ht

theorem mem_unionComplex_faces_iff {t : Finset E} :
    t ∈ (unionComplex K₁ K₂ h).faces ↔ t ∈ K₁.faces ∨ t ∈ K₂.faces := Iff.rfl

theorem unionComplex_faces_finite (h₁ : K₁.faces.Finite) (h₂ : K₂.faces.Finite) :
    (unionComplex K₁ K₂ h).faces.Finite := h₁.union h₂

theorem unionComplex_space : (unionComplex K₁ K₂ h).space = K₁.space ∪ K₂.space := by
  ext x
  simp only [Geometry.SimplicialComplex.mem_space_iff, mem_unionComplex_faces_iff, Set.mem_union]
  constructor
  · rintro ⟨s, hs | hs, hxs⟩
    · exact Or.inl ⟨s, hs, hxs⟩
    · exact Or.inr ⟨s, hs, hxs⟩
  · rintro (⟨s, hs, hxs⟩ | ⟨s, hs, hxs⟩)
    · exact ⟨s, Or.inl hs, hxs⟩
    · exact ⟨s, Or.inr hs, hxs⟩

end UnionComplex
end DifferentialGeometry.Topology.PiecewiseLinear
end Snip_UnionComplex

section Mod_RelativeDerived
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section RelFace

variable (K L L' : Geometry.SimplicialComplex ℝ E) (c : Finset E → E)

structure IsRelFace (τ : Finset E) (d : Finset (Finset E)) : Prop where
  base : τ = ∅ ∨ τ ∈ L'.faces
  flag : IsFlag K d
  notMem : ∀ s ∈ d, s ∉ L.faces
  subset : ∀ s ∈ d, (τ : Set E) ⊆ convexHull ℝ (s : Set E)
  nonempty : τ.Nonempty ∨ d.Nonempty

variable {K L L' c}

theorem IsRelFace.mono {τ : Finset E} {d : Finset (Finset E)} (h : IsRelFace K L L' τ d)
    {τ' : Finset E} {d' : Finset (Finset E)} (hτ' : τ' ⊆ τ) (hd' : d' ⊆ d)
    (hne : τ'.Nonempty ∨ d'.Nonempty) : IsRelFace K L L' τ' d' where
  base := by
    rcases τ'.eq_empty_or_nonempty with h0 | h0
    · exact Or.inl h0
    · rcases h.base with hτ | hτ
      · exact absurd (hτ' h0.choose_spec) (by simp [hτ])
      · exact Or.inr (L'.down_closed hτ hτ' h0)
  flag := h.flag.mono hd'
  notMem := fun s hs => h.notMem s (hd' hs)
  subset := fun s hs => (Finset.coe_subset.mpr hτ').trans (h.subset s (hd' hs))
  nonempty := hne

theorem IsRelFace.subset_faces {τ : Finset E} {d : Finset (Finset E)}
    (h : IsRelFace K L L' τ d) : ∀ s ∈ d, s ∈ K.faces := fun _ hs => h.flag.mem_faces hs

theorem IsRelFace.convexHull_subset_of_mem {τ : Finset E} {d : Finset (Finset E)}
    (h : IsRelFace K L L' τ d) {s : Finset E} (hs : s ∈ d) :
    convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (s : Set E) :=
  convexHull_min (h.subset s hs) (convex_convexHull ℝ _)

variable (hL : L.faces ⊆ K.faces) (hL' : IsSubdivision L' L)
  (hc : ∀ s ∈ K.faces, c s ∈ openSimplex s)

include hL

theorem notMem_space_of_notMem_faces {s : Finset E} (hs : s ∈ K.faces) (hsL : s ∉ L.faces) {x : E}
    (hx : x ∈ openSimplex s) : x ∉ L.space := by
  intro hxL
  obtain ⟨t, ht, hxt⟩ := L.mem_space_iff.mp hxL
  exact hsL (L.down_closed ht (face_subset_of_mem_openSimplex_of_mem_convexHull K hs (hL ht) hx hxt)
    (K.nonempty_of_mem_faces hs))

include hc

theorem c_notMem_space {s : Finset E} (hs : s ∈ K.faces) (hsL : s ∉ L.faces) : c s ∉ L.space :=
  notMem_space_of_notMem_faces hL hs hsL (hc s hs)

include hL'

variable [DecidableEq E]

theorem IsRelFace.disjoint {τ : Finset E} {d : Finset (Finset E)} (h : IsRelFace K L L' τ d) :
    Disjoint τ (d.image c) := by
  rw [Finset.disjoint_left]
  intro v hvτ hvd
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hvd
  have hτ : τ ∈ L'.faces := by
    rcases h.base with h0 | h0
    · exact absurd (h0 ▸ hvτ) (Finset.notMem_empty _)
    · exact h0
  have hvL : c s ∈ L.space := hL'.space_eq ▸
    L'.convexHull_subset_space hτ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hvτ))
  exact c_notMem_space hL hc (h.subset_faces s hs) (h.notMem s hs) hvL

theorem IsRelFace.exists_vertex_avoiding {τ : Finset E} {d : Finset (Finset E)}
    (h : IsRelFace K L L' τ d) {u : Finset E} (hu : u ∈ d) (htop : ∀ s ∈ d, s ⊆ u) :
    ∃ v ∈ u, (∀ w ∈ τ, weights u w v = 0) ∧ ∀ s ∈ d.erase u, weights u (c s) v = 0 := by
  classical
  have huK : u ∈ K.faces := h.subset_faces u hu
  by_cases hrest : (d.erase u).Nonempty
  · obtain ⟨u', hu', htop'⟩ := (h.flag.mono (Finset.erase_subset u d)).exists_top hrest
    have hu'u : u' ⊂ u := Finset.ssubset_iff_subset_ne.mpr
      ⟨htop u' (Finset.mem_of_mem_erase hu'), Finset.ne_of_mem_erase hu'⟩
    obtain ⟨v, hvu, hvu'⟩ := Finset.exists_of_ssubset hu'u
    refine ⟨v, hvu, fun w hw => ?_, fun s hs => ?_⟩
    · exact weights_eq_zero_of_subset_of_notMem (K.indep huK) hu'u.subset
        (h.subset u' (Finset.mem_of_mem_erase hu') (Finset.mem_coe.mpr hw)) hvu hvu'
    · exact weights_eq_zero_of_subset_of_notMem (K.indep huK) hu'u.subset
        (convexHull_mono (Finset.coe_subset.mpr (htop' s hs))
          (openSimplex_subset_convexHull _ (hc s (h.subset_faces s (Finset.mem_of_mem_erase hs)))))
        hvu hvu'
  · rw [Finset.not_nonempty_iff_eq_empty] at hrest
    rcases τ.eq_empty_or_nonempty with hτ | hτ
    · obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces huK
      refine ⟨v, hv, fun w hw => absurd (hτ ▸ hw) (Finset.notMem_empty w), fun s hs => ?_⟩
      rw [hrest] at hs
      exact absurd hs (Finset.notMem_empty s)
    · have hτ' : τ ∈ L'.faces := by
        rcases h.base with h0 | h0
        · exact absurd hτ (by rw [h0]; exact Finset.not_nonempty_empty)
        · exact h0
      obtain ⟨t, ht, hτt⟩ := hL'.exists_face_subset hτ'
      have hτu : convexHull ℝ (τ : Set E) ⊆ convexHull ℝ ((t ∩ u : Finset E) : Set E) := by
        rw [Finset.coe_inter]
        exact fun x hx => K.inter_subset_convexHull (hL ht) huK ⟨hτt hx, h.convexHull_subset_of_mem
            hu hx⟩
      have htu : t ∩ u ⊂ u := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun heq => ?_⟩
        have hut : u ⊆ t := by
          intro v hv
          have : v ∈ t ∩ u := by
            rw [heq]
            exact hv
          exact (Finset.mem_inter.mp this).1
        exact h.notMem u hu (L.down_closed ht hut (K.nonempty_of_mem_faces huK))
      obtain ⟨v, hvu, hvtu⟩ := Finset.exists_of_ssubset htu
      refine ⟨v, hvu, fun w hw => ?_, fun s hs => ?_⟩
      · exact weights_eq_zero_of_subset_of_notMem (K.indep huK) htu.subset
          (hτu (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw))) hvu hvtu
      · rw [hrest] at hs
        exact absurd hs (Finset.notMem_empty s)

omit hL hL' in
theorem IsRelFace.points_subset {τ : Finset E} {d : Finset (Finset E)} (h : IsRelFace K L L' τ d)
    {u : Finset E} (hu : u ∈ d) (htop : ∀ s ∈ d, s ⊆ u) :
    ((τ ∪ d.image c : Finset E) : Set E) ⊆ convexHull ℝ (u : Set E) := by
  intro x hx
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx | hx
  · exact h.subset u hu (Finset.mem_coe.mpr hx)
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    exact convexHull_mono (Finset.coe_subset.mpr (htop s hs))
      (openSimplex_subset_convexHull _ (hc s (h.subset_faces s hs)))

omit hL hL' in
theorem IsRelFace.mem_openSimplex_top {τ : Finset E} {d : Finset (Finset E)}
    (h : IsRelFace K L L' τ d) {u : Finset E} (hu : u ∈ d) (htop : ∀ s ∈ d, s ⊆ u) {x : E}
    (hx : x ∈ openSimplex (τ ∪ d.image c)) : x ∈ openSimplex u := by
  obtain ⟨l, hl₀, hl₁, hlx⟩ := hx
  have huK := h.subset_faces u hu
  have hpts := h.points_subset hc hu htop
  have hxu : x ∈ convexHull ℝ (u : Set E) := by
    rw [← hlx]
    exact (convex_convexHull ℝ _).sum_mem (fun w hw => (hl₀ w hw).le) hl₁
      fun w hw => hpts (Finset.mem_coe.mpr hw)
  rw [mem_openSimplex_self_iff (K.indep huK) hxu]
  intro v hv
  have hw := weights_sum_smul (K.indep huK) (τ ∪ d.image c) (p := fun w => w)
    (fun w hw => hpts (Finset.mem_coe.mpr hw)) (fun w hw => (hl₀ w hw).le) hl₁ v hv
  rw [hlx] at hw
  rw [hw]
  have hcu : c u ∈ τ ∪ d.image c := Finset.mem_union_right _ (Finset.mem_image_of_mem c hu)
  refine Finset.sum_pos' (fun w hw => mul_nonneg (hl₀ w hw).le
    (weights_nonneg (hpts (Finset.mem_coe.mpr hw)) hv)) ⟨c u, hcu, mul_pos (hl₀ _ hcu) ?_⟩
  exact (mem_openSimplex_self_iff (K.indep huK) (openSimplex_subset_convexHull _ (hc u huK))).mp
    (hc u huK) v hv

omit hL hL' in
theorem IsRelFace.weights_top_eq {τ : Finset E} {d : Finset (Finset E)} (h : IsRelFace K L L' τ d)
    {u : Finset E} (hu : u ∈ d) (htop : ∀ s ∈ d, s ⊆ u) {l : E → ℝ}
    (hl₀ : ∀ w ∈ τ ∪ d.image c, 0 ≤ l w) (hl₁ : ∑ w ∈ τ ∪ d.image c, l w = 1) {v : E} (hv : v ∈ u)
    (hτ : ∀ w ∈ τ, weights u w v = 0) (hd : ∀ s ∈ d.erase u, weights u (c s) v = 0) :
    weights u (∑ w ∈ τ ∪ d.image c, l w • w) v = l (c u) * weights u (c u) v := by
  have huK := h.subset_faces u hu
  have hpts := h.points_subset hc hu htop
  rw [weights_sum_smul (K.indep huK) (τ ∪ d.image c) (p := fun w => w)
    (fun w hw => hpts (Finset.mem_coe.mpr hw)) hl₀ hl₁ v hv]
  refine Finset.sum_eq_single (c u) (fun w hw hne => ?_)
    fun hcu => absurd (Finset.mem_union_right _ (Finset.mem_image_of_mem c hu)) hcu
  rcases Finset.mem_union.mp hw with hw | hw
  · rw [hτ w hw, mul_zero]
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
    have hsu : s ≠ u := fun hsu => hne (by rw [hsu])
    rw [hd s (Finset.mem_erase.mpr ⟨hsu, hs⟩), mul_zero]

theorem IsRelFace.top_coeff_le {τ τ' : Finset E} {d d' : Finset (Finset E)}
    (h : IsRelFace K L L' τ d) (h' : IsRelFace K L L' τ' d') {u : Finset E} (hu : u ∈ d)
    (htop : ∀ s ∈ d, s ⊆ u) (hu' : u ∈ d') (htop' : ∀ s ∈ d', s ⊆ u) {l l' : E → ℝ}
    (hl₀ : ∀ w ∈ τ ∪ d.image c, 0 < l w) (hl₁ : ∑ w ∈ τ ∪ d.image c, l w = 1)
    (hl'₀ : ∀ w ∈ τ' ∪ d'.image c, 0 < l' w) (hl'₁ : ∑ w ∈ τ' ∪ d'.image c, l' w = 1)
    (heq : ∑ w ∈ τ ∪ d.image c, l w • w = ∑ w ∈ τ' ∪ d'.image c, l' w • w) :
    l' (c u) ≤ l (c u) := by
  have huK := h.subset_faces u hu
  obtain ⟨v, hv, hτv, hdv⟩ := h.exists_vertex_avoiding hL hL' hc hu htop
  have hleft := h.weights_top_eq hc hu htop (fun w hw => (hl₀ w hw).le) hl₁ hv hτv hdv
  have hpts' := h'.points_subset hc hu' htop'
  have hright : l' (c u) * weights u (c u) v ≤
      weights u (∑ w ∈ τ' ∪ d'.image c, l' w • w) v := by
    rw [weights_sum_smul (K.indep huK) (τ' ∪ d'.image c) (p := fun w => w)
      (fun w hw => hpts' (Finset.mem_coe.mpr hw)) (fun w hw => (hl'₀ w hw).le) hl'₁ v hv]
    exact Finset.single_le_sum (fun w hw => mul_nonneg (hl'₀ w hw).le
      (weights_nonneg (hpts' (Finset.mem_coe.mpr hw)) hv))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem c hu'))
  have hpos : 0 < weights u (c u) v :=
    (mem_openSimplex_self_iff (K.indep huK) (openSimplex_subset_convexHull _ (hc u huK))).mp
      (hc u huK) v hv
  rw [← heq, hleft] at hright
  exact le_of_mul_le_mul_right hright hpos

omit hL hL' in
theorem IsRelFace.erase_top_eq {τ : Finset E} {d : Finset (Finset E)} (h : IsRelFace K L L' τ d)
    {u : Finset E} (hu : u ∈ d) (hcu : c u ∉ τ) :
    (τ ∪ d.image c).erase (c u) = τ ∪ (d.erase u).image c := by
  ext y
  simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hne, hy | ⟨s, hs, rfl⟩⟩
    · exact Or.inl hy
    · exact Or.inr ⟨s, ⟨fun hsu => hne (by rw [hsu]), hs⟩, rfl⟩
  · rintro (hy | ⟨s, hs, rfl⟩)
    · exact ⟨fun hyc => hcu (hyc ▸ hy), Or.inl hy⟩
    · refine ⟨fun hcs => ?_, Or.inr ⟨s, hs.2, rfl⟩⟩
      exact hs.1 (injOn_faces_of_mem_openSimplex K hc (h.subset_faces s hs.2)
        (h.subset_faces u hu) hcs)

omit hL hL' hc in
theorem mem_openSimplex_erase_of_coeff_lt {S : Finset E} {l : E → ℝ} (hl₀ : ∀ w ∈ S, 0 < l w)
    (hl₁ : ∑ w ∈ S, l w = 1) {x : E} (hlx : ∑ w ∈ S, l w • w = x) {p : E} (hp : p ∈ S)
    (hlt : l p < 1) : (1 - l p)⁻¹ • (x - l p • p) ∈ openSimplex (S.erase p) := by
  have hne0 : 1 - l p ≠ 0 := (sub_pos.mpr hlt).ne'
  refine ⟨fun w => l w / (1 - l p),
    fun w hw => div_pos (hl₀ w (Finset.mem_of_mem_erase hw)) (sub_pos.mpr hlt), ?_, ?_⟩
  · simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_erase_eq_sub hp, hl₁, mul_inv_cancel₀ hne0]
  · simp_rw [div_eq_inv_mul, mul_smul]
    rw [← Finset.smul_sum, Finset.sum_erase_eq_sub hp, hlx]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] hL hL' hc in
theorem erase_nonempty_of_coeff_lt {S : Finset E} {l : E → ℝ}
    (hl₁ : ∑ w ∈ S, l w = 1) {p : E} (hp : p ∈ S) (hlt : l p < 1) : (S.erase p).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have h1 : ∑ w ∈ S, l w = l p := by
    rw [← Finset.add_sum_erase S _ hp, hemp, Finset.sum_empty, add_zero]
  rw [hl₁] at h1
  exact absurd h1.symm hlt.ne

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] hL hL' hc in
theorem eq_singleton_of_coeff_eq_one {S : Finset E} {l : E → ℝ} (hl₀ : ∀ w ∈ S, 0 < l w)
    (hl₁ : ∑ w ∈ S, l w = 1) {p : E} (hp : p ∈ S) (hone : l p = 1) : S = {p} := by
  classical
  have hzero : ∑ w ∈ S.erase p, l w = 0 := by
    have := Finset.add_sum_erase S l hp
    rw [hl₁, hone] at this
    linarith
  have hemp : S.erase p = ∅ := by
    by_contra hne
    have hpos : 0 < ∑ w ∈ S.erase p, l w :=
      Finset.sum_pos (fun w hw => hl₀ w (Finset.mem_of_mem_erase hw))
        (Finset.nonempty_iff_ne_empty.mpr hne)
    exact absurd hzero hpos.ne'
  ext w
  rw [Finset.mem_singleton]
  constructor
  · intro hw
    by_contra hne
    have : w ∈ S.erase p := Finset.mem_erase.mpr ⟨hne, hw⟩
    rw [hemp] at this
    exact absurd this (Finset.notMem_empty w)
  · intro hw
    exact hw ▸ hp

theorem IsRelFace.eq_of_mem_openSimplex_aux :
    ∀ (n : ℕ) {τ τ' : Finset E} {d d' : Finset (Finset E)}, d.card ≤ n →
      IsRelFace K L L' τ d → IsRelFace K L L' τ' d' → ∀ {x : E},
        x ∈ openSimplex (τ ∪ d.image c) → x ∈ openSimplex (τ' ∪ d'.image c) →
          τ = τ' ∧ d = d' := by
  intro n
  induction n with
  | zero =>
    intro τ τ' d d' hcard h h' x hx hx'
    have hd : d = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hd
    have hτ : τ ∈ L'.faces := by
      rcases h.base with h0 | h0
      · rcases h.nonempty with hne | hne
        · exact absurd hne (by rw [h0]; exact Finset.not_nonempty_empty)
        · exact absurd hne Finset.not_nonempty_empty
      · exact h0
    rw [Finset.image_empty, Finset.union_empty] at hx
    have hxL : x ∈ L.space :=
      hL'.space_eq ▸ L'.convexHull_subset_space hτ (openSimplex_subset_convexHull τ hx)
    rcases d'.eq_empty_or_nonempty with hd' | hd'
    · subst hd'
      rw [Finset.image_empty, Finset.union_empty] at hx'
      have hτ' : τ' ∈ L'.faces := by
        rcases h'.base with h0 | h0
        · rcases h'.nonempty with hne | hne
          · exact absurd hne (by rw [h0]; exact Finset.not_nonempty_empty)
          · exact absurd hne Finset.not_nonempty_empty
        · exact h0
      exact ⟨face_eq_of_mem_openSimplex L' hτ hτ' hx hx', rfl⟩
    · obtain ⟨u', hu', htop'⟩ := h'.flag.exists_top hd'
      exact absurd hxL (notMem_space_of_notMem_faces hL (h'.subset_faces u' hu')
        (h'.notMem u' hu') (h'.mem_openSimplex_top hc hu' htop' hx'))
  | succ n ih =>
    intro τ τ' d d' hcard h h' x hx hx'
    rcases d.eq_empty_or_nonempty with hd | hd
    · exact ih (by rw [hd]; simp) h h' hx hx'
    obtain ⟨u, hu, htop⟩ := h.flag.exists_top hd
    have hxu : x ∈ openSimplex u := h.mem_openSimplex_top hc hu htop hx
    rcases d'.eq_empty_or_nonempty with hd' | hd'
    · subst hd'
      rw [Finset.image_empty, Finset.union_empty] at hx'
      have hτ' : τ' ∈ L'.faces := by
        rcases h'.base with h0 | h0
        · rcases h'.nonempty with hne | hne
          · exact absurd hne (by rw [h0]; exact Finset.not_nonempty_empty)
          · exact absurd hne Finset.not_nonempty_empty
        · exact h0
      have hxL : x ∈ L.space :=
        hL'.space_eq ▸ L'.convexHull_subset_space hτ' (openSimplex_subset_convexHull τ' hx')
      exact absurd hxL (notMem_space_of_notMem_faces hL (h.subset_faces u hu) (h.notMem u hu) hxu)
    obtain ⟨u', hu', htop'⟩ := h'.flag.exists_top hd'
    have huu' : u = u' := face_eq_of_mem_openSimplex K (h.subset_faces u hu)
      (h'.subset_faces u' hu') hxu (h'.mem_openSimplex_top hc hu' htop' hx')
    subst huu'
    obtain ⟨l, hl₀, hl₁, hlx⟩ := hx
    obtain ⟨l', hl'₀, hl'₁, hl'x⟩ := hx'
    have heq : ∑ w ∈ τ ∪ d.image c, l w • w = ∑ w ∈ τ' ∪ d'.image c, l' w • w :=
      hlx.trans hl'x.symm
    have hlu : l (c u) = l' (c u) :=
      le_antisymm (h'.top_coeff_le hL hL' hc h hu' htop' hu htop hl'₀ hl'₁ hl₀ hl₁ heq.symm)
        (h.top_coeff_le hL hL' hc h' hu htop hu' htop' hl₀ hl₁ hl'₀ hl'₁ heq)
    have hcu : c u ∈ τ ∪ d.image c := Finset.mem_union_right _ (Finset.mem_image_of_mem c hu)
    have hcu' : c u ∈ τ' ∪ d'.image c := Finset.mem_union_right _ (Finset.mem_image_of_mem c hu')
    have hcuτ : c u ∉ τ := fun hmem =>
      (Finset.disjoint_left.mp (h.disjoint hL hL' hc)) hmem (Finset.mem_image_of_mem c hu)
    have hcuτ' : c u ∉ τ' := fun hmem =>
      (Finset.disjoint_left.mp (h'.disjoint hL hL' hc)) hmem (Finset.mem_image_of_mem c hu')
    by_cases hone : l (c u) = 1
    · have h1 := eq_singleton_of_coeff_eq_one hl₀ hl₁ hcu hone
      have h1' := eq_singleton_of_coeff_eq_one hl'₀ hl'₁ hcu' (hlu ▸ hone)
      have hτe : τ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have : w ∈ ({c u} : Finset E) := h1 ▸ Finset.mem_union_left _ hw
        exact hcuτ ((Finset.mem_singleton.mp this) ▸ hw)
      have hτe' : τ' = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have : w ∈ ({c u} : Finset E) := h1' ▸ Finset.mem_union_left _ hw
        exact hcuτ' ((Finset.mem_singleton.mp this) ▸ hw)
      have hde : d = {u} := by
        ext s
        rw [Finset.mem_singleton]
        constructor
        · intro hs
          have : c s ∈ ({c u} : Finset E) :=
            h1 ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem c hs)
          exact injOn_faces_of_mem_openSimplex K hc (h.subset_faces s hs) (h.subset_faces u hu)
            (Finset.mem_singleton.mp this)
        · intro hs
          exact hs ▸ hu
      have hde' : d' = {u} := by
        ext s
        rw [Finset.mem_singleton]
        constructor
        · intro hs
          have : c s ∈ ({c u} : Finset E) :=
            h1' ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem c hs)
          exact injOn_faces_of_mem_openSimplex K hc (h'.subset_faces s hs) (h'.subset_faces u hu')
            (Finset.mem_singleton.mp this)
        · intro hs
          exact hs ▸ hu'
      rw [hτe, hτe', hde, hde']
      exact ⟨rfl, rfl⟩
    · have hlt : l (c u) < 1 :=
        lt_of_le_of_ne (hl₁ ▸ Finset.single_le_sum (fun w hw => (hl₀ w hw).le) hcu) hone
      have hy := mem_openSimplex_erase_of_coeff_lt hl₀ hl₁ hlx hcu hlt
      have hy' := mem_openSimplex_erase_of_coeff_lt hl'₀ hl'₁ hl'x hcu' (hlu ▸ hlt)
      rw [h.erase_top_eq hc hu hcuτ] at hy
      rw [h'.erase_top_eq hc hu' hcuτ', ← hlu] at hy'
      have hne := erase_nonempty_of_coeff_lt hl₁ hcu hlt
      have hne' := erase_nonempty_of_coeff_lt hl'₁ hcu' (hlu ▸ hlt)
      rw [h.erase_top_eq hc hu hcuτ] at hne
      rw [h'.erase_top_eq hc hu' hcuτ'] at hne'
      have hrest : IsRelFace K L L' τ (d.erase u) :=
        h.mono (Finset.Subset.refl τ) (Finset.erase_subset u d) (by
          rcases hne with ⟨w, hw⟩
          rcases Finset.mem_union.mp hw with hw | hw
          · exact Or.inl ⟨w, hw⟩
          · obtain ⟨s, hs, -⟩ := Finset.mem_image.mp hw
            exact Or.inr ⟨s, hs⟩)
      have hrest' : IsRelFace K L L' τ' (d'.erase u) :=
        h'.mono (Finset.Subset.refl τ') (Finset.erase_subset u d') (by
          rcases hne' with ⟨w, hw⟩
          rcases Finset.mem_union.mp hw with hw | hw
          · exact Or.inl ⟨w, hw⟩
          · obtain ⟨s, hs, -⟩ := Finset.mem_image.mp hw
            exact Or.inr ⟨s, hs⟩)
      have hcard' : (d.erase u).card ≤ n := by
        rw [Finset.card_erase_of_mem hu]
        omega
      obtain ⟨hτ, hd⟩ := ih hcard' hrest hrest' hy hy'
      refine ⟨hτ, ?_⟩
      rw [← Finset.insert_erase hu, ← Finset.insert_erase hu', hd]

theorem IsRelFace.eq_of_mem_openSimplex {τ τ' : Finset E} {d d' : Finset (Finset E)}
    (h : IsRelFace K L L' τ d) (h' : IsRelFace K L L' τ' d') {x : E}
    (hx : x ∈ openSimplex (τ ∪ d.image c)) (hx' : x ∈ openSimplex (τ' ∪ d'.image c)) :
    τ = τ' ∧ d = d' :=
  IsRelFace.eq_of_mem_openSimplex_aux hL hL' hc d.card le_rfl h h' hx hx'

omit [DecidableEq E] hL hL' hc in
theorem not_affineCombination_of_mem_openSimplex {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) {p : E} (hp : p ∈ openSimplex T) {τ : Finset E}
    (hτ : τ ⊂ T) {S : Finset E} (hS : (S : Set E) ⊆ convexHull ℝ (τ : Set E)) :
    ¬ ∃ a : E → ℝ, ∑ w ∈ S, a w = 1 ∧ ∑ w ∈ S, a w • w = p := by
  classical
  rintro ⟨a, ha₁, hap⟩
  have hpT : p ∈ convexHull ℝ (T : Set E) := openSimplex_subset_convexHull T hp
  have hpos := (mem_openSimplex_self_iff hT hpT).mp hp
  obtain ⟨v, hvT, hvτ⟩ := Finset.exists_of_ssubset hτ
  have hmem : ∀ w ∈ S, w ∈ convexHull ℝ (τ : Set E) := fun w hw => hS (Finset.mem_coe.mpr hw)
  let b : E → ℝ := fun u => ∑ w ∈ S, a w * weights τ w u
  have hb₁ : ∑ u ∈ τ, b u = 1 := by
    simp only [b]
    rw [Finset.sum_comm, ← ha₁]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [← Finset.mul_sum, sum_weights (hmem w hw), mul_one]
  have hbp : ∑ u ∈ τ, b u • u = p := by
    simp only [b]
    simp_rw [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm, ← hap]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [← Finset.smul_sum, sum_weights_smul (hmem w hw)]
  let b' : E → ℝ := fun u => if u ∈ τ then b u else 0
  have h := weights_eq hT hpT (w := b') ?_ ?_ v hvT
  · simp only [b', if_neg hvτ] at h
    exact (hpos v hvT).ne' h
  · simp only [b']
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hτ.subset]
    exact hb₁
  · simp only [b', ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hτ.subset]
    exact hbp

theorem IsRelFace.exists_ssubset_rest_subset {τ : Finset E} {d : Finset (Finset E)}
    (h : IsRelFace K L L' τ d) {u : Finset E} (hu : u ∈ d) (htop : ∀ s ∈ d, s ⊆ u) :
    ∃ u' ⊂ u, ((τ ∪ (d.erase u).image c : Finset E) : Set E) ⊆ convexHull ℝ (u' : Set E) := by
  have huK : u ∈ K.faces := h.subset_faces u hu
  by_cases hrest : (d.erase u).Nonempty
  · obtain ⟨u', hu', htop'⟩ := (h.flag.mono (Finset.erase_subset u d)).exists_top hrest
    refine ⟨u', Finset.ssubset_iff_subset_ne.mpr
      ⟨htop u' (Finset.mem_of_mem_erase hu'), Finset.ne_of_mem_erase hu'⟩, ?_⟩
    intro x hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx | hx
    · exact h.subset u' (Finset.mem_of_mem_erase hu') (Finset.mem_coe.mpr hx)
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      exact convexHull_mono (Finset.coe_subset.mpr (htop' s hs))
        (openSimplex_subset_convexHull _ (hc s (h.subset_faces s (Finset.mem_of_mem_erase hs))))
  · rw [Finset.not_nonempty_iff_eq_empty] at hrest
    rw [hrest, Finset.image_empty, Finset.union_empty]
    rcases τ.eq_empty_or_nonempty with hτ | hτ
    · refine ⟨∅, Finset.empty_ssubset.mpr (K.nonempty_of_mem_faces huK), ?_⟩
      rw [hτ, Finset.coe_empty]
      exact empty_subset _
    · have hτ' : τ ∈ L'.faces := by
        rcases h.base with h0 | h0
        · exact absurd hτ (by rw [h0]; exact Finset.not_nonempty_empty)
        · exact h0
      obtain ⟨t, ht, hτt⟩ := hL'.exists_face_subset hτ'
      refine ⟨t ∩ u, ?_, ?_⟩
      · refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun heq => ?_⟩
        have hut : u ⊆ t := by
          intro v hv
          have : v ∈ t ∩ u := by
            rw [heq]
            exact hv
          exact (Finset.mem_inter.mp this).1
        exact h.notMem u hu (L.down_closed ht hut (K.nonempty_of_mem_faces huK))
      · intro x hx
        rw [Finset.coe_inter]
        exact K.inter_subset_convexHull (hL ht) huK
          ⟨hτt (subset_convexHull ℝ _ hx), h.subset u hu hx⟩

omit hL hL' in
theorem IsRelFace.union_eq_insert {τ : Finset E} {d : Finset (Finset E)}
    (h : IsRelFace K L L' τ d) {u : Finset E} (hu : u ∈ d) (hcu : c u ∉ τ) :
    τ ∪ d.image c = insert (c u) (τ ∪ (d.erase u).image c) := by
  rw [← h.erase_top_eq hc hu hcu, Finset.insert_erase]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem c hu)

theorem IsRelFace.affineIndependent_aux :
    ∀ (n : ℕ) {τ : Finset E} {d : Finset (Finset E)}, d.card ≤ n → IsRelFace K L L' τ d →
      AffineIndependent ℝ ((↑) : {x // x ∈ τ ∪ d.image c} → E) := by
  intro n
  induction n with
  | zero =>
    intro τ d hcard h
    have hd : d = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hd
    rw [Finset.image_empty, Finset.union_empty]
    rcases h.base with h0 | h0
    · rcases h.nonempty with hne | hne
      · exact absurd hne (by rw [h0]; exact Finset.not_nonempty_empty)
      · exact absurd hne Finset.not_nonempty_empty
    · exact L'.indep h0
  | succ n ih =>
    intro τ d hcard h
    rcases d.eq_empty_or_nonempty with hd | hd
    · exact ih (by rw [hd]; simp) h
    obtain ⟨u, hu, htop⟩ := h.flag.exists_top hd
    have huK := h.subset_faces u hu
    have hcuτ : c u ∉ τ := fun hmem =>
      (Finset.disjoint_left.mp (h.disjoint hL hL' hc)) hmem (Finset.mem_image_of_mem c hu)
    have hcurest : c u ∉ τ ∪ (d.erase u).image c := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hmem | hmem
      · exact hcuτ hmem
      · obtain ⟨s, hs, hcs⟩ := Finset.mem_image.mp hmem
        exact Finset.ne_of_mem_erase hs (injOn_faces_of_mem_openSimplex K hc
          (h.subset_faces s (Finset.mem_of_mem_erase hs)) huK hcs)
    rw [h.union_eq_insert hc hu hcuτ]
    have hrest_ind : AffineIndependent ℝ ((↑) : {x // x ∈ τ ∪ (d.erase u).image c} → E) := by
      rcases (τ ∪ (d.erase u).image c).eq_empty_or_nonempty with hemp | hne
      · rw [hemp]
        have : Subsingleton {x // x ∈ (∅ : Finset E)} :=
          ⟨fun a _ => absurd a.2 (Finset.notMem_empty _)⟩
        exact affineIndependent_of_subsingleton ℝ _
      · have hrest : IsRelFace K L L' τ (d.erase u) :=
          h.mono (Finset.Subset.refl τ) (Finset.erase_subset u d) (by
            rcases hne with ⟨w, hw⟩
            rcases Finset.mem_union.mp hw with hw | hw
            · exact Or.inl ⟨w, hw⟩
            · obtain ⟨s, hs, -⟩ := Finset.mem_image.mp hw
              exact Or.inr ⟨s, hs⟩)
        have hcard' : (d.erase u).card ≤ n := by
          rw [Finset.card_erase_of_mem hu]
          omega
        exact ih hcard' hrest
    refine (affineIndependent_insert_iff hcurest hrest_ind).mpr ?_
    obtain ⟨u', hu'u, hsub⟩ := h.exists_ssubset_rest_subset hL hL' hc hu htop
    exact not_affineCombination_of_mem_openSimplex (K.indep huK) (hc u huK) hu'u hsub

theorem IsRelFace.affineIndependent {τ : Finset E} {d : Finset (Finset E)}
    (h : IsRelFace K L L' τ d) : AffineIndependent ℝ ((↑) : {x // x ∈ τ ∪ d.image c} → E) :=
  IsRelFace.affineIndependent_aux hL hL' hc d.card le_rfl h

omit hL hL' hc in
theorem IsRelFace.exists_sub {τ : Finset E} {d : Finset (Finset E)} (h : IsRelFace K L L' τ d)
    {g : Finset E} (hg : g ⊆ τ ∪ d.image c) (hne : g.Nonempty) :
    ∃ (τ' : Finset E) (d' : Finset (Finset E)), IsRelFace K L L' τ' d' ∧ τ' ⊆ τ ∧ d' ⊆ d ∧
      g = τ' ∪ d'.image c := by
  refine ⟨g ∩ τ, d.filter fun s => c s ∈ g,
    h.mono Finset.inter_subset_right (Finset.filter_subset _ _) ?_, Finset.inter_subset_right,
    Finset.filter_subset _ _, ?_⟩
  · obtain ⟨w, hw⟩ := hne
    rcases Finset.mem_union.mp (hg hw) with hwτ | hwd
    · exact Or.inl ⟨w, Finset.mem_inter.mpr ⟨hw, hwτ⟩⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hwd
      exact Or.inr ⟨s, Finset.mem_filter.mpr ⟨hs, hw⟩⟩
  · ext w
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hw
      rcases Finset.mem_union.mp (hg hw) with hwτ | hwd
      · exact Or.inl ⟨hw, hwτ⟩
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hwd
        exact Or.inr ⟨s, ⟨hs, hw⟩, rfl⟩
    · rintro (⟨hw, -⟩ | ⟨s, ⟨-, hw⟩, rfl⟩)
      · exact hw
      · exact hw

omit hL in
theorem exists_relFace_of_mem_openSimplex_aux :
    ∀ (n : ℕ) {u : Finset E}, u.card ≤ n → u ∈ K.faces → ∀ {x : E}, x ∈ openSimplex u →
      ∃ (τ : Finset E) (d : Finset (Finset E)), IsRelFace K L L' τ d ∧ (∀ s ∈ d, s ⊆ u) ∧
        (τ : Set E) ⊆ convexHull ℝ (u : Set E) ∧
        x ∈ convexHull ℝ ((τ ∪ d.image c : Finset E) : Set E) := by
  intro n
  induction n with
  | zero =>
    intro u hcard hu x _
    exact absurd (Finset.card_pos.mpr (K.nonempty_of_mem_faces hu)) (by omega)
  | succ n ih =>
    intro u hcard hu x hx
    have hindep := K.indep hu
    have hxu : x ∈ convexHull ℝ (u : Set E) := openSimplex_subset_convexHull u hx
    by_cases huL : u ∈ L.faces
    · have hxL : x ∈ L'.space := hL'.space_eq ▸ L.convexHull_subset_space huL hxu
      obtain ⟨τ, hτ, hxτ⟩ := exists_face_mem_openSimplex L' hxL
      refine ⟨τ, ∅, ⟨Or.inr hτ, ⟨fun s hs => absurd hs (Finset.notMem_empty s),
        fun s hs => absurd hs (Finset.notMem_empty s)⟩, fun s hs => absurd hs (Finset.notMem_empty
            s),
        fun s hs => absurd hs (Finset.notMem_empty s), Or.inl (L'.nonempty_of_mem_faces hτ)⟩,
        fun s hs => absurd hs (Finset.notMem_empty s), ?_, ?_⟩
      · exact (subset_convexHull ℝ _).trans
          (hL'.convexHull_subset_of_mem_openSimplex huL hτ hxτ hxu)
      · rw [Finset.image_empty, Finset.union_empty]
        exact openSimplex_subset_convexHull τ hxτ
    have hcu : c u ∈ convexHull ℝ (u : Set E) := openSimplex_subset_convexHull u (hc u hu)
    have hw : ∀ v ∈ u, 0 < weights u x v := (mem_openSimplex_self_iff hindep hxu).mp hx
    have hμ : ∀ v ∈ u, 0 < weights u (c u) v := (mem_openSimplex_self_iff hindep hcu).mp (hc u hu)
    obtain ⟨v₀, hv₀, hmin⟩ :=
      u.exists_min_image (fun v => weights u x v / weights u (c u) v) (K.nonempty_of_mem_faces hu)
    set r := weights u x v₀ / weights u (c u) v₀ with hrdef
    have hrpos : 0 < r := div_pos (hw v₀ hv₀) (hμ v₀ hv₀)
    have hrle : ∀ v ∈ u, r * weights u (c u) v ≤ weights u x v := fun v hv =>
      (le_div_iff₀ (hμ v hv)).mp (hmin v hv)
    have hr1 : r ≤ 1 := by
      have h1 : ∑ v ∈ u, r * weights u (c u) v ≤ ∑ v ∈ u, weights u x v :=
        Finset.sum_le_sum hrle
      rw [← Finset.mul_sum, sum_weights hcu, sum_weights hxu, mul_one] at h1
      exact h1
    have hsingle : IsRelFace K L L' ∅ {u} := ⟨Or.inl rfl,
      ⟨fun s hs => (Finset.mem_singleton.mp hs) ▸ hu,
        fun s hs t ht => Or.inl ((Finset.mem_singleton.mp hs) ▸ (Finset.mem_singleton.mp ht) ▸
          Finset.Subset.refl u)⟩,
      fun s hs => (Finset.mem_singleton.mp hs) ▸ huL,
      fun s _ => by simp,
      Or.inr (Finset.singleton_nonempty u)⟩
    by_cases hr : r = 1
    · have hle : ∀ v ∈ u, weights u (c u) v ≤ weights u x v := fun v hv => by
        simpa [hr] using hrle v hv
      have hwμ : ∀ v ∈ u, weights u (c u) v = weights u x v :=
        (Finset.sum_eq_sum_iff_of_le hle).mp (by rw [sum_weights hcu, sum_weights hxu])
      have hxc : x = c u := by
        rw [← sum_weights_smul hxu, ← sum_weights_smul hcu]
        exact Finset.sum_congr rfl fun v hv => by rw [hwμ v hv]
      refine ⟨∅, {u}, hsingle, fun s hs => (Finset.mem_singleton.mp hs) ▸ Finset.Subset.refl u,
        by simp, ?_⟩
      rw [Finset.image_singleton, Finset.empty_union, Finset.coe_singleton, hxc]
      exact subset_convexHull ℝ _ (mem_singleton _)
    · have hrlt : r < 1 := lt_of_le_of_ne hr1 hr
      have h1r : 0 < 1 - r := sub_pos.mpr hrlt
      let w' : E → ℝ := fun v => (weights u x v - r * weights u (c u) v) / (1 - r)
      have hw'₀ : ∀ v ∈ u, 0 ≤ w' v := fun v hv =>
        div_nonneg (sub_nonneg.mpr (hrle v hv)) h1r.le
      have hw'₁ : ∑ v ∈ u, w' v = 1 := by
        simp only [w']
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_weights hxu,
          sum_weights hcu, mul_one, mul_inv_cancel₀ h1r.ne']
      set y := ∑ v ∈ u, w' v • v with hydef
      have hy : y ∈ convexHull ℝ (u : Set E) :=
        mem_convexHull_iff_exists_weights.mpr ⟨w', hw'₀, hw'₁, rfl⟩
      have hwy : ∀ v ∈ u, weights u y v = w' v := weights_eq hindep hy hw'₁ rfl
      have hw'v₀ : w' v₀ = 0 := by
        simp only [w', hrdef]
        rw [div_mul_cancel₀ _ (hμ v₀ hv₀).ne', sub_self, zero_div]
      obtain ⟨t, htu, htne, hyt⟩ := exists_openSimplex_of_mem_convexHull hy
      have htne' : t ≠ u := by
        intro htu'
        subst htu'
        have := (mem_openSimplex_self_iff hindep hy).mp hyt v₀ hv₀
        rw [hwy v₀ hv₀, hw'v₀] at this
        exact lt_irrefl _ this
      have htss : t ⊂ u := Finset.ssubset_iff_subset_ne.mpr ⟨htu, htne'⟩
      have htK : t ∈ K.faces := K.down_closed hu htu htne
      have hcard' : t.card ≤ n := by
        have := Finset.card_lt_card htss
        omega
      obtain ⟨τ₁, d₁, h₁, htop₁, hτ₁, hyd₁⟩ := ih hcard' htK hyt
      have hτ₁u : (τ₁ : Set E) ⊆ convexHull ℝ (u : Set E) :=
        hτ₁.trans (convexHull_mono (Finset.coe_subset.mpr htu))
      have hface : IsRelFace K L L' τ₁ (insert u d₁) := ⟨h₁.base,
        ⟨fun s hs => by
          rcases Finset.mem_insert.mp hs with hsu | hs
          · rw [hsu]
            exact hu
          · exact h₁.subset_faces s hs,
        fun s hs t' ht' => by
          rcases Finset.mem_insert.mp hs with hsu | hs <;>
            rcases Finset.mem_insert.mp ht' with htu' | ht'
          · rw [hsu, htu']
            exact Or.inl (Finset.Subset.refl _)
          · rw [hsu]
            exact Or.inr ((htop₁ t' ht').trans htu)
          · rw [htu']
            exact Or.inl ((htop₁ s hs).trans htu)
          · exact h₁.flag.subset_or_subset hs ht'⟩,
        fun s hs => by
          rcases Finset.mem_insert.mp hs with hsu | hs
          · rw [hsu]
            exact huL
          · exact h₁.notMem s hs,
        fun s hs => by
          rcases Finset.mem_insert.mp hs with hsu | hs
          · rw [hsu]
            exact hτ₁u
          · exact h₁.subset s hs,
        Or.inr (Finset.insert_nonempty u d₁)⟩
      refine ⟨τ₁, insert u d₁, hface, fun s hs => ?_, hτ₁u, ?_⟩
      · rcases Finset.mem_insert.mp hs with hsu | hs
        · rw [hsu]
        · exact (htop₁ s hs).trans htu
      · have hx' : x = r • c u + (1 - r) • y := by
          rw [hydef, ← sum_weights_smul hxu, ← sum_weights_smul hcu]
          simp_rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [smul_smul, smul_smul, ← add_smul]
          congr 1
          simp only [w']
          field_simp
          ring
        rw [hx']
        refine (convex_convexHull ℝ _) ?_ ?_ hrpos.le h1r.le (by ring)
        · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr
            (Finset.mem_union_right _ (Finset.mem_image_of_mem c (Finset.mem_insert_self u d₁))))
        · refine convexHull_mono (Finset.coe_subset.mpr (Finset.union_subset_union_right
            (Finset.image_subset_image (Finset.subset_insert u d₁)))) hyd₁

omit hL in
theorem exists_relFace_of_mem_openSimplex {u : Finset E} (hu : u ∈ K.faces) {x : E}
    (hx : x ∈ openSimplex u) :
    ∃ (τ : Finset E) (d : Finset (Finset E)), IsRelFace K L L' τ d ∧ (∀ s ∈ d, s ⊆ u) ∧
      (τ : Set E) ⊆ convexHull ℝ (u : Set E) ∧
      x ∈ convexHull ℝ ((τ ∪ d.image c : Finset E) : Set E) :=
  exists_relFace_of_mem_openSimplex_aux hL' hc u.card le_rfl hu hx

theorem IsRelFace.convexHull_subset_face {τ : Finset E} {d : Finset (Finset E)}
    (h : IsRelFace K L L' τ d) :
    ∃ t ∈ K.faces, convexHull ℝ ((τ ∪ d.image c : Finset E) : Set E) ⊆ convexHull ℝ (t : Set E) :=
        by
  rcases d.eq_empty_or_nonempty with hd | hd
  · subst hd
    rw [Finset.image_empty, Finset.union_empty]
    have hτ : τ ∈ L'.faces := by
      rcases h.base with h0 | h0
      · rcases h.nonempty with hne | hne
        · exact absurd hne (by rw [h0]; exact Finset.not_nonempty_empty)
        · exact absurd hne Finset.not_nonempty_empty
      · exact h0
    obtain ⟨t, ht, hτt⟩ := hL'.exists_face_subset hτ
    exact ⟨t, hL ht, hτt⟩
  · obtain ⟨u, hu, htop⟩ := h.flag.exists_top hd
    exact ⟨u, h.subset_faces u hu,
      convexHull_min (h.points_subset hc hu htop) (convex_convexHull ℝ _)⟩

noncomputable def relDerived : Geometry.SimplicialComplex ℝ E where
  faces := {f | ∃ (τ : Finset E) (d : Finset (Finset E)), IsRelFace K L L' τ d ∧ f = τ ∪ d.image c}
  isRelLowerSet_faces := by
    rintro f ⟨τ, d, h, rfl⟩
    refine ⟨?_, fun g hgf hg => ?_⟩
    · rcases h.nonempty with hne | hne
      · exact hne.mono Finset.subset_union_left
      · obtain ⟨s, hs⟩ := hne
        exact ⟨c s, Finset.mem_union_right _ (Finset.mem_image_of_mem c hs)⟩
    · obtain ⟨τ', d', h', -, -, rfl⟩ := h.exists_sub hgf hg
      exact ⟨τ', d', h', rfl⟩
  indep := by
    rintro f ⟨τ, d, h, rfl⟩
    exact h.affineIndependent hL hL' hc
  inter_subset_convexHull := by
    rintro f g ⟨τ, d, h, rfl⟩ ⟨τ', d', h', rfl⟩ x ⟨hxf, hxg⟩
    obtain ⟨T, hTf, hTne, hxT⟩ := exists_openSimplex_of_mem_convexHull hxf
    obtain ⟨T', hTg, hTne', hxT'⟩ := exists_openSimplex_of_mem_convexHull hxg
    obtain ⟨τ₁, d₁, h₁, -, -, rfl⟩ := h.exists_sub hTf hTne
    obtain ⟨τ₂, d₂, h₂, -, -, rfl⟩ := h'.exists_sub hTg hTne'
    obtain ⟨hτ, hd⟩ := h₁.eq_of_mem_openSimplex hL hL' hc h₂ hxT hxT'
    subst hτ
    subst hd
    exact convexHull_mono (subset_inter (Finset.coe_subset.mpr hTf) (Finset.coe_subset.mpr hTg))
      (openSimplex_subset_convexHull _ hxT)

theorem mem_relDerived_faces_iff {f : Finset E} :
    f ∈ (relDerived hL hL' hc).faces ↔
      ∃ (τ : Finset E) (d : Finset (Finset E)), IsRelFace K L L' τ d ∧ f = τ ∪ d.image c :=
  Iff.rfl

theorem relDerived_isSubdivision : IsSubdivision (relDerived hL hL' hc) K := by
  refine ⟨Subset.antisymm ?_ ?_, ?_⟩
  · intro x hx
    obtain ⟨f, ⟨τ, d, h, rfl⟩, hxf⟩ := (relDerived hL hL' hc).mem_space_iff.mp hx
    obtain ⟨t, ht, hsub⟩ := h.convexHull_subset_face hL hL' hc
    exact K.convexHull_subset_space ht (hsub hxf)
  · intro x hx
    obtain ⟨u, hu, hxu⟩ := exists_face_mem_openSimplex K hx
    obtain ⟨τ, d, h, -, -, hxd⟩ := exists_relFace_of_mem_openSimplex hL' hc hu hxu
    exact (relDerived hL hL' hc).convexHull_subset_space ⟨τ, d, h, rfl⟩ hxd
  · rintro f ⟨τ, d, h, rfl⟩
    exact h.convexHull_subset_face hL hL' hc

theorem faces_subset_relDerived : L'.faces ⊆ (relDerived hL hL' hc).faces := by
  intro τ hτ
  refine ⟨τ, ∅, ⟨Or.inr hτ, ⟨fun s hs => absurd hs (Finset.notMem_empty s),
    fun s hs => absurd hs (Finset.notMem_empty s)⟩, fun s hs => absurd hs (Finset.notMem_empty s),
    fun s hs => absurd hs (Finset.notMem_empty s), Or.inl (L'.nonempty_of_mem_faces hτ)⟩, ?_⟩
  rw [Finset.image_empty, Finset.union_empty]

theorem relDerived_faces_finite [Finite K.faces] [Finite L'.faces] :
    (relDerived hL hL' hc).faces.Finite := by
  classical
  have hK : K.faces.Finite := Set.toFinite _
  have hL'f : L'.faces.Finite := Set.toFinite _
  refine (((insert ∅ hL'f.toFinset) ×ˢ hK.toFinset.powerset : Finset (Finset E × Finset (Finset E)))
    |>.finite_toSet.image fun p => p.1 ∪ p.2.image c).subset ?_
  rintro f ⟨τ, d, h, rfl⟩
  refine ⟨(τ, d), ?_, rfl⟩
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_insert, Finset.mem_powerset]
  refine ⟨?_, fun s hs => hK.mem_toFinset.mpr (h.subset_faces s hs)⟩
  rcases h.base with h0 | h0
  · exact Or.inl h0
  · exact Or.inr (hL'f.mem_toFinset.mpr h0)

end RelFace

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_RelativeDerived

section Mod_Gluing
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem affineMap_apply_sum_smul_comp {ι : Type*} (A : G →ᵃ[ℝ] E) {σ : Finset ι} {μ : ι → ℝ}
    (p : ι → G) (hμ : ∑ i ∈ σ, μ i = 1) :
    A (∑ i ∈ σ, μ i • p i) = ∑ i ∈ σ, μ i • A (p i) := by
  have h1 : ∑ i ∈ σ, μ i • p i = σ.affineCombination ℝ p μ :=
    (Finset.affineCombination_eq_linear_combination σ p μ hμ).symm
  have h2 : ∑ i ∈ σ, μ i • A (p i) = σ.affineCombination ℝ (A ∘ p) μ :=
    (Finset.affineCombination_eq_linear_combination σ (A ∘ p) μ hμ).symm
  rw [h1, h2, Finset.map_affineCombination σ p μ hμ A]

theorem convexHull_subset_nonneg (ℓ : G →ₗ[ℝ] ℝ) {t : Finset G} (h : ∀ u ∈ t, 0 ≤ ℓ u) :
    convexHull ℝ (t : Set G) ⊆ {z | 0 ≤ ℓ z} :=
  convexHull_min (fun u hu => h u hu) (convex_halfSpace_ge ℓ.isLinear 0)

theorem mem_convexHull_filter_of_eq_zero (ℓ : G →ₗ[ℝ] ℝ) {t : Finset G} (h : ∀ u ∈ t, 0 ≤ ℓ u)
    {z : G} (hz : z ∈ convexHull ℝ (t : Set G)) (hz₀ : ℓ z = 0) :
    z ∈ convexHull ℝ ((t.filter fun u => ℓ u = 0 : Finset G) : Set G) := by
  obtain ⟨w, hw₀, hw₁, hwz⟩ := mem_convexHull_iff_exists_weights.mp hz
  have hsum : ∑ u ∈ t, w u * ℓ u = 0 := by
    rw [← hz₀, ← hwz, map_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [map_smul, smul_eq_mul]
  have hzero : ∀ u ∈ t, w u * ℓ u = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun u hu => mul_nonneg (hw₀ u hu) (h u hu)).mp hsum
  have hw' : ∀ u ∈ t, w u ≠ 0 → ℓ u = 0 := fun u hu hwu =>
    (mul_eq_zero.mp (hzero u hu)).resolve_left hwu
  refine mem_convexHull_iff_exists_weights.mpr
    ⟨w, fun u hu => hw₀ u (Finset.filter_subset _ _ hu), ?_, ?_⟩
  · rw [Finset.sum_filter_of_ne hw', hw₁]
  · rw [Finset.sum_filter_of_ne fun u hu hne => hw' u hu fun h0 => hne (by rw [h0, zero_smul]),
      hwz]

theorem space_mono_of_faces_subset {K L : Geometry.SimplicialComplex ℝ E}
    (h : L.faces ⊆ K.faces) : L.space ⊆ K.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := L.mem_space_iff.mp hx
  exact K.convexHull_subset_space (h hs) hxs

section Embedding

variable (K : Geometry.SimplicialComplex ℝ E) (Θ : E → G) (π : G →ᵃ[ℝ] E)
  (hπΘ : ∀ s ∈ K.faces, ∀ v ∈ s, π (Θ v) = v)
include hπΘ

theorem apply_simplicialMap_of_leftInverse {x : E} (hx : x ∈ K.space) :
    π (simplicialMap K Θ x) = x := by
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
  rw [simplicialMap_eq_of_mem K Θ hs hxs, affineMap_apply_sum_smul_comp π Θ (sum_weights hxs)]
  calc ∑ v ∈ s, weights s x v • π (Θ v) = ∑ v ∈ s, weights s x v • v :=
        Finset.sum_congr rfl fun v hv => by rw [hπΘ s hs v hv]
    _ = x := sum_weights_smul hxs

theorem injOn_simplicialMap_of_leftInverse : InjOn (simplicialMap K Θ) K.space := by
  intro x hx y hy hxy
  rw [← apply_simplicialMap_of_leftInverse K Θ π hπΘ hx,
    ← apply_simplicialMap_of_leftInverse K Θ π hπΘ hy, hxy]

theorem affineIndependent_image_of_leftInverse [DecidableEq G] {s : Finset E} (hs : s ∈ K.faces) :
    AffineIndependent ℝ ((↑) : {u // u ∈ s.image Θ} → G) := by
  have hmem : ∀ u : {u // u ∈ s.image Θ}, π u ∈ s := by
    rintro ⟨u, hu⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    change π (Θ v) ∈ s
    rw [hπΘ s hs v hv]
    exact hv
  have hΘπ : ∀ u : {u // u ∈ s.image Θ}, Θ (π u) = u := by
    rintro ⟨u, hu⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    change Θ (π (Θ v)) = Θ v
    rw [hπΘ s hs v hv]
  let f : {u // u ∈ s.image Θ} ↪ {v // v ∈ s} :=
    ⟨fun u => ⟨π u, hmem u⟩, fun u u' h => Subtype.ext (by
      have h' : π u = π u' := congrArg Subtype.val h
      rw [← hΘπ u, ← hΘπ u', h'])⟩
  exact AffineIndependent.of_comp π ((K.indep hs).comp_embedding f)

noncomputable def embedComplex [DecidableEq G] : Geometry.SimplicialComplex ℝ G :=
  simplicialImage K Θ (fun _ hs => affineIndependent_image_of_leftInverse K Θ π hπΘ hs)
    (injOn_simplicialMap_of_leftInverse K Θ π hπΘ)

variable [DecidableEq G]

theorem mem_embedComplex_faces_iff {t : Finset G} :
    t ∈ (embedComplex K Θ π hπΘ).faces ↔ ∃ s ∈ K.faces, t = s.image Θ := Iff.rfl

theorem embedComplex_space : (embedComplex K Θ π hπΘ).space = simplicialMap K Θ '' K.space :=
  simplicialImage_space K Θ _ _

theorem embedComplex_faces_finite [Finite K.faces] : (embedComplex K Θ π hπΘ).faces.Finite :=
  simplicialImage_faces_finite K Θ _ _

theorem isPLHomeomorphOn_embedComplex [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    [Finite K.faces] :
    IsPLHomeomorphOn (simplicialMap K Θ) K.space (embedComplex K Θ π hπΘ).space :=
  isPLHomeomorphOn_simplicialImage K Θ _ _

theorem mapsTo_embedComplex : MapsTo π (embedComplex K Θ π hπΘ).space K.space := by
  rw [embedComplex_space]
  rintro _ ⟨x, hx, rfl⟩
  rw [apply_simplicialMap_of_leftInverse K Θ π hπΘ hx]
  exact hx

theorem simplicialMap_apply_of_mem_embedComplex_space {z : G}
    (hz : z ∈ (embedComplex K Θ π hπΘ).space) : simplicialMap K Θ (π z) = z := by
  rw [embedComplex_space] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [apply_simplicialMap_of_leftInverse K Θ π hπΘ hx]

theorem injOn_embedComplex : InjOn π (embedComplex K Θ π hπΘ).space := by
  intro z hz z' hz' h
  rw [← simplicialMap_apply_of_mem_embedComplex_space K Θ π hπΘ hz,
    ← simplicialMap_apply_of_mem_embedComplex_space K Θ π hπΘ hz', h]

theorem simplicialMap_mem_embedComplex_space {x : E} (hx : x ∈ K.space) :
    simplicialMap K Θ x ∈ (embedComplex K Θ π hπΘ).space := by
  rw [embedComplex_space]
  exact ⟨x, hx, rfl⟩

end Embedding

theorem convexHull_subset_nonpos (ℓ : G →ₗ[ℝ] ℝ) {t : Finset G} (h : ∀ u ∈ t, ℓ u ≤ 0) :
    convexHull ℝ (t : Set G) ⊆ {z | ℓ z ≤ 0} :=
  convexHull_min (fun u hu => h u hu) (convex_halfSpace_le ℓ.isLinear 0)

theorem mem_convexHull_filter_of_eq_zero' (ℓ : G →ₗ[ℝ] ℝ) {t : Finset G} (h : ∀ u ∈ t, ℓ u ≤ 0)
    {z : G} (hz : z ∈ convexHull ℝ (t : Set G)) (hz₀ : ℓ z = 0) :
    z ∈ convexHull ℝ ((t.filter fun u => ℓ u = 0 : Finset G) : Set G) := by
  have := mem_convexHull_filter_of_eq_zero (-ℓ) (fun u hu => by
    rw [LinearMap.neg_apply]
    exact neg_nonneg.mpr (h u hu)) hz (by rw [LinearMap.neg_apply, hz₀, neg_zero])
  rwa [Finset.filter_congr (q := fun u => ℓ u = 0) fun u _ => by
    rw [LinearMap.neg_apply, neg_eq_zero]] at this

theorem nonempty_of_mem_convexHull {t : Finset G} {z : G} (hz : z ∈ convexHull ℝ (t : Set G)) :
    t.Nonempty := by
  refine Finset.nonempty_of_ne_empty fun h0 => ?_
  rw [h0, Finset.coe_empty, convexHull_empty] at hz
  exact hz

section GlueData

variable (K₁ : Geometry.SimplicialComplex ℝ E) (K₂ : Geometry.SimplicialComplex ℝ F)
  (A₁ : Geometry.SimplicialComplex ℝ E) (A₂ : Geometry.SimplicialComplex ℝ F)
  (ψ : E → F) (ψ' : F → E)

open Classical in
noncomputable def glueEmbed₁ (v : E) : E × F × ℝ := (v, ψ v, if {v} ∈ A₁.faces then 0 else 1)

open Classical in
noncomputable def glueEmbed₂ (w : F) : E × F × ℝ := (ψ' w, w, if {w} ∈ A₂.faces then 0 else -1)

variable (E F) in
def glueFst : E × F × ℝ →ᵃ[ℝ] E := AffineMap.fst

variable (E F) in
def glueSnd : E × F × ℝ →ᵃ[ℝ] F := AffineMap.fst.comp AffineMap.snd

variable (E F) in
def glueHeight : E × F × ℝ →ₗ[ℝ] ℝ := (LinearMap.snd ℝ F ℝ).comp (LinearMap.snd ℝ E (F × ℝ))

theorem continuous_glueFst : Continuous (glueFst E F) := continuous_fst

theorem continuous_glueSnd : Continuous (glueSnd E F) := continuous_fst.comp continuous_snd

theorem glueFst_glueEmbed₁ (v : E) : glueFst E F (glueEmbed₁ A₁ ψ v) = v := rfl

theorem glueSnd_glueEmbed₁ (v : E) : glueSnd E F (glueEmbed₁ A₁ ψ v) = ψ v := rfl

theorem glueSnd_glueEmbed₂ (w : F) : glueSnd E F (glueEmbed₂ A₂ ψ' w) = w := rfl

theorem glueFst_glueEmbed₂ (w : F) : glueFst E F (glueEmbed₂ A₂ ψ' w) = ψ' w := rfl

theorem glueHeight_glueEmbed₁_nonneg (v : E) : 0 ≤ glueHeight E F (glueEmbed₁ A₁ ψ v) := by
  change (0 : ℝ) ≤ (glueEmbed₁ A₁ ψ v).2.2
  rw [glueEmbed₁]
  split_ifs <;> norm_num

theorem glueHeight_glueEmbed₁_eq_zero_iff (v : E) :
    glueHeight E F (glueEmbed₁ A₁ ψ v) = 0 ↔ {v} ∈ A₁.faces := by
  change (glueEmbed₁ A₁ ψ v).2.2 = 0 ↔ _
  rw [glueEmbed₁]
  split_ifs with h <;> simp [h]

theorem glueHeight_glueEmbed₂_nonpos (w : F) : glueHeight E F (glueEmbed₂ A₂ ψ' w) ≤ 0 := by
  change (glueEmbed₂ A₂ ψ' w).2.2 ≤ 0
  rw [glueEmbed₂]
  split_ifs <;> norm_num

theorem glueHeight_glueEmbed₂_eq_zero_iff (w : F) :
    glueHeight E F (glueEmbed₂ A₂ ψ' w) = 0 ↔ {w} ∈ A₂.faces := by
  change (glueEmbed₂ A₂ ψ' w).2.2 = 0 ↔ _
  rw [glueEmbed₂]
  split_ifs with h <;> simp [h]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem glueEmbed₁_injective : Function.Injective (glueEmbed₁ A₁ ψ) :=
  fun _ _ h => congrArg Prod.fst h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem glueEmbed₂_injective : Function.Injective (glueEmbed₂ A₂ ψ') :=
  fun _ _ h => congrArg (fun z : E × F × ℝ => z.2.1) h

variable [DecidableEq E] [DecidableEq F]

noncomputable def glued₁ : Geometry.SimplicialComplex ℝ (E × F × ℝ) :=
  embedComplex K₁ (glueEmbed₁ A₁ ψ) (glueFst E F) fun _ _ _ _ => rfl

noncomputable def glued₂ : Geometry.SimplicialComplex ℝ (E × F × ℝ) :=
  embedComplex K₂ (glueEmbed₂ A₂ ψ') (glueSnd E F) fun _ _ _ _ => rfl

theorem mem_glued₁_faces_iff {t : Finset (E × F × ℝ)} :
    t ∈ (glued₁ K₁ A₁ ψ).faces ↔ ∃ s ∈ K₁.faces, t = s.image (glueEmbed₁ A₁ ψ) := Iff.rfl

theorem mem_glued₂_faces_iff {t : Finset (E × F × ℝ)} :
    t ∈ (glued₂ K₂ A₂ ψ').faces ↔ ∃ s ∈ K₂.faces, t = s.image (glueEmbed₂ A₂ ψ') := Iff.rfl

theorem glued₁_space :
    (glued₁ K₁ A₁ ψ).space = simplicialMap K₁ (glueEmbed₁ A₁ ψ) '' K₁.space :=
  embedComplex_space K₁ _ _ _

theorem glued₂_space :
    (glued₂ K₂ A₂ ψ').space = simplicialMap K₂ (glueEmbed₂ A₂ ψ') '' K₂.space :=
  embedComplex_space K₂ _ _ _

theorem glued₁_faces_finite [Finite K₁.faces] : (glued₁ K₁ A₁ ψ).faces.Finite :=
  embedComplex_faces_finite K₁ _ _ _

theorem glued₂_faces_finite [Finite K₂.faces] : (glued₂ K₂ A₂ ψ').faces.Finite :=
  embedComplex_faces_finite K₂ _ _ _

omit [DecidableEq E] [DecidableEq F] in
theorem glueFst_simplicialMap {x : E} (hx : x ∈ K₁.space) :
    glueFst E F (simplicialMap K₁ (glueEmbed₁ A₁ ψ) x) = x :=
  apply_simplicialMap_of_leftInverse K₁ _ _ (fun _ _ _ _ => rfl) hx

omit [DecidableEq E] [DecidableEq F] in
theorem glueSnd_simplicialMap {y : F} (hy : y ∈ K₂.space) :
    glueSnd E F (simplicialMap K₂ (glueEmbed₂ A₂ ψ') y) = y :=
  apply_simplicialMap_of_leftInverse K₂ _ _ (fun _ _ _ _ => rfl) hy

theorem simplicialMap_glueFst {z : E × F × ℝ} (hz : z ∈ (glued₁ K₁ A₁ ψ).space) :
    simplicialMap K₁ (glueEmbed₁ A₁ ψ) (glueFst E F z) = z :=
  simplicialMap_apply_of_mem_embedComplex_space K₁ _ _ _ hz

theorem simplicialMap_glueSnd {z : E × F × ℝ} (hz : z ∈ (glued₂ K₂ A₂ ψ').space) :
    simplicialMap K₂ (glueEmbed₂ A₂ ψ') (glueSnd E F z) = z :=
  simplicialMap_apply_of_mem_embedComplex_space K₂ _ _ _ hz

theorem glueFst_mem_of_mem_glued₁ {z : E × F × ℝ} (hz : z ∈ (glued₁ K₁ A₁ ψ).space) :
    glueFst E F z ∈ K₁.space :=
  mapsTo_embedComplex K₁ _ _ _ hz

theorem glueSnd_mem_of_mem_glued₂ {z : E × F × ℝ} (hz : z ∈ (glued₂ K₂ A₂ ψ').space) :
    glueSnd E F z ∈ K₂.space :=
  mapsTo_embedComplex K₂ _ _ _ hz

theorem simplicialMap_mem_glued₁ {x : E} (hx : x ∈ K₁.space) :
    simplicialMap K₁ (glueEmbed₁ A₁ ψ) x ∈ (glued₁ K₁ A₁ ψ).space :=
  simplicialMap_mem_embedComplex_space K₁ _ _ _ hx

theorem simplicialMap_mem_glued₂ {y : F} (hy : y ∈ K₂.space) :
    simplicialMap K₂ (glueEmbed₂ A₂ ψ') y ∈ (glued₂ K₂ A₂ ψ').space :=
  simplicialMap_mem_embedComplex_space K₂ _ _ _ hy

theorem glueHeight_nonneg_of_mem_glued₁_face {t : Finset (E × F × ℝ)}
    (ht : t ∈ (glued₁ K₁ A₁ ψ).faces) : ∀ u ∈ t, 0 ≤ glueHeight E F u := by
  obtain ⟨s, -, rfl⟩ := ht
  intro u hu
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hu
  exact glueHeight_glueEmbed₁_nonneg A₁ ψ v

theorem glueHeight_nonpos_of_mem_glued₂_face {t : Finset (E × F × ℝ)}
    (ht : t ∈ (glued₂ K₂ A₂ ψ').faces) : ∀ u ∈ t, glueHeight E F u ≤ 0 := by
  obtain ⟨s, -, rfl⟩ := ht
  intro u hu
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hu
  exact glueHeight_glueEmbed₂_nonpos A₂ ψ' w

theorem glueHeight_nonneg_of_mem_glued₁ {z : E × F × ℝ} (hz : z ∈ (glued₁ K₁ A₁ ψ).space) :
    0 ≤ glueHeight E F z := by
  obtain ⟨t, ht, hzt⟩ := (glued₁ K₁ A₁ ψ).mem_space_iff.mp hz
  exact convexHull_subset_nonneg _ (glueHeight_nonneg_of_mem_glued₁_face K₁ A₁ ψ ht) hzt

theorem glueHeight_nonpos_of_mem_glued₂ {z : E × F × ℝ} (hz : z ∈ (glued₂ K₂ A₂ ψ').space) :
    glueHeight E F z ≤ 0 := by
  obtain ⟨t, ht, hzt⟩ := (glued₂ K₂ A₂ ψ').mem_space_iff.mp hz
  exact convexHull_subset_nonpos _ (glueHeight_nonpos_of_mem_glued₂_face K₂ A₂ ψ' ht) hzt

theorem glueHeight_eq_zero_of_mem {z : E × F × ℝ} (hz₁ : z ∈ (glued₁ K₁ A₁ ψ).space)
    (hz₂ : z ∈ (glued₂ K₂ A₂ ψ').space) : glueHeight E F z = 0 :=
  le_antisymm (glueHeight_nonpos_of_mem_glued₂ K₂ A₂ ψ' hz₂)
    (glueHeight_nonneg_of_mem_glued₁ K₁ A₁ ψ hz₁)

structure IsGlueIso : Prop where
  image₁ : ∀ s ∈ A₁.faces, s.image ψ ∈ A₂.faces
  image₂ : ∀ t ∈ A₂.faces, t.image ψ' ∈ A₁.faces
  left : ∀ s ∈ A₁.faces, ∀ v ∈ s, ψ' (ψ v) = v
  right : ∀ t ∈ A₂.faces, ∀ u ∈ t, ψ (ψ' u) = u

variable {A₁ A₂ ψ ψ'}

theorem IsGlueIso.symm (h : IsGlueIso A₁ A₂ ψ ψ') : IsGlueIso A₂ A₁ ψ' ψ :=
  ⟨h.image₂, h.image₁, h.right, h.left⟩

theorem IsGlueIso.singleton_mem (h : IsGlueIso A₁ A₂ ψ ψ') {v : E} (hv : {v} ∈ A₁.faces) :
    {ψ v} ∈ A₂.faces := by
  have := h.image₁ _ hv
  rwa [Finset.image_singleton] at this

theorem IsGlueIso.image_image_left (h : IsGlueIso A₁ A₂ ψ ψ') {s : Finset E}
    (hs : s ∈ A₁.faces) : (s.image ψ).image ψ' = s := by
  rw [Finset.image_image]
  calc
    s.image (ψ' ∘ ψ) = s.image id := Finset.image_congr fun v hv => h.left s hs v hv
    _ = s := Finset.image_id

theorem IsGlueIso.image_image_right (h : IsGlueIso A₁ A₂ ψ ψ') {t : Finset F}
    (ht : t ∈ A₂.faces) : (t.image ψ').image ψ = t :=
  h.symm.image_image_left ht

theorem image_glueEmbed₁_eq (h : IsGlueIso A₁ A₂ ψ ψ') {s : Finset E} (hs : s ∈ A₁.faces) :
    s.image (glueEmbed₁ A₁ ψ) = (s.image ψ).image (glueEmbed₂ A₂ ψ') := by
  rw [Finset.image_image]
  refine Finset.image_congr fun v hv => ?_
  have hv₁ : {v} ∈ A₁.faces :=
    A₁.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  change glueEmbed₁ A₁ ψ v = glueEmbed₂ A₂ ψ' (ψ v)
  rw [glueEmbed₁, glueEmbed₂, if_pos hv₁, if_pos (h.singleton_mem hv₁), h.left s hs v hv]

theorem image_glueEmbed₂_eq (h : IsGlueIso A₁ A₂ ψ ψ') {t : Finset F} (ht : t ∈ A₂.faces) :
    t.image (glueEmbed₂ A₂ ψ') = (t.image ψ').image (glueEmbed₁ A₁ ψ) := by
  rw [Finset.image_image]
  refine Finset.image_congr fun w hw => ?_
  have hw₂ : {w} ∈ A₂.faces :=
    A₂.down_closed ht (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
  change glueEmbed₂ A₂ ψ' w = glueEmbed₁ A₁ ψ (ψ' w)
  rw [glueEmbed₁, glueEmbed₂, if_pos hw₂, if_pos (h.symm.singleton_mem hw₂), h.right t ht w hw]

theorem exists_face_filter_glued₁
    (hfull₁ : ∀ s ∈ K₁.faces, (∀ v ∈ s, {v} ∈ A₁.faces) → s ∈ A₁.faces)
    {t : Finset (E × F × ℝ)} (ht : t ∈ (glued₁ K₁ A₁ ψ).faces)
    (hne : (t.filter fun u => glueHeight E F u = 0).Nonempty) :
    ∃ s ∈ A₁.faces, t.filter (fun u => glueHeight E F u = 0) = s.image (glueEmbed₁ A₁ ψ) := by
  classical
  obtain ⟨s, hs, rfl⟩ := ht
  rw [Finset.filter_image] at hne ⊢
  have hfilter : (s.filter fun v => glueHeight E F (glueEmbed₁ A₁ ψ v) = 0) =
      s.filter fun v => {v} ∈ A₁.faces :=
    Finset.filter_congr fun v _ => glueHeight_glueEmbed₁_eq_zero_iff A₁ ψ v
  rw [hfilter] at hne ⊢
  refine ⟨_, ?_, rfl⟩
  have hne' : (s.filter fun v => {v} ∈ A₁.faces).Nonempty := by
    obtain ⟨u, hu⟩ := hne
    obtain ⟨v, hv, -⟩ := Finset.mem_image.mp hu
    exact ⟨v, hv⟩
  exact hfull₁ _ (K₁.down_closed hs (Finset.filter_subset _ _) hne')
    fun v hv => (Finset.mem_filter.mp hv).2

theorem filter_mem_glued₂_of_mem_glued₁ (h : IsGlueIso A₁ A₂ ψ ψ') (hA₂ : A₂.faces ⊆ K₂.faces)
    (hfull₁ : ∀ s ∈ K₁.faces, (∀ v ∈ s, {v} ∈ A₁.faces) → s ∈ A₁.faces)
    {t : Finset (E × F × ℝ)} (ht : t ∈ (glued₁ K₁ A₁ ψ).faces)
    (hne : (t.filter fun u => glueHeight E F u = 0).Nonempty) :
    t.filter (fun u => glueHeight E F u = 0) ∈ (glued₂ K₂ A₂ ψ').faces := by
  obtain ⟨s, hs, hst⟩ := exists_face_filter_glued₁ K₁ hfull₁ ht hne
  rw [hst, image_glueEmbed₁_eq h hs]
  exact ⟨_, hA₂ (h.image₁ s hs), rfl⟩

theorem convexHull_inter_subset_glued (h : IsGlueIso A₁ A₂ ψ ψ') (hA₂ : A₂.faces ⊆ K₂.faces)
    (hfull₁ : ∀ s ∈ K₁.faces, (∀ v ∈ s, {v} ∈ A₁.faces) → s ∈ A₁.faces)
    {t₁ t₂ : Finset (E × F × ℝ)} (ht₁ : t₁ ∈ (glued₁ K₁ A₁ ψ).faces)
    (ht₂ : t₂ ∈ (glued₂ K₂ A₂ ψ').faces) :
    convexHull ℝ (t₁ : Set (E × F × ℝ)) ∩ convexHull ℝ (t₂ : Set (E × F × ℝ)) ⊆
      convexHull ℝ ((t₁ : Set (E × F × ℝ)) ∩ (t₂ : Set (E × F × ℝ))) := by
  rintro z ⟨hz₁, hz₂⟩
  have hz₀ : glueHeight E F z = 0 :=
    glueHeight_eq_zero_of_mem K₁ K₂ A₁ A₂ ψ ψ'
      ((glued₁ K₁ A₁ ψ).convexHull_subset_space ht₁ hz₁)
      ((glued₂ K₂ A₂ ψ').convexHull_subset_space ht₂ hz₂)
  have hz₁' := mem_convexHull_filter_of_eq_zero _
    (glueHeight_nonneg_of_mem_glued₁_face K₁ A₁ ψ ht₁) hz₁ hz₀
  have hz₂' := mem_convexHull_filter_of_eq_zero' _
    (glueHeight_nonpos_of_mem_glued₂_face K₂ A₂ ψ' ht₂) hz₂ hz₀
  have ht₁' := filter_mem_glued₂_of_mem_glued₁ K₁ K₂ h hA₂ hfull₁ ht₁
    (nonempty_of_mem_convexHull hz₁')
  have ht₂' := (glued₂ K₂ A₂ ψ').down_closed ht₂ (Finset.filter_subset _ _)
    (nonempty_of_mem_convexHull hz₂')
  refine convexHull_mono ?_ ((glued₂ K₂ A₂ ψ').inter_subset_convexHull ht₁' ht₂' ⟨hz₁', hz₂'⟩)
  exact inter_subset_inter (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    (Finset.coe_subset.mpr (Finset.filter_subset _ _))

noncomputable def gluedComplex (h : IsGlueIso A₁ A₂ ψ ψ') (hA₂ : A₂.faces ⊆ K₂.faces)
    (hfull₁ : ∀ s ∈ K₁.faces, (∀ v ∈ s, {v} ∈ A₁.faces) → s ∈ A₁.faces) :
    Geometry.SimplicialComplex ℝ (E × F × ℝ) where
  faces := (glued₁ K₁ A₁ ψ).faces ∪ (glued₂ K₂ A₂ ψ').faces
  isRelLowerSet_faces :=
    (glued₁ K₁ A₁ ψ).isRelLowerSet_faces.union (glued₂ K₂ A₂ ψ').isRelLowerSet_faces
  indep := by
    rintro t (ht | ht)
    · exact (glued₁ K₁ A₁ ψ).indep ht
    · exact (glued₂ K₂ A₂ ψ').indep ht
  inter_subset_convexHull := by
    rintro t₁ t₂ (ht₁ | ht₁) (ht₂ | ht₂)
    · exact (glued₁ K₁ A₁ ψ).inter_subset_convexHull ht₁ ht₂
    · exact convexHull_inter_subset_glued K₁ K₂ h hA₂ hfull₁ ht₁ ht₂
    · intro z hz
      have := convexHull_inter_subset_glued K₁ K₂ h hA₂ hfull₁ ht₂ ht₁ ⟨hz.2, hz.1⟩
      rwa [inter_comm] at this
    · exact (glued₂ K₂ A₂ ψ').inter_subset_convexHull ht₁ ht₂

theorem mem_gluedComplex_faces_iff (h : IsGlueIso A₁ A₂ ψ ψ') (hA₂ : A₂.faces ⊆ K₂.faces)
    (hfull₁ : ∀ s ∈ K₁.faces, (∀ v ∈ s, {v} ∈ A₁.faces) → s ∈ A₁.faces)
    {t : Finset (E × F × ℝ)} :
    t ∈ (gluedComplex K₁ K₂ h hA₂ hfull₁).faces ↔
      t ∈ (glued₁ K₁ A₁ ψ).faces ∨ t ∈ (glued₂ K₂ A₂ ψ').faces := Iff.rfl

theorem gluedComplex_space (h : IsGlueIso A₁ A₂ ψ ψ') (hA₂ : A₂.faces ⊆ K₂.faces)
    (hfull₁ : ∀ s ∈ K₁.faces, (∀ v ∈ s, {v} ∈ A₁.faces) → s ∈ A₁.faces) :
    (gluedComplex K₁ K₂ h hA₂ hfull₁).space =
      (glued₁ K₁ A₁ ψ).space ∪ (glued₂ K₂ A₂ ψ').space := by
  change ⋃ t ∈ (glued₁ K₁ A₁ ψ).faces ∪ (glued₂ K₂ A₂ ψ').faces,
    convexHull ℝ (t : Set (E × F × ℝ)) = _
  exact biUnion_union _ _ _

theorem gluedComplex_faces_finite [Finite K₁.faces] [Finite K₂.faces]
    (h : IsGlueIso A₁ A₂ ψ ψ') (hA₂ : A₂.faces ⊆ K₂.faces)
    (hfull₁ : ∀ s ∈ K₁.faces, (∀ v ∈ s, {v} ∈ A₁.faces) → s ∈ A₁.faces) :
    (gluedComplex K₁ K₂ h hA₂ hfull₁).faces.Finite :=
  (glued₁_faces_finite K₁ A₁ ψ).union (glued₂_faces_finite K₂ A₂ ψ')

theorem glued₁_space_inter_glued₂_space (h : IsGlueIso A₁ A₂ ψ ψ') (hA₁ : A₁.faces ⊆ K₁.faces)
    (hA₂ : A₂.faces ⊆ K₂.faces)
    (hfull₁ : ∀ s ∈ K₁.faces, (∀ v ∈ s, {v} ∈ A₁.faces) → s ∈ A₁.faces) :
    (glued₁ K₁ A₁ ψ).space ∩ (glued₂ K₂ A₂ ψ').space =
      simplicialMap K₁ (glueEmbed₁ A₁ ψ) '' A₁.space := by
  apply Subset.antisymm
  · rintro z ⟨hz₁, hz₂⟩
    obtain ⟨t₁, ht₁, hzt₁⟩ := (glued₁ K₁ A₁ ψ).mem_space_iff.mp hz₁
    have hz₀ : glueHeight E F z = 0 := glueHeight_eq_zero_of_mem K₁ K₂ A₁ A₂ ψ ψ' hz₁ hz₂
    have hz₁' := mem_convexHull_filter_of_eq_zero _
      (glueHeight_nonneg_of_mem_glued₁_face K₁ A₁ ψ ht₁) hzt₁ hz₀
    obtain ⟨s, hs, hst⟩ :=
      exists_face_filter_glued₁ K₁ hfull₁ ht₁ (nonempty_of_mem_convexHull hz₁')
    rw [hst, ← image_convexHull_simplicialMap K₁ _ (hA₁ hs)
      (glueEmbed₁_injective A₁ ψ).injOn] at hz₁'
    obtain ⟨x, hx, rfl⟩ := hz₁'
    exact ⟨x, A₁.convexHull_subset_space hs hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := A₁.mem_space_iff.mp hx
    have hmem := simplicialMap_mem_convexHull_image K₁ (glueEmbed₁ A₁ ψ) (hA₁ hs) hxs
    refine ⟨(glued₁ K₁ A₁ ψ).convexHull_subset_space ⟨s, hA₁ hs, rfl⟩ hmem, ?_⟩
    rw [image_glueEmbed₁_eq h hs] at hmem
    exact (glued₂ K₂ A₂ ψ').convexHull_subset_space ⟨_, hA₂ (h.image₁ s hs), rfl⟩ hmem

omit [DecidableEq E] [DecidableEq F] in
theorem glueSnd_simplicialMap_of_mem (hA₁ : A₁.faces ⊆ K₁.faces) {x : E} (hx : x ∈ A₁.space) :
    glueSnd E F (simplicialMap K₁ (glueEmbed₁ A₁ ψ) x) = simplicialMap A₁ ψ x := by
  obtain ⟨s, hs, hxs⟩ := A₁.mem_space_iff.mp hx
  rw [simplicialMap_eq_of_mem K₁ _ (hA₁ hs) hxs, simplicialMap_eq_of_mem A₁ ψ hs hxs,
    affineMap_apply_sum_smul_comp _ _ (sum_weights hxs)]
  exact Finset.sum_congr rfl fun v _ => rfl

end GlueData

section GlueMap


variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [DecidableEq E] [DecidableEq F]

variable (K₁ : Geometry.SimplicialComplex ℝ E) (A₁ : Geometry.SimplicialComplex ℝ E) (ψ : E → F)
  (g₁ : E → X) (g₂ : F → X)

open Classical in
noncomputable def gluedMap (z : E × F × ℝ) : X :=
  if z ∈ (glued₁ K₁ A₁ ψ).space then g₁ (glueFst E F z) else g₂ (glueSnd E F z)

omit [TopologicalSpace X] in
theorem gluedMap_of_mem {z : E × F × ℝ} (hz : z ∈ (glued₁ K₁ A₁ ψ).space) :
    gluedMap K₁ A₁ ψ g₁ g₂ z = g₁ (glueFst E F z) := by
  rw [gluedMap, if_pos hz]

omit [TopologicalSpace X] in
theorem gluedMap_of_notMem {z : E × F × ℝ} (hz : z ∉ (glued₁ K₁ A₁ ψ).space) :
    gluedMap K₁ A₁ ψ g₁ g₂ z = g₂ (glueSnd E F z) := by
  rw [gluedMap, if_neg hz]

variable {K₁ A₁ ψ g₁ g₂}

theorem PLPieceIn.exists_glue_of_full [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space X]
    {Y₁ Y₂ : Set X} (T₁ : PLPieceIn E n X Y₁) (T₂ : PLPieceIn F n X Y₂)
    {A₂ : Geometry.SimplicialComplex ℝ F} {ψ' : F → E} (h : IsGlueIso A₁ A₂ ψ ψ')
    (hA₁ : A₁.faces ⊆ T₁.complex.faces) (hA₂ : A₂.faces ⊆ T₂.complex.faces)
    (hfull₁ : ∀ s ∈ T₁.complex.faces, (∀ v ∈ s, {v} ∈ A₁.faces) → s ∈ A₁.faces)
    (hcompat : ∀ x ∈ A₁.space, T₂.map (simplicialMap A₁ ψ x) = T₁.map x)
    (hoverlap : Y₁ ∩ Y₂ = T₁.map '' A₁.space) :
    ∃ T : PLPieceIn (E × F × ℝ) n X (Y₁ ∪ Y₂),
      T.complex = gluedComplex T₁.complex T₂.complex h hA₂ hfull₁ ∧
        T.map = gluedMap T₁.complex A₁ ψ T₁.map T₂.map := by
  have hfin₁ := T₁.finite_faces.to_subtype
  have hfin₂ := T₂.finite_faces.to_subtype
  have hfinL₁ := (glued₁_faces_finite T₁.complex A₁ ψ).to_subtype
  have hfinL₂ := (glued₂_faces_finite T₂.complex A₂ ψ').to_subtype
  have hA₁sub : A₁.space ⊆ T₁.complex.space := space_mono_of_faces_subset hA₁
  have hι₁mem : ∀ x ∈ T₁.complex.space,
      simplicialMap T₁.complex (glueEmbed₁ A₁ ψ) x ∈ (glued₁ T₁.complex A₁ ψ).space :=
    fun x hx => simplicialMap_mem_glued₁ _ _ _ hx
  have hι₂mem : ∀ y ∈ T₂.complex.space,
      simplicialMap T₂.complex (glueEmbed₂ A₂ ψ') y ∈ (glued₂ T₂.complex A₂ ψ').space :=
    fun y hy => simplicialMap_mem_glued₂ _ _ _ hy
  have hπ₁ : ∀ x ∈ T₁.complex.space,
      glueFst E F (simplicialMap T₁.complex (glueEmbed₁ A₁ ψ) x) = x :=
    fun x hx => glueFst_simplicialMap _ _ _ hx
  have hπ₂ : ∀ y ∈ T₂.complex.space,
      glueSnd E F (simplicialMap T₂.complex (glueEmbed₂ A₂ ψ') y) = y :=
    fun y hy => glueSnd_simplicialMap _ _ _ hy
  have hι₁π : ∀ z ∈ (glued₁ T₁.complex A₁ ψ).space,
      simplicialMap T₁.complex (glueEmbed₁ A₁ ψ) (glueFst E F z) = z :=
    fun z hz => simplicialMap_glueFst _ _ _ hz
  have hι₂π : ∀ z ∈ (glued₂ T₂.complex A₂ ψ').space,
      simplicialMap T₂.complex (glueEmbed₂ A₂ ψ') (glueSnd E F z) = z :=
    fun z hz => simplicialMap_glueSnd _ _ _ hz
  have hπ₁mem : ∀ z ∈ (glued₁ T₁.complex A₁ ψ).space, glueFst E F z ∈ T₁.complex.space :=
    fun z hz => glueFst_mem_of_mem_glued₁ _ _ _ hz
  have hπ₂mem : ∀ z ∈ (glued₂ T₂.complex A₂ ψ').space, glueSnd E F z ∈ T₂.complex.space :=
    fun z hz => glueSnd_mem_of_mem_glued₂ _ _ _ hz
  have hinter := glued₁_space_inter_glued₂_space T₁.complex T₂.complex h hA₁ hA₂ hfull₁
  have hLspace := gluedComplex_space T₁.complex T₂.complex h hA₂ hfull₁
  have hg₁ : ∀ z ∈ (glued₁ T₁.complex A₁ ψ).space,
      gluedMap T₁.complex A₁ ψ T₁.map T₂.map z = T₁.map (glueFst E F z) :=
    fun z hz => gluedMap_of_mem _ _ _ _ _ hz
  have hg₂ : ∀ z ∈ (glued₂ T₂.complex A₂ ψ').space,
      gluedMap T₁.complex A₁ ψ T₁.map T₂.map z = T₂.map (glueSnd E F z) := by
    intro z hz
    rcases Classical.em (z ∈ (glued₁ T₁.complex A₁ ψ).space) with hz₁ | hz₁
    · rw [gluedMap_of_mem _ _ _ _ _ hz₁]
      have hz' : z ∈ (glued₁ T₁.complex A₁ ψ).space ∩ (glued₂ T₂.complex A₂ ψ').space :=
        ⟨hz₁, hz⟩
      rw [hinter] at hz'
      obtain ⟨x, hx, rfl⟩ := hz'
      rw [hπ₁ x (hA₁sub hx), glueSnd_simplicialMap_of_mem T₁.complex hA₁ hx, hcompat x hx]
    · exact gluedMap_of_notMem _ _ _ _ _ hz₁
  have hmaps : MapsTo (gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
      (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space (Y₁ ∪ Y₂) := by
    intro z hz
    rw [hLspace] at hz
    rcases Classical.em (z ∈ (glued₁ T₁.complex A₁ ψ).space) with hz₁ | hz₁
    · rw [hg₁ z hz₁]
      exact Or.inl (T₁.bijOn.mapsTo (hπ₁mem z hz₁))
    · have hz₂ : z ∈ (glued₂ T₂.complex A₂ ψ').space := hz.resolve_left hz₁
      rw [hg₂ z hz₂]
      exact Or.inr (T₂.bijOn.mapsTo (hπ₂mem z hz₂))
  have hsurj : SurjOn (gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
      (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space (Y₁ ∪ Y₂) := by
    rintro y (hy | hy)
    · obtain ⟨x, hx, rfl⟩ := T₁.bijOn.surjOn hy
      refine ⟨simplicialMap T₁.complex (glueEmbed₁ A₁ ψ) x, ?_, ?_⟩
      · rw [hLspace]
        exact Or.inl (hι₁mem x hx)
      · rw [hg₁ _ (hι₁mem x hx), hπ₁ x hx]
    · obtain ⟨x, hx, rfl⟩ := T₂.bijOn.surjOn hy
      refine ⟨simplicialMap T₂.complex (glueEmbed₂ A₂ ψ') x, ?_, ?_⟩
      · rw [hLspace]
        exact Or.inr (hι₂mem x hx)
      · rw [hg₂ _ (hι₂mem x hx), hπ₂ x hx]
  have h11 : ∀ z ∈ (glued₁ T₁.complex A₁ ψ).space, ∀ z' ∈ (glued₁ T₁.complex A₁ ψ).space,
      gluedMap T₁.complex A₁ ψ T₁.map T₂.map z = gluedMap T₁.complex A₁ ψ T₁.map T₂.map z' →
      z = z' := by
    intro z hz z' hz' hzz'
    rw [hg₁ z hz, hg₁ z' hz'] at hzz'
    rw [← hι₁π z hz, ← hι₁π z' hz', T₁.bijOn.injOn (hπ₁mem z hz) (hπ₁mem z' hz') hzz']
  have h22 : ∀ z ∈ (glued₂ T₂.complex A₂ ψ').space, ∀ z' ∈ (glued₂ T₂.complex A₂ ψ').space,
      gluedMap T₁.complex A₁ ψ T₁.map T₂.map z = gluedMap T₁.complex A₁ ψ T₁.map T₂.map z' →
      z = z' := by
    intro z hz z' hz' hzz'
    rw [hg₂ z hz, hg₂ z' hz'] at hzz'
    rw [← hι₂π z hz, ← hι₂π z' hz', T₂.bijOn.injOn (hπ₂mem z hz) (hπ₂mem z' hz') hzz']
  have h12 : ∀ z ∈ (glued₁ T₁.complex A₁ ψ).space, ∀ z' ∈ (glued₂ T₂.complex A₂ ψ').space,
      gluedMap T₁.complex A₁ ψ T₁.map T₂.map z = gluedMap T₁.complex A₁ ψ T₁.map T₂.map z' →
      z ∈ (glued₂ T₂.complex A₂ ψ').space := by
    intro z hz z' hz' hzz'
    have hy : gluedMap T₁.complex A₁ ψ T₁.map T₂.map z ∈ Y₁ ∩ Y₂ := by
      refine ⟨?_, ?_⟩
      · rw [hg₁ z hz]
        exact T₁.bijOn.mapsTo (hπ₁mem z hz)
      · rw [hzz', hg₂ z' hz']
        exact T₂.bijOn.mapsTo (hπ₂mem z' hz')
    rw [hoverlap] at hy
    obtain ⟨x, hx, hxz⟩ := hy
    rw [hg₁ z hz] at hxz
    have hxeq : x = glueFst E F z := T₁.bijOn.injOn (hA₁sub hx) (hπ₁mem z hz) hxz
    have hz' : z ∈ simplicialMap T₁.complex (glueEmbed₁ A₁ ψ) '' A₁.space := by
      refine ⟨x, hx, ?_⟩
      rw [hxeq]
      exact hι₁π z hz
    rw [← hinter] at hz'
    exact hz'.2
  have hinj : InjOn (gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
      (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space := by
    intro z hz z' hz' hzz'
    rw [hLspace] at hz hz'
    rcases Classical.em (z ∈ (glued₂ T₂.complex A₂ ψ').space) with hz₂ | hz₂ <;>
      rcases Classical.em (z' ∈ (glued₂ T₂.complex A₂ ψ').space) with hz₂' | hz₂'
    · exact h22 z hz₂ z' hz₂' hzz'
    · exact absurd (h12 z' (hz'.resolve_right hz₂') z hz₂ hzz'.symm) hz₂'
    · exact absurd (h12 z (hz.resolve_right hz₂) z' hz₂' hzz') hz₂
    · exact h11 z (hz.resolve_right hz₂) z' (hz'.resolve_right hz₂') hzz'
  have hbij : BijOn (gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
      (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space (Y₁ ∪ Y₂) :=
    ⟨hmaps, hinj, hsurj⟩
  have hpoly₁ : IsPolyhedron (glued₁ T₁.complex A₁ ψ).space :=
    PiecewiseLinear.isPolyhedron_space (glued₁ T₁.complex A₁ ψ)
  have hpoly₂ : IsPolyhedron (glued₂ T₂.complex A₂ ψ').space :=
    PiecewiseLinear.isPolyhedron_space (glued₂ T₂.complex A₂ ψ')
  have hclosed₁ : IsClosed (glued₁ T₁.complex A₁ ψ).space := hpoly₁.isClosed
  have hclosed₂ : IsClosed (glued₂ T₂.complex A₂ ψ').space := hpoly₂.isClosed
  have hcont : ContinuousOn (gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
      (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space := by
    rw [hLspace]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hclosed₁ hclosed₂
    · exact (T₁.continuousOn.comp continuous_glueFst.continuousOn hπ₁mem).congr hg₁
    · exact (T₂.continuousOn.comp continuous_glueSnd.continuousOn hπ₂mem).congr hg₂
  have hπ₁pl : IsPiecewiseAffineOn (glueFst E F) (glued₁ T₁.complex A₁ ψ).space :=
    (isPiecewiseAffineOn_of_affine (glueFst E F) isOpen_univ).mono_of_isPolyhedron hpoly₁
      (subset_univ _)
  have hπ₂pl : IsPiecewiseAffineOn (glueSnd E F) (glued₂ T₂.complex A₂ ψ').space :=
    (isPiecewiseAffineOn_of_affine (glueSnd E F) isOpen_univ).mono_of_isPolyhedron hpoly₂
      (subset_univ _)
  have hchart : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) X,
      IsPiecewiseAffineOn (e ∘ gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
        ((gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space ∩
          gluedMap T₁.complex A₁ ψ T₁.map T₂.map ⁻¹' e.source) := by
    intro e he
    rw [hLspace, union_inter_distrib_right]
    have hD₁ : IsPiecewiseAffineOn (e ∘ gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
        ((glued₁ T₁.complex A₁ ψ).space ∩ gluedMap T₁.complex A₁ ψ T₁.map T₂.map ⁻¹' e.source) := by
      have h1 := (T₁.isPiecewiseAffineOn_chart e he).comp hπ₁pl
      have heq : (glued₁ T₁.complex A₁ ψ).space ∩
          glueFst E F ⁻¹' (T₁.complex.space ∩ T₁.map ⁻¹' e.source) =
          (glued₁ T₁.complex A₁ ψ).space ∩ gluedMap T₁.complex A₁ ψ T₁.map T₂.map ⁻¹' e.source := by
        ext z
        simp only [mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨hz, -, hz'⟩
          refine ⟨hz, ?_⟩
          rw [hg₁ z hz]
          exact hz'
        · rintro ⟨hz, hz'⟩
          refine ⟨hz, hπ₁mem z hz, ?_⟩
          rw [← hg₁ z hz]
          exact hz'
      rw [heq] at h1
      refine h1.congr fun z hz => ?_
      change e (gluedMap T₁.complex A₁ ψ T₁.map T₂.map z) = e (T₁.map (glueFst E F z))
      rw [hg₁ z hz.1]
    have hD₂ : IsPiecewiseAffineOn (e ∘ gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
        ((glued₂ T₂.complex A₂ ψ').space ∩ gluedMap T₁.complex A₁ ψ T₁.map T₂.map ⁻¹' e.source) :=
            by
      have h1 := (T₂.isPiecewiseAffineOn_chart e he).comp hπ₂pl
      have heq : (glued₂ T₂.complex A₂ ψ').space ∩
          glueSnd E F ⁻¹' (T₂.complex.space ∩ T₂.map ⁻¹' e.source) =
          (glued₂ T₂.complex A₂ ψ').space ∩ gluedMap T₁.complex A₁ ψ T₁.map T₂.map ⁻¹' e.source :=
              by
        ext z
        simp only [mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨hz, -, hz'⟩
          refine ⟨hz, ?_⟩
          rw [hg₂ z hz]
          exact hz'
        · rintro ⟨hz, hz'⟩
          refine ⟨hz, hπ₂mem z hz, ?_⟩
          rw [← hg₂ z hz]
          exact hz'
      rw [heq] at h1
      refine h1.congr fun z hz => ?_
      change e (gluedMap T₁.complex A₁ ψ T₁.map T₂.map z) = e (T₂.map (glueSnd E F z))
      rw [hg₂ z hz.1]
    refine hD₁.union_of_open hD₂ ?_ ?_
    · intro z hz hz'
      refine ⟨(glued₂ T₂.complex A₂ ψ').spaceᶜ, hclosed₂.isOpen_compl,
        fun hz₂ => hz' ⟨hz₂, hz.2⟩, ?_⟩
      rintro w ⟨hw | hw, hw'⟩
      · exact hw
      · exact absurd hw.1 hw'
    · intro z hz hz'
      refine ⟨(glued₁ T₁.complex A₁ ψ).spaceᶜ, hclosed₁.isOpen_compl,
        fun hz₁ => hz' ⟨hz₁, hz.2⟩, ?_⟩
      rintro w ⟨hw | hw, hw'⟩
      · exact absurd hw.1 hw'
      · exact hw
  have hsymm : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) X,
      IsPiecewiseAffineOn (Function.invFunOn (gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
        (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space ∘ e.symm)
        (e.target ∩ e.symm ⁻¹' (Y₁ ∪ Y₂)) := by
    intro e he
    rw [preimage_union, inter_union_distrib_left]
    have hW₁ : IsPiecewiseAffineOn (Function.invFunOn (gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
        (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space ∘ e.symm)
        (e.target ∩ e.symm ⁻¹' Y₁) := by
      have h1 := (isPiecewiseAffineOn_simplicialMap T₁.complex (glueEmbed₁ A₁ ψ)).comp
        (T₁.isPiecewiseAffineOn_chart_symm e he)
      have hsub : e.target ∩ e.symm ⁻¹' Y₁ ⊆
          (Function.invFunOn T₁.map T₁.complex.space ∘ e.symm) ⁻¹' T₁.complex.space :=
        fun y hy => T₁.bijOn.surjOn.mapsTo_invFunOn hy.2
      rw [inter_eq_left.mpr hsub] at h1
      refine h1.congr fun y hy => ?_
      change Function.invFunOn (gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
        (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space (e.symm y) =
        simplicialMap T₁.complex (glueEmbed₁ A₁ ψ)
          (Function.invFunOn T₁.map T₁.complex.space (e.symm y))
      have hx₁ : Function.invFunOn T₁.map T₁.complex.space (e.symm y) ∈ T₁.complex.space :=
        T₁.bijOn.surjOn.mapsTo_invFunOn hy.2
      have hx₁' : T₁.map (Function.invFunOn T₁.map T₁.complex.space (e.symm y)) = e.symm y :=
        T₁.bijOn.invOn_invFunOn.2 hy.2
      have hmem : simplicialMap T₁.complex (glueEmbed₁ A₁ ψ)
          (Function.invFunOn T₁.map T₁.complex.space (e.symm y)) ∈
          (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space := by
        rw [hLspace]
        exact Or.inl (hι₁mem _ hx₁)
      have hgι : gluedMap T₁.complex A₁ ψ T₁.map T₂.map (simplicialMap T₁.complex (glueEmbed₁ A₁ ψ)
          (Function.invFunOn T₁.map T₁.complex.space (e.symm y))) = e.symm y := by
        rw [hg₁ _ (hι₁mem _ hx₁), hπ₁ _ hx₁, hx₁']
      have hz := Function.invFunOn_pos ⟨_, hmem, hgι⟩
      exact hinj hz.1 hmem (hz.2.trans hgι.symm)
    have hW₂ : IsPiecewiseAffineOn (Function.invFunOn (gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
        (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space ∘ e.symm)
        (e.target ∩ e.symm ⁻¹' Y₂) := by
      have h1 := (isPiecewiseAffineOn_simplicialMap T₂.complex (glueEmbed₂ A₂ ψ')).comp
        (T₂.isPiecewiseAffineOn_chart_symm e he)
      have hsub : e.target ∩ e.symm ⁻¹' Y₂ ⊆
          (Function.invFunOn T₂.map T₂.complex.space ∘ e.symm) ⁻¹' T₂.complex.space :=
        fun y hy => T₂.bijOn.surjOn.mapsTo_invFunOn hy.2
      rw [inter_eq_left.mpr hsub] at h1
      refine h1.congr fun y hy => ?_
      change Function.invFunOn (gluedMap T₁.complex A₁ ψ T₁.map T₂.map)
        (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space (e.symm y) =
        simplicialMap T₂.complex (glueEmbed₂ A₂ ψ')
          (Function.invFunOn T₂.map T₂.complex.space (e.symm y))
      have hx₂ : Function.invFunOn T₂.map T₂.complex.space (e.symm y) ∈ T₂.complex.space :=
        T₂.bijOn.surjOn.mapsTo_invFunOn hy.2
      have hx₂' : T₂.map (Function.invFunOn T₂.map T₂.complex.space (e.symm y)) = e.symm y :=
        T₂.bijOn.invOn_invFunOn.2 hy.2
      have hmem : simplicialMap T₂.complex (glueEmbed₂ A₂ ψ')
          (Function.invFunOn T₂.map T₂.complex.space (e.symm y)) ∈
          (gluedComplex T₁.complex T₂.complex h hA₂ hfull₁).space := by
        rw [hLspace]
        exact Or.inr (hι₂mem _ hx₂)
      have hgι : gluedMap T₁.complex A₁ ψ T₁.map T₂.map (simplicialMap T₂.complex (glueEmbed₂ A₂ ψ')
          (Function.invFunOn T₂.map T₂.complex.space (e.symm y))) = e.symm y := by
        rw [hg₂ _ (hι₂mem _ hx₂), hπ₂ _ hx₂, hx₂']
      have hz := Function.invFunOn_pos ⟨_, hmem, hgι⟩
      exact hinj hz.1 hmem (hz.2.trans hgι.symm)
    refine hW₁.union_of_open hW₂ ?_ ?_
    · intro y hy hy'
      refine ⟨e.target ∩ e.symm ⁻¹' Y₂ᶜ, e.continuousOn_symm.isOpen_inter_preimage e.open_target
        T₂.isCompact.isClosed.isOpen_compl, ⟨hy.1, fun h2 => hy' ⟨hy.1, h2⟩⟩, ?_⟩
      rintro w ⟨hw | hw, -, hw'⟩
      · exact hw
      · exact absurd hw.2 hw'
    · intro y hy hy'
      refine ⟨e.target ∩ e.symm ⁻¹' Y₁ᶜ, e.continuousOn_symm.isOpen_inter_preimage e.open_target
        T₁.isCompact.isClosed.isOpen_compl, ⟨hy.1, fun h1 => hy' ⟨hy.1, h1⟩⟩, ?_⟩
      rintro w ⟨hw | hw, -, hw'⟩
      · exact absurd hw.2 hw'
      · exact hw
  exact ⟨⟨gluedComplex T₁.complex T₂.complex h hA₂ hfull₁,
    gluedComplex_faces_finite T₁.complex T₂.complex h hA₂ hfull₁,
    gluedMap T₁.complex A₁ ψ T₁.map T₂.map, hbij, hcont, hchart, hsymm⟩, rfl, rfl⟩

theorem PLPieceIn.glue_of_full [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space X]
    {Y₁ Y₂ : Set X} (T₁ : PLPieceIn E n X Y₁) (T₂ : PLPieceIn F n X Y₂)
    {A₂ : Geometry.SimplicialComplex ℝ F} {ψ' : F → E} (h : IsGlueIso A₁ A₂ ψ ψ')
    (hA₁ : A₁.faces ⊆ T₁.complex.faces) (hA₂ : A₂.faces ⊆ T₂.complex.faces)
    (hfull₁ : ∀ s ∈ T₁.complex.faces, (∀ v ∈ s, {v} ∈ A₁.faces) → s ∈ A₁.faces)
    (hcompat : ∀ x ∈ A₁.space, T₂.map (simplicialMap A₁ ψ x) = T₁.map x)
    (hoverlap : Y₁ ∩ Y₂ = T₁.map '' A₁.space) :
    Nonempty (PLPieceIn (E × F × ℝ) n X (Y₁ ∪ Y₂)) := by
  obtain ⟨T, -, -⟩ := T₁.exists_glue_of_full T₂ h hA₁ hA₂ hfull₁ hcompat hoverlap
  exact ⟨T⟩

end GlueMap

theorem mem_faces_of_mem_relDerived_of_forall_singleton_mem {K L L' : Geometry.SimplicialComplex ℝ
    E}
    {c : Finset E → E} (hL : L.faces ⊆ K.faces) (hL' : IsSubdivision L' L)
    (hc : ∀ s ∈ K.faces, c s ∈ openSimplex s) [DecidableEq E] {f : Finset E}
    (hf : f ∈ (relDerived hL hL' hc).faces) (hv : ∀ v ∈ f, {v} ∈ L'.faces) : f ∈ L'.faces := by
  obtain ⟨τ, d, hrel, rfl⟩ := (mem_relDerived_faces_iff hL hL' hc).mp hf
  have hd : d = ∅ := by
    by_contra hne
    obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hcs : c s ∈ L'.space :=
      L'.convexHull_subset_space
        (hv (c s) (Finset.mem_union_right _ (Finset.mem_image_of_mem c hs)))
        (subset_convexHull ℝ _ (by simp))
    rw [hL'.space_eq] at hcs
    exact c_notMem_space hL hc (hrel.flag.mem_faces hs) (hrel.notMem s hs) hcs
  subst hd
  rw [Finset.image_empty, Finset.union_empty]
  rcases hrel.base with h0 | h0
  · rcases hrel.nonempty with hne | hne
    · exact absurd h0 hne.ne_empty
    · exact absurd hne Finset.not_nonempty_empty
  · exact h0

theorem PLPieceIn.glue {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [DecidableEq E] [DecidableEq F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space X]
    {Y₁ Y₂ : Set X} (T₁ : PLPieceIn E n X Y₁) (T₂ : PLPieceIn F n X Y₂)
    {A₁ : Geometry.SimplicialComplex ℝ E} {A₂ : Geometry.SimplicialComplex ℝ F}
    {ψ : E → F} {ψ' : F → E} (h : IsGlueIso A₁ A₂ ψ ψ')
    (hA₁ : A₁.faces ⊆ T₁.complex.faces) (hA₂ : A₂.faces ⊆ T₂.complex.faces)
    (hcompat : ∀ x ∈ A₁.space, T₂.map (simplicialMap A₁ ψ x) = T₁.map x)
    (hoverlap : Y₁ ∩ Y₂ = T₁.map '' A₁.space) :
    Nonempty (PLPieceIn (E × F × ℝ) n X (Y₁ ∪ Y₂)) := by
  have hfin₁ := T₁.finite_faces.to_subtype
  have hfinA₁ := (T₁.finite_faces.subset hA₁).to_subtype
  have hc := centroid_mem_openSimplex_of_mem_faces T₁.complex
  let T₁' := T₁.subdivide (relDerived hA₁ (IsSubdivision.refl A₁) hc)
    (relDerived_isSubdivision hA₁ (IsSubdivision.refl A₁) hc)
    (relDerived_faces_finite hA₁ (IsSubdivision.refl A₁) hc)
  exact T₁'.glue_of_full T₂ h (faces_subset_relDerived hA₁ (IsSubdivision.refl A₁) hc) hA₂
    (fun s hs hv => mem_faces_of_mem_relDerived_of_forall_singleton_mem hA₁
      (IsSubdivision.refl A₁) hc hs hv) hcompat hoverlap

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_Gluing

section Mod_RelativeSubdivision
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem regularNeighborhoodIn_space_subset_of_isSubdivision
    {K R : Geometry.SimplicialComplex ℝ E} (hR : IsSubdivision R K) (A : Set E) :
    (regularNeighborhoodIn R A).space ⊆ (regularNeighborhoodIn K A).space := by
  intro x hx
  obtain ⟨s, ⟨_, t, ht, hst, y, hyt, hyA⟩, hxs⟩ := (regularNeighborhoodIn R A).mem_space_iff.mp hx
  obtain ⟨u, hu, htu⟩ := hR.exists_face_subset ht
  exact (regularNeighborhoodIn K A).convexHull_subset_space
    ⟨hu, u, hu, Finset.Subset.refl u, y, htu hyt, hyA⟩
      (htu (convexHull_mono (Finset.coe_subset.mpr hst) hxs))

theorem exists_isSubdivision_extension_of_disjoint_with_face_control
    {K A B : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hA : A.faces ⊆ K.faces) (hB : B.faces ⊆ K.faces) (hAB : Disjoint A.space B.space)
    {B' : Geometry.SimplicialComplex ℝ E} [Finite B'.faces] (hB' : IsSubdivision B' B) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      A.faces ⊆ R.faces ∧ B'.faces ⊆ R.faces ∧
        (∀ s ∈ R.faces, (∀ v ∈ s, {v} ∈ B'.faces) → s ∈ B'.faces) ∧
          ∀ s ∈ R.faces, s ∈ B'.faces ∨ ∃ t ∈ K.faces, t ∉ B.faces ∧
            convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  classical
  let H := unionComplex A B (fun _ hs _ ht => K.inter_subset_convexHull (hA hs) (hB ht))
  have hAB' : Disjoint A.space B'.space := hB'.space_eq.symm ▸ hAB
  have hcross : ∀ s ∈ A.faces, ∀ t ∈ B'.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
    rintro s hs t ht x ⟨hxs, hxt⟩
    exact (Set.disjoint_left.mp hAB' (A.convexHull_subset_space hs hxs)
      (B'.convexHull_subset_space ht hxt)).elim
  let H' := unionComplex A B' hcross
  have hHK : H.faces ⊆ K.faces := fun _ hs => hs.elim (fun h => hA h) (fun h => hB h)
  have hH' : IsSubdivision H' H := by
    refine ⟨?_, ?_⟩
    · exact (unionComplex_space A B' hcross).trans
        ((congrArg (A.space ∪ ·) hB'.space_eq).trans (unionComplex_space A B _).symm)
    · rintro s (hs | hs)
      · exact ⟨s, Or.inl hs, Subset.refl _⟩
      · obtain ⟨t, ht, hst⟩ := hB'.exists_face_subset hs
        exact ⟨t, Or.inr ht, hst⟩
  have hfinA := (Set.toFinite K.faces).subset hA
  have := (unionComplex_faces_finite A B' hcross hfinA (Set.toFinite _)).to_subtype
  let R := relDerived hHK hH' (centroid_mem_openSimplex_of_mem_faces K)
  have hHR : H'.faces ⊆ R.faces := faces_subset_relDerived _ _ _
  refine ⟨R, relDerived_isSubdivision _ _ _, relDerived_faces_finite _ _ _,
    fun _ hs => hHR (Or.inl hs), fun _ hs => hHR (Or.inr hs), ?_, ?_⟩
  · intro s hs hv
    have hsH := mem_faces_of_mem_relDerived_of_forall_singleton_mem hHK hH'
      (centroid_mem_openSimplex_of_mem_faces K) hs (fun v hvs => Or.inr (hv v hvs))
    rcases hsH with hsA | hsB
    · obtain ⟨v, hvs⟩ := A.nonempty_of_mem_faces hsA
      exact (Set.disjoint_left.mp hAB' (A.convexHull_subset_space hsA (subset_convexHull ℝ _ hvs))
        (B'.convexHull_subset_space (hv v hvs) (subset_convexHull ℝ _ (by simp)))).elim
    · exact hsB
  · rintro s ⟨τ, d, h, rfl⟩
    rcases d.eq_empty_or_nonempty with hd | hd
    · subst hd
      rw [Finset.image_empty, Finset.union_empty]
      rcases h.base with hτ | hτ
      · have hne := h.nonempty.resolve_right Finset.not_nonempty_empty
        simp [hτ] at hne
      · rcases hτ with hτA | hτB
        · right
          refine ⟨τ, hA hτA, ?_, Subset.refl _⟩
          intro hτB
          obtain ⟨v, hv⟩ := A.nonempty_of_mem_faces hτA
          exact Set.disjoint_left.mp hAB (A.convexHull_subset_space hτA (subset_convexHull ℝ _ hv))
            (B.convexHull_subset_space hτB (subset_convexHull ℝ _ hv))
        · exact Or.inl hτB
    · obtain ⟨t, ht, htop⟩ := h.flag.exists_top hd
      exact Or.inr ⟨t, h.flag.mem_faces ht, fun htB => h.notMem t ht (Or.inr htB),
        convexHull_min (h.points_subset (centroid_mem_openSimplex_of_mem_faces K) ht htop)
          (convex_convexHull ℝ _)⟩

theorem exists_isSubdivision_extension_of_disjoint
    {K A B : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hA : A.faces ⊆ K.faces) (hB : B.faces ⊆ K.faces) (hAB : Disjoint A.space B.space)
    {B' : Geometry.SimplicialComplex ℝ E} [Finite B'.faces] (hB' : IsSubdivision B' B) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      A.faces ⊆ R.faces ∧ B'.faces ⊆ R.faces ∧
        ∀ s ∈ R.faces, (∀ v ∈ s, {v} ∈ B'.faces) → s ∈ B'.faces := by
  obtain ⟨R, hR, hfin, hAR, hB'R, hfull, -⟩ :=
    exists_isSubdivision_extension_of_disjoint_with_face_control hA hB hAB hB'
  exact ⟨R, hR, hfin, hAR, hB'R, hfull⟩

theorem subset_restrict_compl_space_of_disjoint_regularNeighborhoodIn
    (K A : Geometry.SimplicialComplex ℝ E) {Q : Set E} (hQK : Q ⊆ K.space)
    (hdis : Disjoint (regularNeighborhoodIn K A.space).space Q) :
    Q ⊆ (restrict K A.spaceᶜ).space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp (hQK hx)
  refine (restrict K A.spaceᶜ).convexHull_subset_space ⟨hs, fun y hys hyA => ?_⟩ hxs
  apply Set.disjoint_left.mp hdis ?_ hx
  exact (regularNeighborhoodIn K A.space).convexHull_subset_space
    ⟨hs, s, hs, Finset.Subset.refl s, y, hys, hyA⟩ hxs

theorem exists_isSubdivision_restrict_space_preserving_subcomplex [FiniteDimensional ℝ E]
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hA : A.faces ⊆ K.faces)
    {Q : Set E} (hQ : IsPolyhedron Q) (hQK : Q ⊆ K.space)
    (hdis : Disjoint (regularNeighborhoodIn K A.space).space Q) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      A.faces ⊆ R.faces ∧ (restrict R Q).space = Q := by
  classical
  let B := restrict K A.spaceᶜ
  have := (restrict_faces_finite K A.spaceᶜ).to_subtype
  have hQB := subset_restrict_compl_space_of_disjoint_regularNeighborhoodIn K A hQK hdis
  obtain ⟨B', hB', hfinB', hQ'⟩ := exists_isSubdivision_restrict_space B hQ hQB
  have := hfinB'.to_subtype
  have hAB : Disjoint A.space B.space := by
    rw [Set.disjoint_left]
    exact fun x hx hxb => restrict_space_subset K A.spaceᶜ hxb hx
  obtain ⟨R, hR, hfinR, hAR, hB'R, -⟩ :=
    exists_isSubdivision_extension_of_disjoint hA (restrict_faces_subset K A.spaceᶜ) hAB hB'
  refine ⟨R, hR, hfinR, hAR, Subset.antisymm (restrict_space_subset R Q) ?_⟩
  intro x hx
  obtain ⟨s, hs, hxs⟩ := (restrict B' Q).mem_space_iff.mp (hQ'.symm ▸ hx)
  exact (restrict R Q).convexHull_subset_space ⟨hB'R hs.1, hs.2⟩ hxs

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_RelativeSubdivision

section Mod_SubdivisionTransport
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Inverse

variable [DecidableEq E] [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E) (φ : E → F)
  (hind : ∀ σ ∈ K.faces, AffineIndependent ℝ ((↑) : {u // u ∈ σ.image φ} → F))
  (hinj : InjOn (simplicialMap K φ) K.space)

theorem exists_isGlueIso_simplicialImage :
    ∃ φ' : F → E, IsGlueIso K (simplicialImage K φ hind hinj) φ φ' := by
  let V : Set E := {v | {v} ∈ K.faces}
  have hV : ∀ v ∈ V, v ∈ K.space := fun v hv =>
    K.convexHull_subset_space hv (subset_convexHull ℝ _ (by simp))
  have hφV : InjOn φ V := by
    intro v hv w hw hvw
    refine hinj (hV v hv) (hV w hw) ?_
    rw [simplicialMap_vertex K φ hv, simplicialMap_vertex K φ hw, hvw]
  have hmemV : ∀ σ ∈ K.faces, ∀ v ∈ σ, v ∈ V := fun σ hσ v hv =>
    K.down_closed hσ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hψφ : ∀ σ ∈ K.faces, ∀ v ∈ σ, Function.invFunOn φ V (φ v) = v := fun σ hσ v hv =>
    hφV.leftInvOn_invFunOn (hmemV σ hσ v hv)
  refine ⟨Function.invFunOn φ V, fun σ hσ => ⟨σ, hσ, rfl⟩, ?_, hψφ, ?_⟩
  · rintro t ⟨σ, hσ, rfl⟩
    rw [Finset.image_image]
    have : σ.image (Function.invFunOn φ V ∘ φ) = σ.image id :=
      Finset.image_congr fun v hv => hψφ σ hσ v hv
    rw [this, Finset.image_id]
    exact hσ
  · rintro t ⟨σ, hσ, rfl⟩ u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    rw [hψφ σ hσ v hv]

end Inverse

section Transport

variable [DecidableEq E] [DecidableEq F] {A : Geometry.SimplicialComplex ℝ E}
  {B : Geometry.SimplicialComplex ℝ F} {φ : E → F} {φ' : F → E}

theorem IsGlueIso.simplicialMap_simplicialMap_left (h : IsGlueIso A B φ φ') {x : E}
    (hx : x ∈ A.space) : simplicialMap B φ' (simplicialMap A φ x) = x :=
  simplicialMap_simplicialMap A B φ φ' h.image₁ h.left hx

theorem IsGlueIso.simplicialMap_simplicialMap_right (h : IsGlueIso A B φ φ') {y : F}
    (hy : y ∈ B.space) : simplicialMap A φ (simplicialMap B φ' y) = y :=
  simplicialMap_simplicialMap B A φ' φ h.image₂ h.right hy

theorem IsGlueIso.mapsTo_left (h : IsGlueIso A B φ φ') :
    MapsTo (simplicialMap A φ) A.space B.space :=
  simplicialMap_mapsTo A B φ h.image₁

theorem IsGlueIso.mapsTo_right (h : IsGlueIso A B φ φ') :
    MapsTo (simplicialMap B φ') B.space A.space :=
  simplicialMap_mapsTo B A φ' h.image₂

theorem IsGlueIso.bijOn_left (h : IsGlueIso A B φ φ') :
    BijOn (simplicialMap A φ) A.space B.space :=
  InvOn.bijOn ⟨fun _ hx => h.simplicialMap_simplicialMap_left hx,
    fun _ hy => h.simplicialMap_simplicialMap_right hy⟩ h.mapsTo_left h.mapsTo_right

theorem IsGlueIso.bijOn_right (h : IsGlueIso A B φ φ') :
    BijOn (simplicialMap B φ') B.space A.space :=
  InvOn.bijOn ⟨fun _ hy => h.simplicialMap_simplicialMap_right hy,
    fun _ hx => h.simplicialMap_simplicialMap_left hx⟩ h.mapsTo_right h.mapsTo_left

theorem IsGlueIso.image_left (h : IsGlueIso A B φ φ') :
    simplicialMap A φ '' A.space = B.space :=
  h.bijOn_left.image_eq

theorem IsGlueIso.image_right (h : IsGlueIso A B φ φ') :
    simplicialMap B φ' '' B.space = A.space :=
  h.bijOn_right.image_eq

theorem IsGlueIso.injOn_right (h : IsGlueIso A B φ φ') : InjOn (simplicialMap B φ') B.space :=
  h.bijOn_right.injOn

theorem IsGlueIso.trans {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [DecidableEq G]
    {C : Geometry.SimplicialComplex ℝ G} {ψ : F → G} {ψ' : G → F}
    (h : IsGlueIso A B φ φ') (h' : IsGlueIso B C ψ ψ') :
    IsGlueIso A C (ψ ∘ φ) (φ' ∘ ψ') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [← Finset.image_image]
    exact h'.image₁ _ (h.image₁ s hs)
  · intro s hs
    rw [← Finset.image_image]
    exact h.image₂ _ (h'.image₂ s hs)
  · intro s hs v hv
    simp only [Function.comp_apply]
    rw [h'.left _ (h.image₁ s hs) (φ v) (Finset.mem_image_of_mem φ hv), h.left s hs v hv]
  · intro s hs v hv
    simp only [Function.comp_apply]
    rw [h.right _ (h'.image₂ s hs) (ψ' v) (Finset.mem_image_of_mem ψ' hv), h'.right s hs v hv]

theorem IsGlueIso.simplicialMap_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h : IsGlueIso A B φ φ') (ψ : F → G) {x : E} (hx : x ∈ A.space) :
    simplicialMap B ψ (simplicialMap A φ x) = simplicialMap A (ψ ∘ φ) x := by
  obtain ⟨s, hs, hxs⟩ := A.mem_space_iff.mp hx
  have hinj : ∀ v ∈ s, ∀ w ∈ s, φ v = φ w → v = w := by
    intro v hv w hw hvw
    rw [← h.left s hs v hv, ← h.left s hs w hw, hvw]
  let μ : F → ℝ := weights s x ∘ φ'
  have hμ (v : E) (hv : v ∈ s) : μ (φ v) = weights s x v :=
    congrArg (weights s x) (h.left s hs v hv)
  have hsum : ∑ v ∈ s.image φ, μ v = 1 := by
    rw [Finset.sum_image hinj]
    exact (Finset.sum_congr rfl fun v hv => hμ v hv).trans (sum_weights hxs)
  have hvec : ∑ v ∈ s.image φ, μ v • v = simplicialMap A φ x := by
    rw [Finset.sum_image hinj, simplicialMap_eq_of_mem A φ hs hxs]
    exact Finset.sum_congr rfl fun v hv => by rw [hμ v hv]
  have hmem := simplicialMap_mem_convexHull_image A φ hs hxs
  rw [simplicialMap_eq_of_mem B ψ (h.image₁ s hs) hmem,
    simplicialMap_eq_of_mem A (ψ ∘ φ) hs hxs, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun v hv => by
    rw [weights_eq (B.indep (h.image₁ s hs)) hmem hsum hvec _ (Finset.mem_image_of_mem φ hv), hμ v
        hv]
    rfl

theorem IsGlueIso.faces_eq_simplicialImageFaces (h : IsGlueIso A B φ φ') :
    B.faces = simplicialImageFaces A φ := by
  ext t
  constructor
  · intro ht
    refine ⟨t.image φ', h.image₂ t ht, ?_⟩
    rw [Finset.image_image]
    have heq : t.image (φ ∘ φ') = t.image id :=
      Finset.image_congr fun v hv => h.right t ht v hv
    rw [heq, Finset.image_id]
  · rintro ⟨s, hs, rfl⟩
    exact h.image₁ s hs

theorem IsGlueIso.exists_subcomplex (h : IsGlueIso A B φ φ')
    (C : Geometry.SimplicialComplex ℝ E) (hC : C.faces ⊆ A.faces) :
    ∃ D : Geometry.SimplicialComplex ℝ F, D.faces ⊆ B.faces ∧ IsGlueIso C D φ φ' := by
  have hCB : simplicialImageFaces C φ ⊆ B.faces := by
    rintro t ⟨s, hs, rfl⟩
    exact h.image₁ s (hC hs)
  let D : Geometry.SimplicialComplex ℝ F :=
    { faces := simplicialImageFaces C φ
      isRelLowerSet_faces := simplicialImageFaces_isRelLowerSet C φ
      indep := fun hs => B.indep (hCB hs)
      inter_subset_convexHull := fun hs ht => B.inter_subset_convexHull (hCB hs) (hCB ht) }
  refine ⟨D, hCB, fun s hs => ⟨s, hs, rfl⟩, ?_,
    fun s hs v hv => h.left s (hC hs) v hv, fun s hs v hv => h.right s (hCB hs) v hv⟩
  rintro t ⟨s, hs, rfl⟩
  rw [Finset.image_image]
  have heq : s.image (φ' ∘ φ) = s.image id :=
    Finset.image_congr fun v hv => h.left s (hC hs) v hv
  rwa [heq, Finset.image_id]

theorem IsGlueIso.image_regularNeighborhoodIn (h : IsGlueIso A B φ φ') {C : Set E}
    (hCA : C ⊆ A.space) :
    simplicialMap A φ '' (regularNeighborhoodIn A C).space =
      (regularNeighborhoodIn B (simplicialMap A φ '' C)).space := by
  apply Subset.antisymm
  · rintro z ⟨x, hx, rfl⟩
    obtain ⟨s, ⟨_, t, ht, hst, y, hyt, hyC⟩, hxs⟩ := (regularNeighborhoodIn A C).mem_space_iff.mp hx
    have hxt := convexHull_mono (Finset.coe_subset.mpr hst) hxs
    exact (regularNeighborhoodIn B (simplicialMap A φ '' C)).convexHull_subset_space
      ⟨h.image₁ t ht, t.image φ, h.image₁ t ht, Finset.Subset.refl _,
        simplicialMap A φ y, simplicialMap_mem_convexHull_image A φ ht hyt, y, hyC, rfl⟩
      (simplicialMap_mem_convexHull_image A φ ht hxt)
  · intro z hz
    obtain ⟨s, ⟨_, t, ht, hst, y, hyt, hyC⟩, hzs⟩ :=
      (regularNeighborhoodIn B (simplicialMap A φ '' C)).mem_space_iff.mp hz
    have hzt := convexHull_mono (Finset.coe_subset.mpr hst) hzs
    obtain ⟨u, hu, rfl⟩ := h.faces_eq_simplicialImageFaces.subset ht
    have himage := image_convexHull_simplicialMap A φ hu
      (injOn_of_injOn_simplicialMap A φ h.bijOn_left.injOn hu)
    obtain ⟨x, hxu, hfx⟩ := himage.symm.subset hzt
    obtain ⟨w, hwu, hfw⟩ := himage.symm.subset hyt
    obtain ⟨a, ha, hfa⟩ := hyC
    have haw : a = w := h.bijOn_left.injOn (hCA ha) (A.convexHull_subset_space hu hwu)
      (hfa.trans hfw.symm)
    exact ⟨x, (regularNeighborhoodIn A C).convexHull_subset_space
      ⟨hu, u, hu, Finset.Subset.refl u, w, hwu, haw ▸ ha⟩ hxu, hfx⟩

theorem IsGlueIso.exists_isSubdivision [FiniteDimensional ℝ F] (h : IsGlueIso A B φ φ')
    (B₂ : Geometry.SimplicialComplex ℝ F) (hB₂ : IsSubdivision B₂ B) [Finite B₂.faces] :
    ∃ A₂ : Geometry.SimplicialComplex ℝ E, IsSubdivision A₂ A ∧ A₂.faces.Finite ∧
      IsGlueIso A₂ B₂ (simplicialMap A φ) (simplicialMap B φ') := by
  have haff : ∀ t ∈ B₂.faces, ∃ Af : F →ᵃ[ℝ] E,
      EqOn (simplicialMap B φ') Af (convexHull ℝ (t : Set F)) := fun t ht => by
    obtain ⟨t', ht', htt'⟩ := hB₂.exists_face_subset ht
    obtain ⟨Af, hAf⟩ := exists_affineMap_eqOn_simplicialMap B φ' ht'
    exact ⟨Af, hAf.mono htt'⟩
  have hsimp : EqOn (simplicialMap B₂ (simplicialMap B φ')) (simplicialMap B φ') B₂.space :=
    simplicialMap_eq_of_forall_affineOn B₂ _ haff
  have hinjB : InjOn (simplicialMap B φ') B₂.space := by
    rw [hB₂.space_eq]
    exact h.injOn_right
  have hinj : InjOn (simplicialMap B₂ (simplicialMap B φ')) B₂.space :=
    fun y hy y' hy' hyy' => hinjB hy hy' (by rw [← hsimp hy, ← hsimp hy']; exact hyy')
  have hind : ∀ t ∈ B₂.faces,
      AffineIndependent ℝ ((↑) : {u // u ∈ t.image (simplicialMap B φ')} → E) := fun t ht => by
    obtain ⟨Af, hAf⟩ := haff t ht
    have himg : t.image (simplicialMap B φ') = t.image Af :=
      Finset.image_congr fun u hu => hAf (subset_convexHull ℝ _ hu)
    rw [himg]
    refine affineIndependent_image_of_injOn_convexHull Af (B₂.indep ht) fun y hy y' hy' hyy' =>
      hinjB (B₂.convexHull_subset_space ht hy) (B₂.convexHull_subset_space ht hy') ?_
    rw [hAf hy, hAf hy']
    exact hyy'
  have hmemB : ∀ t ∈ B₂.faces, ∀ u ∈ t, u ∈ B.space := fun t ht u hu =>
    hB₂.space_eq ▸ B₂.convexHull_subset_space ht (subset_convexHull ℝ _ (Finset.mem_coe.mpr hu))
  refine ⟨simplicialImage B₂ (simplicialMap B φ') hind hinj, ⟨?_, ?_⟩,
    simplicialImage_faces_finite _ _ _ _, ?_, ?_, ?_, ?_⟩
  · rw [simplicialImage_space, hsimp.image_eq, hB₂.space_eq, h.image_right]
  · rintro s ⟨t, ht, rfl⟩
    obtain ⟨t', ht', htt'⟩ := hB₂.exists_face_subset ht
    refine ⟨t'.image φ', h.image₂ t' ht', ?_⟩
    rw [← image_convexHull_simplicialMap B₂ _ ht (injOn_of_injOn_simplicialMap B₂ _ hinj ht),
      ← image_convexHull_simplicialMap B φ' ht'
        (injOn_of_injOn_simplicialMap B φ' h.injOn_right ht')]
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, htt' hy, (hsimp (B₂.convexHull_subset_space ht hy)).symm⟩
  · rintro s ⟨t, ht, rfl⟩
    rw [Finset.image_image]
    have himg : t.image (simplicialMap A φ ∘ simplicialMap B φ') = t.image id :=
      Finset.image_congr fun u hu => h.simplicialMap_simplicialMap_right (hmemB t ht u hu)
    rw [himg, Finset.image_id]
    exact ht
  · intro t ht
    exact ⟨t, ht, rfl⟩
  · rintro s ⟨t, ht, rfl⟩ v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    rw [h.simplicialMap_simplicialMap_right (hmemB t ht u hu)]
  · intro t ht u hu
    exact h.simplicialMap_simplicialMap_right (hmemB t ht u hu)

end Transport

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_SubdivisionTransport

section Mod_RelativeGluing
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Neighborhood

variable [DecidableEq E] [DecidableEq F]

theorem glueHeight_eq_one_of_mem_glued₁ {B A : Geometry.SimplicialComplex ℝ E}
    (hdis : Disjoint B.space A.space) (ψ : E → F) {z : E × F × ℝ}
    (hz : z ∈ (glued₁ B A ψ).space) : glueHeight E F z = 1 := by
  obtain ⟨s, ⟨t, ht, rfl⟩, hz⟩ := (glued₁ B A ψ).mem_space_iff.mp hz
  have hvert : ∀ v ∈ t.image (glueEmbed₁ A ψ), glueHeight E F v = 1 := by
    rintro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have hxA : {x} ∉ A.faces := fun hh => Set.disjoint_left.mp hdis
      (B.convexHull_subset_space ht (subset_convexHull ℝ _ hx))
      (A.convexHull_subset_space hh (subset_convexHull ℝ _ (by simp)))
    simp only [glueEmbed₁, glueHeight, LinearMap.comp_apply, LinearMap.snd_apply, if_neg hxA]
  obtain ⟨w, _, hw, rfl⟩ := mem_convexHull_iff_exists_weights.mp hz
  rw [map_sum]
  calc
    _ = ∑ v ∈ t.image (glueEmbed₁ A ψ), w v := Finset.sum_congr rfl fun v hv => by
      rw [map_smul, hvert v hv, smul_eq_mul, mul_one]
    _ = 1 := hw

theorem regularNeighborhoodIn_gluedComplex_subset
    (K₁ A₁ B : Geometry.SimplicialComplex ℝ E) (K₂ A₂ : Geometry.SimplicialComplex ℝ F)
    {ψ : E → F} {ψ' : F → E} (h : IsGlueIso A₁ A₂ ψ ψ')
    (hA₂ : A₂.faces ⊆ K₂.faces)
    (hfull : ∀ s ∈ K₁.faces, (∀ v ∈ s, {v} ∈ A₁.faces) → s ∈ A₁.faces)
    (hdis : Disjoint B.space A₁.space) :
    (regularNeighborhoodIn (gluedComplex K₁ K₂ h hA₂ hfull) (glued₁ B A₁ ψ).space).space ⊆
      (glued₁ K₁ A₁ ψ).space ∩ (glueFst E F) ⁻¹' (regularNeighborhoodIn K₁ B.space).space := by
  intro z hz
  obtain ⟨s, ⟨_, t, ht, hst, y, hyt, hyB⟩, hzs⟩ :=
    (regularNeighborhoodIn (gluedComplex K₁ K₂ h hA₂ hfull) (glued₁ B A₁ ψ).space).mem_space_iff.mp
        hz
  have hzt := convexHull_mono (Finset.coe_subset.mpr hst) hzs
  rcases ht with ht | ht
  · have hzG := (glued₁ K₁ A₁ ψ).convexHull_subset_space ht hzt
    refine ⟨hzG, ?_⟩
    obtain ⟨u, hu, rfl⟩ := ht
    have hpre (x : E × F × ℝ)
        (hx : x ∈ convexHull ℝ ((u.image (glueEmbed₁ A₁ ψ) : Finset (E × F × ℝ)) : Set (E × F × ℝ)))
            :
        glueFst E F x ∈ convexHull ℝ (u : Set E) := by
      rw [← image_convexHull_simplicialMap K₁ _ hu (glueEmbed₁_injective A₁ ψ).injOn] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      rwa [glueFst_simplicialMap K₁ A₁ ψ (K₁.convexHull_subset_space hu ha)]
    exact (regularNeighborhoodIn K₁ B.space).convexHull_subset_space
      ⟨hu, u, hu, Finset.Subset.refl u, glueFst E F y, hpre y hyt,
        glueFst_mem_of_mem_glued₁ B A₁ ψ hyB⟩ (hpre z hzt)
  · have hnonpos := glueHeight_nonpos_of_mem_glued₂ K₂ A₂ ψ'
      ((glued₂ K₂ A₂ ψ').convexHull_subset_space ht hyt)
    rw [glueHeight_eq_one_of_mem_glued₁ hdis ψ hyB] at hnonpos
    exact (not_le_of_gt zero_lt_one hnonpos).elim

end Neighborhood

theorem PLPieceIn.exists_glue_with_regularNeighborhood {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [DecidableEq E] [DecidableEq F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space X]
    {Y₁ Y₂ : Set X} (T₁ : PLPieceIn E n X Y₁) (T₂ : PLPieceIn F n X Y₂)
    {A₁ : Geometry.SimplicialComplex ℝ E} {A₂ : Geometry.SimplicialComplex ℝ F}
    {ψ : E → F} {ψ' : F → E} (h : IsGlueIso A₁ A₂ ψ ψ')
    (hA₁ : A₁.faces ⊆ T₁.complex.faces) (hA₂ : A₂.faces ⊆ T₂.complex.faces)
    (hcompat : ∀ x ∈ A₁.space, T₂.map (simplicialMap A₁ ψ x) = T₁.map x)
    (hoverlap : Y₁ ∩ Y₂ = T₁.map '' A₁.space)
    (B : Geometry.SimplicialComplex ℝ E) (hB : B.faces ⊆ T₁.complex.faces)
    (hdis : Disjoint B.space A₁.space) :
    ∃ T : PLPieceIn (E × F × ℝ) n X (Y₁ ∪ Y₂),
      ∃ B' : Geometry.SimplicialComplex ℝ (E × F × ℝ),
        ∃ φ : E → E × F × ℝ, ∃ φ' : E × F × ℝ → E,
          B'.faces ⊆ T.complex.faces ∧ IsGlueIso B B' φ φ' ∧
            (∀ x ∈ B.space, T.map (simplicialMap B φ x) = T₁.map x) ∧
              T.map '' (regularNeighborhoodIn T.complex B'.space).space ⊆
                T₁.map '' (regularNeighborhoodIn T₁.complex B.space).space := by
  classical
  have := T₁.finite_faces.to_subtype
  have := (T₁.finite_faces.subset hA₁).to_subtype
  obtain ⟨R, hR, hfinR, hBR, hA₁R, hfull⟩ :=
    exists_isSubdivision_extension_of_disjoint hB hA₁ hdis (IsSubdivision.refl A₁)
  let T₁' := T₁.subdivide R hR hfinR
  obtain ⟨T, hTcomplex, hTmap⟩ := T₁'.exists_glue_of_full T₂ h hA₁R hA₂ hfull hcompat hoverlap
  let φ := glueEmbed₁ A₁ ψ
  have hπ : ∀ s ∈ B.faces, ∀ v ∈ s, glueFst E F (φ v) = v := fun _ _ _ _ => rfl
  let B' := embedComplex B φ (glueFst E F) hπ
  obtain ⟨φ', hiso⟩ := exists_isGlueIso_simplicialImage B φ
    (fun _ hs => affineIndependent_image_of_leftInverse B φ (glueFst E F) hπ hs)
    (injOn_simplicialMap_of_leftInverse B φ (glueFst E F) hπ)
  refine ⟨T, B', φ, φ', ?_, hiso, ?_, ?_⟩
  · intro s hs
    rw [hTcomplex]
    obtain ⟨t, ht, rfl⟩ := hs
    exact Or.inl ⟨t, hBR ht, rfl⟩
  · intro x hx
    have hxR := space_mono_of_faces_subset hBR hx
    have heq : simplicialMap B φ x = simplicialMap R φ x := by
      obtain ⟨s, hs, hxs⟩ := B.mem_space_iff.mp hx
      rw [simplicialMap_eq_of_mem B φ hs hxs, simplicialMap_eq_of_mem R φ (hBR hs) hxs]
    rw [hTmap, heq]
    change gluedMap R A₁ ψ T₁.map T₂.map (simplicialMap R (glueEmbed₁ A₁ ψ) x) = T₁.map x
    rw [gluedMap_of_mem _ _ _ _ _ (simplicialMap_mem_glued₁ R A₁ ψ hxR),
      glueFst_simplicialMap R A₁ ψ hxR]
  · rintro y ⟨z, hz, rfl⟩
    rw [hTcomplex] at hz
    have hbound := regularNeighborhoodIn_gluedComplex_subset R A₁ B T₂.complex A₂ h hA₂ hfull hdis
        hz
    refine ⟨glueFst E F z, regularNeighborhoodIn_space_subset_of_isSubdivision hR B.space hbound.2,
        ?_⟩
    rw [hTmap]
    exact (gluedMap_of_mem R A₁ ψ T₁.map T₂.map hbound.1).symm

theorem PLPieceIn.exists_glue_preserving_subcomplex {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [DecidableEq E] [DecidableEq F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space X]
    {Y₁ Y₂ : Set X} (T₁ : PLPieceIn E n X Y₁) (T₂ : PLPieceIn F n X Y₂)
    {A₁ : Geometry.SimplicialComplex ℝ E} {A₂ : Geometry.SimplicialComplex ℝ F}
    {ψ : E → F} {ψ' : F → E} (h : IsGlueIso A₁ A₂ ψ ψ')
    (hA₁ : A₁.faces ⊆ T₁.complex.faces) (hA₂ : A₂.faces ⊆ T₂.complex.faces)
    (hcompat : ∀ x ∈ A₁.space, T₂.map (simplicialMap A₁ ψ x) = T₁.map x)
    (hoverlap : Y₁ ∩ Y₂ = T₁.map '' A₁.space)
    (B : Geometry.SimplicialComplex ℝ E) (hB : B.faces ⊆ T₁.complex.faces)
    (hdis : Disjoint B.space A₁.space) :
    ∃ T : PLPieceIn (E × F × ℝ) n X (Y₁ ∪ Y₂),
      ∃ B' : Geometry.SimplicialComplex ℝ (E × F × ℝ),
        ∃ φ : E → E × F × ℝ, ∃ φ' : E × F × ℝ → E,
          B'.faces ⊆ T.complex.faces ∧ IsGlueIso B B' φ φ' ∧
            ∀ x ∈ B.space, T.map (simplicialMap B φ x) = T₁.map x := by
  obtain ⟨T, B', φ, φ', hB', hiso, hmap, -⟩ :=
    T₁.exists_glue_with_regularNeighborhood T₂ h hA₁ hA₂ hcompat hoverlap B hB hdis
  exact ⟨T, B', φ, φ', hB', hiso, hmap⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_RelativeGluing

section Mod_PieceRestrict
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem IsPiecewiseAffineWithinAt.inter_of_isPolyhedron {f : E → F} {s : Set E} {x : E}
    (hf : IsPiecewiseAffineWithinAt f s x) {P : Set E} (hP : IsPolyhedron P) :
    IsPiecewiseAffineWithinAt f (s ∩ P) x := by
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hf
  obtain ⟨κ, hκ, D, hD, rfl⟩ := hP
  have := hι
  have := hκ
  refine ⟨ι × κ, inferInstance, fun q => C q.1 ∩ D q.2, fun q => A q.1,
    fun q => ⟨(hC q.1).1.inter (hD q.2), ?_, (hC q.1).2.2.mono inter_subset_left⟩, ?_⟩
  · exact inter_subset_inter ((hC q.1).2.1) (subset_iUnion D q.2)
  · have heq : (⋃ q : ι × κ, C q.1 ∩ D q.2) = (⋃ i, C i) ∩ ⋃ j, D j := by
      ext y
      simp only [mem_iUnion, mem_inter_iff, Prod.exists]
      exact ⟨fun ⟨i, j, hi, hj⟩ => ⟨⟨i, hi⟩, ⟨j, hj⟩⟩,
        fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => ⟨i, j, hi, hj⟩⟩
    rw [heq]
    exact Filter.inter_mem (nhdsWithin_mono x inter_subset_left hCx)
      (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_right)

theorem IsPiecewiseAffineOn.inter_of_isPolyhedron {f : E → F} {s : Set E}
    (hf : IsPiecewiseAffineOn f s) {P : Set E} (hP : IsPolyhedron P) :
    IsPiecewiseAffineOn f (s ∩ P) :=
  fun x hx => (hf x hx.1).inter_of_isPolyhedron hP

theorem IsPiecewiseAffineWithinAt.inter_preimage_of_isPolyhedron [FiniteDimensional ℝ E]
    {f : E → F} {s : Set E} {x : E} (hf : IsPiecewiseAffineWithinAt f s x) {P : Set F}
    (hP : IsPolyhedron P) : IsPiecewiseAffineWithinAt f (s ∩ f ⁻¹' P) x := by
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hf
  obtain ⟨κ, hκ, D, hD, rfl⟩ := hP
  have := hι
  have := hκ
  refine ⟨ι × κ, inferInstance, fun q => C q.1 ∩ A q.1 ⁻¹' D q.2, fun q => A q.1,
    fun q => ⟨(hC q.1).1.inter_preimage (hD q.2) _, ?_,
      (hC q.1).2.2.mono inter_subset_left⟩, ?_⟩
  · rintro y ⟨hyC, hyD⟩
    refine ⟨(hC q.1).2.1 hyC, ?_⟩
    rw [mem_preimage, (hC q.1).2.2 hyC]
    exact mem_iUnion.mpr ⟨q.2, hyD⟩
  · have heq : (⋃ q : ι × κ, C q.1 ∩ A q.1 ⁻¹' D q.2) =
        (⋃ i, C i) ∩ f ⁻¹' ⋃ j, D j := by
      ext y
      simp only [mem_iUnion, mem_inter_iff, mem_preimage, Prod.exists]
      constructor
      · rintro ⟨i, j, hyC, hyD⟩
        refine ⟨⟨i, hyC⟩, j, ?_⟩
        rwa [(hC i).2.2 hyC]
      · rintro ⟨⟨i, hyC⟩, j, hyD⟩
        refine ⟨i, j, hyC, ?_⟩
        rwa [← (hC i).2.2 hyC]
    rw [heq]
    exact Filter.inter_mem (nhdsWithin_mono x inter_subset_left hCx)
      (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_right)

theorem IsPiecewiseAffineOn.inter_preimage_of_isPolyhedron [FiniteDimensional ℝ E]
    {f : E → F} {s : Set E} (hf : IsPiecewiseAffineOn f s) {P : Set F}
    (hP : IsPolyhedron P) : IsPiecewiseAffineOn f (s ∩ f ⁻¹' P) :=
  fun x hx => (hf x hx.1).inter_preimage_of_isPolyhedron hP


variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [FiniteDimensional ℝ E]

def PLPieceIn.restrict {Y : Set X} (T : PLPieceIn E n X Y)
    (L : Geometry.SimplicialComplex ℝ E) (hL : L.faces ⊆ T.complex.faces) :
    PLPieceIn E n X (T.map '' L.space) := by
  have hsub : L.space ⊆ T.complex.space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := L.mem_space_iff.mp hx
    exact T.complex.convexHull_subset_space (hL hs) hxs
  have hfin : L.faces.Finite := T.finite_faces.subset hL
  have : Finite L.faces := hfin.to_subtype
  have hbij : BijOn T.map L.space (T.map '' L.space) :=
    (T.bijOn.injOn.mono hsub).bijOn_image
  refine ⟨L, hfin, T.map, hbij, T.continuousOn.mono hsub, fun e he => ?_, fun e he => ?_⟩
  · have h := (T.isPiecewiseAffineOn_chart e he).inter_of_isPolyhedron
      (PiecewiseLinear.isPolyhedron_space L)
    have heq : (T.complex.space ∩ T.map ⁻¹' e.source) ∩ L.space =
        L.space ∩ T.map ⁻¹' e.source := by
      ext x
      exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨hsub hx.1, hx.2⟩, hx.1⟩⟩
    rwa [heq] at h
  · have h := (T.isPiecewiseAffineOn_chart_symm e he).inter_preimage_of_isPolyhedron
      (PiecewiseLinear.isPolyhedron_space L)
    have heq : (e.target ∩ e.symm ⁻¹' Y) ∩
        (Function.invFunOn T.map T.complex.space ∘ e.symm) ⁻¹' L.space =
        e.target ∩ e.symm ⁻¹' (T.map '' L.space) := by
      ext y
      constructor
      · rintro ⟨⟨hy, hyY⟩, hyL⟩
        exact ⟨hy, Function.invFunOn T.map T.complex.space (e.symm y), hyL,
          T.bijOn.invOn_invFunOn.2 hyY⟩
      · rintro ⟨hy, z, hz, hzy⟩
        refine ⟨⟨hy, ?_⟩, ?_⟩
        · change e.symm y ∈ Y
          rw [← hzy]
          exact T.bijOn.mapsTo (hsub hz)
        · change Function.invFunOn T.map T.complex.space (e.symm y) ∈ L.space
          rw [← hzy, T.bijOn.invOn_invFunOn.1 (hsub hz)]
          exact hz
    rw [heq] at h
    refine h.congr fun y hy => ?_
    have hmem := hbij.surjOn.mapsTo_invFunOn hy.2
    have hY := (image_mono hsub).trans T.bijOn.mapsTo.image_subset hy.2
    exact T.bijOn.injOn (hsub hmem) (T.bijOn.surjOn.mapsTo_invFunOn hY)
      ((hbij.invOn_invFunOn.2 hy.2).trans (T.bijOn.invOn_invFunOn.2 hY).symm)

theorem PLPieceIn.restrict_complex {Y : Set X} (T : PLPieceIn E n X Y)
    (L : Geometry.SimplicialComplex ℝ E) (hL : L.faces ⊆ T.complex.faces) :
    (T.restrict L hL).complex = L := rfl

theorem PLPieceIn.restrict_map {Y : Set X} (T : PLPieceIn E n X Y)
    (L : Geometry.SimplicialComplex ℝ E) (hL : L.faces ⊆ T.complex.faces) :
    (T.restrict L hL).map = T.map := rfl

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_PieceRestrict

section Mod_ChartPiece
open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear


variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

noncomputable def chartComplex {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsHPolytope C) :
    Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)) :=
  hC.isPolyhedron.exists_simplicialComplex.choose

theorem chartComplex_faces_finite {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsHPolytope C) :
    (chartComplex hC).faces.Finite :=
  hC.isPolyhedron.exists_simplicialComplex.choose_spec.1

theorem chartComplex_space {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsHPolytope C) :
    (chartComplex hC).space = C :=
  hC.isPolyhedron.exists_simplicialComplex.choose_spec.2

variable (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] in
theorem injOn_symm_of_subset_target {C : Set (EuclideanSpace ℝ (Fin n))} (hCe : C ⊆ e.target) :
    InjOn e.symm C :=
  e.symm.injOn.mono (by
    rw [OpenPartialHomeomorph.symm_source]
    exact hCe)

theorem isPiecewiseAffineOn_chart_symm_chart_of_isPolyhedron [HasGroupoid X (plGroupoid n)]
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsPolyhedron C) (hCe : C ⊆ e.target) (e' : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin
        n)))
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) X) :
    IsPiecewiseAffineOn (e' ∘ e.symm) (C ∩ e.symm ⁻¹' e'.source) := by
  have hpl : IsPiecewiseAffineOn (e.symm ≫ₕ e') (e.target ∩ e.symm ⁻¹' e'.source) := by
    have h := (mem_plGroupoid_iff.mp (StructureGroupoid.compatible (plGroupoid n) he he')).1
    rwa [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at h
  have h := hpl.inter_of_isPolyhedron hC
  have hdom : e.target ∩ e.symm ⁻¹' e'.source ∩ C = C ∩ e.symm ⁻¹' e'.source := by
    ext y
    constructor
    · rintro ⟨⟨-, hy⟩, hyC⟩
      exact ⟨hyC, hy⟩
    · rintro ⟨hyC, hy⟩
      exact ⟨⟨hCe hyC, hy⟩, hyC⟩
  rw [hdom] at h
  exact h.congr fun _ _ => rfl

theorem isPiecewiseAffineOn_chart_chart_symm_of_isPolyhedron [HasGroupoid X (plGroupoid n)]
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsPolyhedron C) (hCe : C ⊆ e.target) (e' : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin
        n)))
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) X) :
    IsPiecewiseAffineOn (Function.invFunOn e.symm C ∘ e'.symm)
      (e'.target ∩ e'.symm ⁻¹' (e.symm '' C)) := by
  have hpl : IsPiecewiseAffineOn (e'.symm ≫ₕ e) (e'.target ∩ e'.symm ⁻¹' e.source) := by
    have h := (mem_plGroupoid_iff.mp (StructureGroupoid.compatible (plGroupoid n) he' he)).1
    rwa [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at h
  have h := hpl.inter_preimage_of_isPolyhedron hC
  have himg : e.symm '' C = e.source ∩ e ⁻¹' C := e.symm_image_eq_source_inter_preimage hCe
  have hdom : e'.target ∩ e'.symm ⁻¹' e.source ∩ (e'.symm ≫ₕ e) ⁻¹' C =
      e'.target ∩ e'.symm ⁻¹' (e.symm '' C) := by
    rw [himg]
    ext y
    simp only [mem_inter_iff, mem_preimage, OpenPartialHomeomorph.trans_apply]
    tauto
  rw [hdom] at h
  refine h.congr fun y hy => ?_
  obtain ⟨-, hy⟩ := hy
  rw [mem_preimage, himg] at hy
  change Function.invFunOn e.symm C (e'.symm y) = e (e'.symm y)
  calc
    Function.invFunOn e.symm C (e'.symm y) = Function.invFunOn e.symm C (e.symm (e (e'.symm y))) :=
        by
      rw [e.left_inv hy.1]
    _ = e (e'.symm y) := (injOn_symm_of_subset_target e hCe).leftInvOn_invFunOn hy.2

theorem isPiecewiseAffineOn_chart_symm_chart [HasGroupoid X (plGroupoid n)]
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target) (e' : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin
        n)))
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) X) :
    IsPiecewiseAffineOn (e' ∘ e.symm) (C ∩ e.symm ⁻¹' e'.source) :=
  isPiecewiseAffineOn_chart_symm_chart_of_isPolyhedron e he hC.isPolyhedron hCe e' he'

theorem isPiecewiseAffineOn_chart_chart_symm [HasGroupoid X (plGroupoid n)]
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target) (e' : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin
        n)))
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) X) :
    IsPiecewiseAffineOn (Function.invFunOn e.symm C ∘ e'.symm)
      (e'.target ∩ e'.symm ⁻¹' (e.symm '' C)) :=
  isPiecewiseAffineOn_chart_chart_symm_of_isPolyhedron e he hC.isPolyhedron hCe e' he'

noncomputable def chartPiece [HasGroupoid X (plGroupoid n)]
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target) :
    PLPieceIn (EuclideanSpace ℝ (Fin n)) n X (e.symm '' C) where
  complex := chartComplex hC
  finite_faces := chartComplex_faces_finite hC
  map := e.symm
  bijOn := by
    rw [chartComplex_space]
    exact (injOn_symm_of_subset_target e hCe).bijOn_image
  continuousOn := by
    rw [chartComplex_space]
    exact e.continuousOn_symm.mono hCe
  isPiecewiseAffineOn_chart := fun e' he' => by
    rw [chartComplex_space]
    exact isPiecewiseAffineOn_chart_symm_chart e he hC hCe e' he'
  isPiecewiseAffineOn_chart_symm := fun e' he' => by
    rw [chartComplex_space]
    exact isPiecewiseAffineOn_chart_chart_symm e he hC hCe e' he'

theorem chartPiece_map [HasGroupoid X (plGroupoid n)] (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsHPolytope C) (hCe : C ⊆ e.target) :
    (chartPiece e he hC hCe).map = e.symm := rfl

theorem chartPiece_space [HasGroupoid X (plGroupoid n)]
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target) : (chartPiece e he hC hCe).complex.space = C :=
  chartComplex_space hC

theorem exists_isHPolytope_image_symm_mem_nhds (x : X) :
    ∃ C : Set (EuclideanSpace ℝ (Fin n)), IsHPolytope C ∧
      C ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x).target ∧
      (chartAt (EuclideanSpace ℝ (Fin n)) x).symm '' C ∈ 𝓝 x := by
  have hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source := mem_chart_source _ x
  obtain ⟨C, hC, hCe, hCnhds⟩ := exists_isHPolytope_subset_mem_nhds
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).open_target.mem_nhds
      ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source hx))
  refine ⟨C, hC, hCe, ?_⟩
  rw [(chartAt (EuclideanSpace ℝ (Fin n)) x).symm_image_eq_source_inter_preimage hCe]
  exact Filter.inter_mem ((chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds hx)
    (((chartAt (EuclideanSpace ℝ (Fin n)) x).continuousAt hx).preimage_mem_nhds hCnhds)

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_ChartPiece

section Mod_ChartGlue
open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {X : Type u}
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

theorem PLPieceIn.image_inter_preimage {Y : Set X} (T : PLPieceIn E n X Y) (V : Set X) :
    T.map '' (T.complex.space ∩ T.map ⁻¹' V) = Y ∩ V := by
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨hx, hxV⟩, rfl⟩
    exact ⟨T.bijOn.mapsTo hx, hxV⟩
  · rintro y ⟨hy, hyV⟩
    obtain ⟨x, hx, rfl⟩ := T.bijOn.surjOn hy
    exact ⟨x, ⟨hx, hyV⟩, rfl⟩

theorem PLPieceIn.isPolyhedron_inter_preimage_chart [FiniteDimensional ℝ E] [T2Space X]
    {Y : Set X} (T : PLPieceIn E n X Y) (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target) :
    IsPolyhedron (T.complex.space ∩ T.map ⁻¹' (e.symm '' C)) := by
  have hfin := T.finite_faces.to_subtype
  have himg : e.symm '' C = e.source ∩ e ⁻¹' C := e.symm_image_eq_source_inter_preimage hCe
  have heq : T.complex.space ∩ T.map ⁻¹' e.source ∩ (e ∘ T.map) ⁻¹' C =
      T.complex.space ∩ T.map ⁻¹' (e.symm '' C) := by
    rw [himg]
    ext x
    simp only [mem_inter_iff, mem_preimage, Function.comp_apply]
    tauto
  have hclosed : IsClosed (e.symm '' C) :=
    (hC.isPolyhedron.isCompact.image_of_continuousOn (e.continuousOn_symm.mono hCe)).isClosed
  have hcomp : IsCompact (T.complex.space ∩ T.map ⁻¹' (e.symm '' C)) :=
    (PiecewiseLinear.isPolyhedron_space T.complex).isCompact.of_isClosed_subset
      (T.continuousOn.preimage_isClosed_of_isClosed
        (PiecewiseLinear.isPolyhedron_space T.complex).isClosed hclosed) inter_subset_left
  rw [← heq] at hcomp ⊢
  exact isPolyhedron_inter_preimage_of_isCompact (T.isPiecewiseAffineOn_chart e he) hC hcomp

open Classical in
theorem PLPieceIn.exists_glue_chart_with_regularNeighborhood [FiniteDimensional ℝ E] [DecidableEq E]
    [T2Space X]
    [HasGroupoid X (plGroupoid n)] {Y : Set X} (T : PLPieceIn E n X Y)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target)
    (B : Geometry.SimplicialComplex ℝ E) (hB : B.faces ⊆ T.complex.faces)
    (hdis : Disjoint (regularNeighborhoodIn T.complex B.space).space
      (T.complex.space ∩ T.map ⁻¹' (e.symm '' C))) :
    ∃ T' : PLPieceIn (E × EuclideanSpace ℝ (Fin n) × ℝ) n X (Y ∪ e.symm '' C),
      ∃ B' : Geometry.SimplicialComplex ℝ (E × EuclideanSpace ℝ (Fin n) × ℝ),
        ∃ φ : E → E × EuclideanSpace ℝ (Fin n) × ℝ,
          ∃ φ' : E × EuclideanSpace ℝ (Fin n) × ℝ → E,
            B'.faces ⊆ T'.complex.faces ∧ IsGlueIso B B' φ φ' ∧
              (∀ x ∈ B.space, T'.map (simplicialMap B φ x) = T.map x) ∧
                T'.map '' (regularNeighborhoodIn T'.complex B'.space).space ⊆
                  T.map '' (regularNeighborhoodIn T.complex B.space).space := by
  have hfinK := T.finite_faces.to_subtype
  have himg : e.symm '' C = e.source ∩ e ⁻¹' C := e.symm_image_eq_source_inter_preimage hCe
  have hApoly := T.isPolyhedron_inter_preimage_chart e he hC hCe
  obtain ⟨K₁, hK₁, hfin₁, hBK₁, hA₁space⟩ :=
    exists_isSubdivision_restrict_space_preserving_subcomplex T.complex B hB hApoly
      inter_subset_left hdis
  have hBQ : Disjoint B.space (T.complex.space ∩ T.map ⁻¹' (e.symm '' C)) :=
    hdis.mono_left fun x hx => mem_of_mem_nhdsWithin (space_mono_of_faces_subset hB hx)
      (regularNeighborhoodIn_mem_nhdsWithin T.complex B.space hx)
  have hfinK₁ := hfin₁.to_subtype
  have hfinA₁ :=
    (restrict_faces_finite K₁ (T.complex.space ∩ T.map ⁻¹' (e.symm '' C))).to_subtype
  have hplA : IsPiecewiseAffineOn (e ∘ T.map)
      (PiecewiseLinear.restrict K₁ (T.complex.space ∩ T.map ⁻¹' (e.symm '' C))).space := by
    rw [hA₁space]
    refine (T.isPiecewiseAffineOn_chart e he).mono_of_isPolyhedron hApoly ?_
    rintro x ⟨hx, hxV⟩
    rw [mem_preimage, himg] at hxV
    exact ⟨hx, hxV.1⟩
  obtain ⟨A₂, hA₂, hfinA₂, hAff⟩ := hplA.exists_isSubdivision_affineOn_faces _
  have hfinA₂' := hfinA₂.to_subtype
  have hA₂space : A₂.space = T.complex.space ∩ T.map ⁻¹' (e.symm '' C) :=
    hA₂.space_eq.trans hA₁space
  have hBA₁ : Disjoint B.space
      (PiecewiseLinear.restrict K₁ (T.complex.space ∩ T.map ⁻¹' (e.symm '' C))).space :=
    hA₁space.symm ▸ hBQ
  obtain ⟨K₂, hK₂, hfinK₂, hBK₂, hA₂K₂, -⟩ :=
    exists_isSubdivision_extension_of_disjoint hBK₁ (restrict_faces_subset K₁ _) hBA₁ hA₂
  have hfinK₂' := hfinK₂.to_subtype
  have hinjA : InjOn (e ∘ T.map) A₂.space := by
    rw [hA₂space]
    refine e.injOn.comp (T.bijOn.injOn.mono inter_subset_left) ?_
    rintro x ⟨hx, hxV⟩
    rw [mem_preimage, himg] at hxV
    exact hxV.1
  have hsimpA : EqOn (simplicialMap A₂ (e ∘ T.map)) (e ∘ T.map) A₂.space :=
    simplicialMap_eq_of_forall_affineOn A₂ _ hAff
  have hinjB : InjOn (simplicialMap A₂ (e ∘ T.map)) A₂.space := fun x hx y hy hxy =>
    hinjA hx hy (by rw [← hsimpA hx, ← hsimpA hy]; exact hxy)
  have hindB : ∀ s ∈ A₂.faces,
      AffineIndependent ℝ ((↑) : {u // u ∈ s.image (e ∘ T.map)} → EuclideanSpace ℝ (Fin n)) :=
    fun s hs => by
      obtain ⟨Af, hAf⟩ := hAff s hs
      have himgs : s.image (e ∘ T.map) = s.image Af :=
        Finset.image_congr fun v hv => hAf (subset_convexHull ℝ _ hv)
      rw [himgs]
      refine affineIndependent_image_of_injOn_convexHull Af (A₂.indep hs) fun x hx y hy hxy =>
        hinjA (A₂.convexHull_subset_space hs hx) (A₂.convexHull_subset_space hs hy) ?_
      rw [hAf hx, hAf hy]
      exact hxy
  obtain ⟨φ', hφ'⟩ := exists_isGlueIso_simplicialImage A₂ (e ∘ T.map) hindB hinjB
  have hfinB := (simplicialImage_faces_finite A₂ (e ∘ T.map) hindB hinjB).to_subtype
  have hBspace : (simplicialImage A₂ (e ∘ T.map) hindB hinjB).space =
      e '' (T.map '' (T.complex.space ∩ T.map ⁻¹' (e.symm '' C))) := by
    rw [simplicialImage_space, hsimpA.image_eq, hA₂space, image_comp]
  have hBC : (simplicialImage A₂ (e ∘ T.map) hindB hinjB).space ⊆
      (chartPiece e he hC hCe).complex.space := by
    rw [hBspace, chartPiece_space, T.image_inter_preimage, himg]
    rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
    exact hy.2
  have hfinKc := (chartPiece e he hC hCe).finite_faces.to_subtype
  obtain ⟨Kc₁, hKc₁, hfinc₁, hB₂⟩ := exists_isSubdivision_restrict_isSubdivision
    (chartPiece e he hC hCe).complex (simplicialImage A₂ (e ∘ T.map) hindB hinjB) hBC
  have hfinKc₁ := hfinc₁.to_subtype
  have hfinB₂ :=
    (restrict_faces_finite Kc₁ (simplicialImage A₂ (e ∘ T.map) hindB hinjB).space).to_subtype
  obtain ⟨A₃, hA₃, hfinA₃, hiso⟩ := hφ'.exists_isSubdivision _ hB₂
  have hfinA₃' := hfinA₃.to_subtype
  have hBA₂ : Disjoint B.space A₂.space := hA₂space.symm ▸ hBQ
  obtain ⟨K₃, hK₃, hfinK₃, hBK₃, hA₃K₃, -⟩ :=
    exists_isSubdivision_extension_of_disjoint hBK₂ hA₂K₂ hBA₂ hA₃
  have hcompat : ∀ x ∈ A₃.space,
      ((chartPiece e he hC hCe).subdivide Kc₁ hKc₁ hfinc₁).map
        (simplicialMap A₃ (simplicialMap A₂ (e ∘ T.map)) x) =
      (T.subdivide _ (hK₃.trans (hK₂.trans hK₁)) hfinK₃).map x := by
    intro x hx
    change e.symm (simplicialMap A₃ (simplicialMap A₂ (e ∘ T.map)) x) = T.map x
    have hxA₂ : x ∈ A₂.space := hA₃.space_eq ▸ hx
    have haff₃ : ∀ s ∈ A₃.faces, ∃ Af : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
        EqOn (simplicialMap A₂ (e ∘ T.map)) Af (convexHull ℝ (s : Set E)) := fun s hs => by
      obtain ⟨s', hs', hss'⟩ := hA₃.exists_face_subset hs
      obtain ⟨Af, hAf⟩ := exists_affineMap_eqOn_simplicialMap A₂ (e ∘ T.map) hs'
      exact ⟨Af, hAf.mono hss'⟩
    rw [simplicialMap_eq_of_forall_affineOn A₃ _ haff₃ hx, hsimpA hxA₂]
    have hxV : T.map x ∈ e.symm '' C :=
      (hA₂space ▸ hxA₂ : x ∈ T.complex.space ∩ T.map ⁻¹' (e.symm '' C)).2
    rw [himg] at hxV
    exact e.left_inv hxV.1
  have hoverlap : Y ∩ e.symm '' C =
      (T.subdivide _ (hK₃.trans (hK₂.trans hK₁)) hfinK₃).map '' A₃.space := by
    change Y ∩ e.symm '' C = T.map '' A₃.space
    rw [hA₃.space_eq, hA₂space, T.image_inter_preimage]
  obtain ⟨T', B', φ, φ', hB', hiso', hmap, hneigh⟩ :=
    (T.subdivide K₃ (hK₃.trans (hK₂.trans hK₁)) hfinK₃).exists_glue_with_regularNeighborhood
    ((chartPiece e he hC hCe).subdivide Kc₁ hKc₁ hfinc₁) hiso hA₃K₃
    (restrict_faces_subset Kc₁ _) hcompat hoverlap B hBK₃ (hA₃.space_eq.symm ▸ hBA₂)
  exact ⟨T', B', φ, φ', hB', hiso', hmap, hneigh.trans
    (image_mono (regularNeighborhoodIn_space_subset_of_isSubdivision
      (hK₃.trans (hK₂.trans hK₁)) B.space))⟩

open Classical in
theorem PLPieceIn.exists_glue_chart_preserving_subcomplex [FiniteDimensional ℝ E] [T2Space X]
    [HasGroupoid X (plGroupoid n)] {Y : Set X} (T : PLPieceIn E n X Y)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target)
    (B : Geometry.SimplicialComplex ℝ E) (hB : B.faces ⊆ T.complex.faces)
    (hdis : Disjoint (regularNeighborhoodIn T.complex B.space).space
      (T.complex.space ∩ T.map ⁻¹' (e.symm '' C))) :
    ∃ T' : PLPieceIn (E × EuclideanSpace ℝ (Fin n) × ℝ) n X (Y ∪ e.symm '' C),
      ∃ B' : Geometry.SimplicialComplex ℝ (E × EuclideanSpace ℝ (Fin n) × ℝ),
        ∃ φ : E → E × EuclideanSpace ℝ (Fin n) × ℝ,
          ∃ φ' : E × EuclideanSpace ℝ (Fin n) × ℝ → E,
            B'.faces ⊆ T'.complex.faces ∧ IsGlueIso B B' φ φ' ∧
              ∀ x ∈ B.space, T'.map (simplicialMap B φ x) = T.map x := by
  obtain ⟨T', B', φ, φ', hB', hiso, hmap, -⟩ :=
    T.exists_glue_chart_with_regularNeighborhood e he hC hCe B hB hdis
  exact ⟨T', B', φ, φ', hB', hiso, hmap⟩

theorem PLPieceIn.exists_glue_chart [FiniteDimensional ℝ E] [T2Space X]
    [HasGroupoid X (plGroupoid n)] {Y : Set X} (T : PLPieceIn E n X Y)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target) :
    Nonempty (PLPieceIn (E × EuclideanSpace ℝ (Fin n) × ℝ) n X (Y ∪ e.symm '' C)) := by
  classical
  have hdis : Disjoint (regularNeighborhoodIn T.complex
      (⊥ : Geometry.SimplicialComplex ℝ E).space).space
      (T.complex.space ∩ T.map ⁻¹' (e.symm '' C)) := by
    rw [Set.disjoint_left]
    intro x hx _
    obtain ⟨s, ⟨_, t, _, _, y, _, hy⟩, _⟩ :=
      (regularNeighborhoodIn T.complex
        (⊥ : Geometry.SimplicialComplex ℝ E).space).mem_space_iff.mp hx
    simp only [space_bot, Set.mem_empty_iff_false] at hy
  obtain ⟨T', -⟩ := T.exists_glue_chart_preserving_subcomplex e he hC hCe ⊥
    (fun _ hs => hs.elim) hdis
  exact ⟨T'⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_ChartGlue

section Mod_TriangulationExistence
open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear


variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

theorem PLPiece.exists_union_chart [T2Space X] [HasGroupoid X (plGroupoid n)] {Y : Set X}
    (T : PLPiece n X Y) (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target) : Nonempty (PLPiece n X (Y ∪ e.symm '' C)) := by
  obtain ⟨T'⟩ := T.piece.exists_glue_chart e he hC hCe
  exact T'.exists_pLPiece

theorem exists_pLPiece_biUnion [T2Space X] [Nonempty X] [HasGroupoid X (plGroupoid n)]
    (V : X → Set X)
    (hV : ∀ x, ∃ C : Set (EuclideanSpace ℝ (Fin n)), IsHPolytope C ∧
      C ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x).target ∧
      V x = (chartAt (EuclideanSpace ℝ (Fin n)) x).symm '' C)
    (t : Finset X) : Nonempty (PLPiece n X (⋃ x ∈ t, V x)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have hempty : (⋃ x ∈ (∅ : Finset X), V x) = ∅ := by simp
    rw [hempty]
    exact ⟨⟨0, PLPieceIn.empty _⟩⟩
  | @insert a t _ ih =>
    obtain ⟨T⟩ := ih
    obtain ⟨C, hC, hCe, hVa⟩ := hV a
    obtain ⟨T'⟩ := T.exists_union_chart _ (chart_mem_atlas _ a) hC hCe
    rw [Finset.set_biUnion_insert, union_comm, hVa]
    exact ⟨T'⟩

theorem exists_pLPiece_univ [CompactSpace X] [T2Space X] [Nonempty X]
    [HasGroupoid X (plGroupoid n)] : Nonempty (PLPiece n X univ) := by
  classical
  choose C hC hCe hCnhds using exists_isHPolytope_image_symm_mem_nhds (n := n) (X := X)
  obtain ⟨t, -, hcover⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => (chartAt (EuclideanSpace ℝ (Fin n)) x).symm '' C x) fun x _ => hCnhds x
  obtain ⟨T⟩ := exists_pLPiece_biUnion
    (fun x => (chartAt (EuclideanSpace ℝ (Fin n)) x).symm '' C x)
    (fun x => ⟨C x, hC x, hCe x, rfl⟩) t
  have huniv : (⋃ x ∈ t, (chartAt (EuclideanSpace ℝ (Fin n)) x).symm '' C x) = univ :=
    eq_univ_of_univ_subset hcover
  rw [huniv] at T
  exact ⟨T⟩

theorem exists_pLTriangulation [CompactSpace X] [T2Space X] [Nonempty X]
    [HasGroupoid X (plGroupoid n)] : Nonempty (PLTriangulation n X) := by
  obtain ⟨T⟩ := exists_pLPiece_univ (n := n) (X := X)
  exact ⟨T.toPLTriangulation⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end Mod_TriangulationExistence

section Snip_StarComplex
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section Star

variable [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) (v : E)

def starComplex : Geometry.SimplicialComplex ℝ E where
  faces := {s ∈ K.faces | insert v s ∈ K.faces}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hvs⟩
    exact ⟨K.nonempty_of_mem_faces hs, fun t hts ht => ⟨K.down_closed hs hts ht,
      K.down_closed hvs (Finset.insert_subset_insert v hts) (Finset.insert_nonempty v t)⟩⟩
  indep hs := K.indep hs.1
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1

theorem mem_starComplex_faces_iff {s : Finset E} :
    s ∈ (starComplex K v).faces ↔ s ∈ K.faces ∧ insert v s ∈ K.faces := Iff.rfl

theorem starComplex_faces_subset : (starComplex K v).faces ⊆ K.faces := fun _ hs => hs.1

theorem starComplex_faces_finite [Finite K.faces] : (starComplex K v).faces.Finite :=
  (Set.toFinite K.faces).subset (starComplex_faces_subset K v)

theorem starComplex_space (hv : {v} ∈ K.faces) : (starComplex K v).space = closedStar K v := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, ⟨hs, hvs⟩, hxs⟩ := (starComplex K v).mem_space_iff.mp hx
    refine mem_biUnion (x := insert v s) ⟨hvs, subset_convexHull ℝ _ (by simp)⟩ ?_
    exact convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert v s)) hxs
  · intro x hx
    obtain ⟨s, ⟨hs, hvs⟩, hxs⟩ := mem_iUnion₂.mp hx
    have hvs' : v ∈ s := mem_of_mem_convexHull_of_singleton_mem K hv hs hvs
    refine (starComplex K v).convexHull_subset_space ⟨hs, ?_⟩ hxs
    rw [Finset.insert_eq_of_mem hvs']
    exact hs

theorem geometricLink_starComplex :
    SimplicialComplex.geometricLink (starComplex K v) {v} = SimplicialComplex.geometricLink K {v} :=
        by
  ext t
  rw [SimplicialComplex.mem_geometricLink_singleton, SimplicialComplex.mem_geometricLink_singleton,
    mem_starComplex_faces_iff, Finset.insert_idem]
  tauto

theorem singleton_mem_starComplex (hv : {v} ∈ K.faces) : {v} ∈ (starComplex K v).faces := by
  refine ⟨hv, ?_⟩
  rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self v)]
  exact hv

end Star
end DifferentialGeometry.Topology.PiecewiseLinear
end Snip_StarComplex

section H2Bridge

open Set Topology Metric Filter Geometry
open scoped Manifold Topology RealInnerProductSpace

namespace OMA_H2_Bridge

open DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.SimplicialComplex

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma isHPolytope_of_fin {C : Set E3}
    (hC : IsCompact C ∧ ∃ (k : ℕ) (l : Fin k → E3 →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
      C = {x | ∀ i, l i x ≤ c i}) :
    IsHPolytope C := by
  obtain ⟨hcomp, k, l, c, rfl⟩ := hC
  exact ⟨hcomp, Fin k, inferInstance, l, c, rfl⟩

private lemma isPiecewiseAffineOn_of_fin {f : E3 → E3} {s : Set E3}
    (hf : ∀ x ∈ s, ∃ (m : ℕ) (C : Fin m → Set E3) (A : Fin m → E3 →ᵃ[ℝ] E3),
      (∀ i, (IsCompact (C i) ∧ ∃ (k : ℕ) (l : Fin k → E3 →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
        C i = {x | ∀ j, l j x ≤ c j}) ∧ C i ⊆ s ∧ EqOn f (A i) (C i)) ∧
      (⋃ i, C i) ∈ 𝓝[s] x) :
    IsPiecewiseAffineOn f s := by
  intro x hx
  obtain ⟨m, C, A, hCA, hnhds⟩ := hf x hx
  exact ⟨Fin m, inferInstance, C, A,
    fun i => ⟨isHPolytope_of_fin (hCA i).1, (hCA i).2.1, (hCA i).2.2⟩, hnhds⟩

private lemma hasGroupoid_plGroupoid_of_atlas {M : Type} [TopologicalSpace M]
    (a : ChartedSpace E3 M)
    (ha : ∀ e ∈ a.atlas, ∀ e' ∈ a.atlas,
      IsPiecewiseAffineOn (e.symm.trans e') (e.symm.trans e').source) :
    letI := a
    HasGroupoid M (plGroupoid 3) := by
  let := a
  constructor
  intro e e' he he'
  rw [mem_plGroupoid_iff]
  refine ⟨ha e he e' he', ?_⟩
  have hrev := ha e' he' e he
  have hsrc : (e.symm.trans e').target = (e'.symm.trans e).source := by
    ext x
    simp
  rw [hsrc]
  exact hrev.congr fun _ _ => rfl

private lemma card_le_finrank_succ_of_mem_faces {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces) :
    s.card ≤ Module.finrank ℝ E + 1 := by
  have h := (K.indep hs).card_le_finrank_succ
  rw [Fintype.card_coe] at h
  exact h.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)

private lemma closure_subset_biUnion_convexHull_faces_card_eq_finrank_succ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {U : Set E}
    (hU : IsOpen U) (hUK : U ⊆ K.space) :
    closure U ⊆ ⋃ s ∈ {s ∈ K.faces | s.card = Module.finrank ℝ E + 1},
      convexHull ℝ (s : Set E) := by
  let D : Set E := ⋂ s : K.faces, (frontier (convexHull ℝ (s.1 : Set E)))ᶜ
  have hD : Dense D := by
    apply dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
    intro s x
    rw [closure_compl, interior_frontier (s.1.finite_toSet.isCompact_convexHull ℝ).isClosed]
    simp
  have hclosed : IsClosed (⋃ s ∈ {s ∈ K.faces | s.card = Module.finrank ℝ E + 1},
      convexHull ℝ (s : Set E)) :=
    ((Set.toFinite K.faces).subset (Set.sep_subset _ _)).isClosed_biUnion
      fun s _ => (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hsub : U ∩ D ⊆ ⋃ s ∈ {s ∈ K.faces | s.card = Module.finrank ℝ E + 1},
      convexHull ℝ (s : Set E) := by
    rintro x ⟨hxU, hxD⟩
    obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp (hUK hxU)
    have hxnot : x ∉ frontier (convexHull ℝ (s : Set E)) := mem_iInter.mp hxD ⟨s, hs⟩
    have hxint : x ∈ interior (convexHull ℝ (s : Set E)) := by
      by_contra hnot
      exact hxnot ⟨subset_closure hxs, hnot⟩
    have hspan : affineSpan ℝ (s : Set E) = ⊤ :=
      interior_convexHull_nonempty_iff_affineSpan_eq_top.mp ⟨x, hxint⟩
    have hrange : Set.range ((↑) : s → E) = (s : Set E) := by ext y; simp
    have hcard := (K.indep hs).affineSpan_eq_top_iff_card_eq_finrank_add_one
    rw [hrange, Fintype.card_coe] at hcard
    exact mem_iUnion₂.mpr ⟨s, ⟨hs, hcard.mp hspan⟩, hxs⟩
  exact closure_minimal ((hD.open_subset_closure_inter hU).trans
    (closure_minimal hsub hclosed)) hclosed

private lemma closedStar_subset_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (x : E) : closedStar K x ⊆ K.space :=
  iUnion₂_subset fun _ hs => K.convexHull_subset_space hs.1

private lemma mem_closedStar_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) {v : E} (hv : {v} ∈ K.faces) :
    v ∈ closedStar K v :=
  mem_biUnion (x := ({v} : Finset E))
    ⟨hv, subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self v))⟩
    (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self v)))

private lemma exists_isSubdivision_closedStar_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E3 X]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {g : E → X}
    (hg : ContinuousOn g K.space) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, IsSubdivision K' K ∧ K'.faces.Finite ∧
      ∀ v, {v} ∈ K'.faces → ∃ e ∈ atlas E3 X, closedStar K' v ⊆ g ⁻¹' e.source := by
  classical
  have hU : ∀ x : X, ∃ U : Set E, IsOpen U ∧
      g ⁻¹' (chartAt E3 x).source ∩ K.space = U ∩ K.space :=
    fun x => continuousOn_iff'.mp hg _ (chartAt E3 x).open_source
  choose U hUopen hUeq using hU
  have hcover : K.space ⊆ ⋃ x : X, U x := by
    intro y hy
    have hmem : y ∈ g ⁻¹' (chartAt E3 (g y)).source ∩ K.space :=
      ⟨mem_chart_source _ (g y), hy⟩
    rw [hUeq] at hmem
    exact mem_iUnion.mpr ⟨g y, hmem.1⟩
  obtain ⟨K', hK', hfin, hstars⟩ := exists_isSubdivision_closedStars_subset_cover K U
    (fun x => (hUopen x).preimage continuous_subtype_val) hcover
  refine ⟨K', hK', hfin, fun v hv => ?_⟩
  obtain ⟨x, hx⟩ := hstars {v} hv
  refine ⟨chartAt E3 x, chart_mem_atlas _ x, fun y hy => ?_⟩
  have hyK : y ∈ K.space := hK'.space_eq ▸ closedStar_subset_space K' v hy
  have hmem : y ∈ U x ∩ K.space :=
    ⟨hx (mem_iUnion₂.mpr ⟨v, Finset.mem_singleton_self v, hy⟩), hyK⟩
  rw [← hUeq] at hmem
  exact hmem.1

private lemma exists_finite_hPolytope_cover {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {S : Set E}
    (hS : IsCompact S) (hf : IsPiecewiseAffineOn f S) :
    ∃ (m : ℕ) (C : Fin m → Set E) (A : Fin m → E →ᵃ[ℝ] F),
      (∀ i, IsHPolytope (C i) ∧ C i ⊆ S ∧ EqOn f (A i) (C i)) ∧ S = ⋃ i, C i := by
  classical
  choose! ι hι Cs As hCA hnhds using hf
  choose! u hu using fun x (hx : x ∈ S) => mem_nhdsWithin.mp (hnhds x hx)
  obtain ⟨t, ht, hcover⟩ := hS.elim_nhds_subcover u
    fun x hx => (hu x hx).1.mem_nhds (hu x hx).2.1
  have hfin_sig : Finite (Σ x : t, ι x) := by
    have : ∀ x : t, Finite (ι x) := fun x => hι x (ht x x.2)
    infer_instance
  let e := (Finite.equivFin (Σ x : t, ι x)).symm
  refine ⟨Nat.card (Σ x : t, ι x), fun i => Cs (e i).1 (e i).2, fun i => As (e i).1 (e i).2,
    fun i => hCA (e i).1 (ht _ (e i).1.2) (e i).2, ?_⟩
  apply Subset.antisymm
  · intro y hy
    obtain ⟨x, hxt, hyu⟩ := mem_iUnion₂.mp (hcover hy)
    obtain ⟨j, hyj⟩ := mem_iUnion.mp ((hu x (ht x hxt)).2.2 ⟨hyu, hy⟩)
    refine mem_iUnion.mpr ⟨e.symm ⟨⟨x, hxt⟩, j⟩, ?_⟩
    have hback : e (e.symm ⟨⟨x, hxt⟩, j⟩) = ⟨⟨x, hxt⟩, j⟩ := Equiv.apply_symm_apply e _
    rw [hback]
    exact hyj
  · exact iUnion_subset fun i => (hCA (e i).1 (ht _ (e i).1.2) (e i).2).2.1

private lemma closedStar_subset_of_isSubdivision {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K'' K' : Geometry.SimplicialComplex ℝ E} (hsub : IsSubdivision K'' K')
    {w v : E} {σ : Finset E} (hσ : σ ∈ K'.faces) (hwσ : w ∈ openSimplex σ) (hvσ : v ∈ σ) :
    closedStar K'' w ⊆ closedStar K' v := by
  intro x hx
  obtain ⟨τ, ⟨hτ, hwτ⟩, hxτ⟩ := mem_iUnion₂.mp hx
  obtain ⟨σ', hσ', hτσ'⟩ := hsub.exists_face_subset hτ
  have hwσ' : w ∈ convexHull ℝ (σ' : Set E) := hτσ' hwτ
  have hσσ' : σ ⊆ σ' := face_subset_of_mem_openSimplex_of_mem_convexHull K' hσ hσ' hwσ hwσ'
  have hvσ' : v ∈ convexHull ℝ (σ' : Set E) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (hσσ' hvσ))
  exact mem_biUnion (x := σ') ⟨hσ', hvσ'⟩ (hτσ' hxτ)

private lemma mem_openSimplex_vertex_centroid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] {s : Finset E} {v : E} (hv : v ∈ s) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 - ε) • v + ε • s.centroid ℝ id ∈ openSimplex s := by
  have hsne : s.Nonempty := ⟨v, hv⟩
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hsne.card_pos
  let w : E → ℝ := fun u => (if u = v then 1 - ε else 0) + ε / (s.card : ℝ)
  refine ⟨w, ?_, ?_, ?_⟩
  · intro u _
    have h1 : 0 ≤ (if u = v then 1 - ε else 0) := by
      split_ifs <;> linarith
    have h2 : 0 < ε / (s.card : ℝ) := div_pos hε0 hcard_pos
    linarith
  · simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hv,
      Finset.sum_const, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hcard_pos.ne']
    ring
  · have hcent : s.centroid ℝ id = ∑ u ∈ s, ((s.card : ℝ)⁻¹ • u) := by
      rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
        (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ s hsne)]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [Finset.centroidWeights_apply]
    simp_rw [w, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      if_pos hv, hcent, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [smul_smul, div_eq_mul_inv]

private lemma exists_mem_openSimplex_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] {s : Finset E} {v : E} (hv : v ∈ s) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ openSimplex s, x ∈ Metric.ball v r := by
  let d : ℝ := dist (s.centroid ℝ id) v
  let ε : ℝ := min (1 / 2) (r / (2 * (d + 1)))
  have hd : 0 ≤ d := dist_nonneg
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hr (by positivity))
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨(1 - ε) • v + ε • s.centroid ℝ id, mem_openSimplex_vertex_centroid hv hε0 hε1, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hsub : (1 - ε) • v + ε • s.centroid ℝ id - v = ε • (s.centroid ℝ id - v) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hε0, ← dist_eq_norm]
  have hεr : ε ≤ r / (2 * (d + 1)) := min_le_right _ _
  calc
    ε * d ≤ (r / (2 * (d + 1))) * d := mul_le_mul_of_nonneg_right hεr hd
    _ = (r / 2) * (d / (d + 1)) := by field_simp
    _ < (r / 2) * 1 := by
      apply mul_lt_mul_of_pos_left _ (by linarith)
      rw [div_lt_one (by linarith)]
      linarith
    _ < r := by linarith

private lemma exists_unit_orth_of_finrank_lt {S : Submodule ℝ E3}
    (hS : Module.finrank ℝ S < 3) :
    ∃ n : E3, n ∈ Sᗮ ∧ ‖n‖ = 1 := by
  have hadd := Submodule.finrank_add_finrank_orthogonal S
  have h3 : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  have hpos : 0 < Module.finrank ℝ Sᗮ := by omega
  have hnt : Nontrivial Sᗮ := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : Sᗮ)
  have hvn : (v : E3) ≠ 0 := fun h0 => hv (Subtype.ext h0)
  have hnorm : 0 < ‖(v : E3)‖ := norm_pos_iff.mpr hvn
  refine ⟨‖(v : E3)‖⁻¹ • (v : E3), Sᗮ.smul_mem _ v.2, ?_⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm.ne']

private lemma vectorSpan_card_three_finrank {t' : Finset E3}
    (ht' : AffineIndependent ℝ ((↑) : t' → E3)) (hcard : t'.card = 3) :
    Module.finrank ℝ (vectorSpan ℝ (t' : Set E3)) = 2 := by
  have h := ht'.finrank_vectorSpan (Fintype.card_coe t' ▸ hcard)
  have hrange : Set.range ((↑) : t' → E3) = (t' : Set E3) := by ext y; simp
  rwa [hrange] at h

private lemma mem_vectorSpan_eq_sum_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] {t : Finset E} (_ : t.Nonempty) {v : E}
    (hv : v ∈ vectorSpan ℝ (t : Set E)) :
    ∃ α : E → ℝ, ∑ u ∈ t, α u = 0 ∧ ∑ u ∈ t, α u • u = v := by
  rw [vectorSpan_def] at hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_vsub.mp hx
    have ha' : a ∈ t := Finset.mem_coe.mp ha
    have hb' : b ∈ t := Finset.mem_coe.mp hb
    refine ⟨fun u => (if u = a then 1 else 0) - (if u = b then 1 else 0), ?_, ?_⟩
    · simp [Finset.sum_sub_distrib, Finset.sum_ite_eq', ha', hb']
    · simp [sub_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq', ha', hb', vsub_eq_sub]
  · exact ⟨fun _ => 0, by simp, by simp⟩
  · rintro _ _ _ _ ⟨α₁, hα₁0, hα₁v⟩ ⟨α₂, hα₂0, hα₂v⟩
    refine ⟨fun u => α₁ u + α₂ u, by rw [Finset.sum_add_distrib, hα₁0, hα₂0, add_zero],
      by simp_rw [add_smul]; rw [Finset.sum_add_distrib, hα₁v, hα₂v]⟩
  · rintro c _ _ ⟨α, hα0, hαv⟩
    refine ⟨fun u => c * α u, by rw [← Finset.mul_sum, hα0, mul_zero],
      by simp_rw [mul_smul, ← Finset.smul_sum, hαv]⟩

private lemma triangle_link_ncard_two_local (L : Geometry.SimplicialComplex ℝ E3) [Finite L.faces]
    {t' : Finset E3} (ht' : t' ∈ L.faces) (hcard : t'.card = 3)
    {x₀ : E3} (hx₀ : x₀ ∈ openSimplex t') {δ : ℝ} (hδ : 0 < δ)
    (hball : Metric.ball x₀ δ ⊆ L.space)
    (havoid : ∀ σ ∈ L.faces, ¬ t' ⊆ σ → Disjoint (Metric.ball x₀ δ) (convexHull ℝ (σ : Set E3))) :
    ({q : E3 | {q} ∈ L.faces ∧ Disjoint t' {q} ∧ t' ∪ {q} ∈ L.faces} : Set E3).ncard = 2 := by
  classical
  have htne : t'.Nonempty := Finset.card_pos.mp (by omega)
  have hfinV : Module.finrank ℝ (vectorSpan ℝ (t' : Set E3)) = 2 :=
    vectorSpan_card_three_finrank (L.indep ht') hcard
  obtain ⟨n, hn_orth, hn_norm⟩ := exists_unit_orth_of_finrank_lt
    (by omega : Module.finrank ℝ (vectorSpan ℝ (t' : Set E3)) < 3)
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn_norm, one_pow]
  have hx₀_mem_aff : x₀ ∈ affineSpan ℝ (t' : Set E3) :=
    convexHull_subset_affineSpan _ (openSimplex_subset_convexHull t' hx₀)
  have horth_aff : ∀ u ∈ affineSpan ℝ (t' : Set E3), ⟪u - x₀, n⟫ = 0 := by
    intro u hu
    have hsub : u - x₀ ∈ vectorSpan ℝ (t' : Set E3) := by
      simpa [vsub_eq_sub, direction_affineSpan] using AffineSubspace.vsub_mem_direction hu hx₀_mem_aff
    exact (Submodule.mem_orthogonal _ _).mp hn_orth _ hsub
  have horth_mem_V : ∀ v : E3, ⟪v, n⟫ = 0 → v ∈ vectorSpan ℝ (t' : Set E3) := by
    intro v hv
    have hle : (vectorSpan ℝ (t' : Set E3)) ≤ (ℝ ∙ n)ᗮ := by
      intro y hy
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact (Submodule.mem_orthogonal _ _).mp hn_orth y hy
    have hfin_orth : Module.finrank ℝ (ℝ ∙ n)ᗮ = 2 := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ n)
      have h2 : Module.finrank ℝ (ℝ ∙ n) = 1 := finrank_span_singleton
        (by intro h0; rw [h0, norm_zero] at hn_norm; norm_num at hn_norm)
      have h3 : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
      omega
    have heq : vectorSpan ℝ (t' : Set E3) = (ℝ ∙ n)ᗮ :=
      Submodule.eq_of_le_of_finrank_eq hle (by omega)
    rw [heq, Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact hv
  have hray : ∀ (s : ℝ) (_ : s = 1 ∨ s = -1) (q : E3),
      q ∉ t' → insert q t' ∈ L.faces → 0 < s * ⟪q - x₀, n⟫ →
      ∃ η₀ > 0, ∀ η, 0 < η → η < η₀ → x₀ + (η * s) • n ∈ openSimplex (insert q t') := by
    intro s hs q hqt _ hpos
    let c : ℝ := ⟪q - x₀, n⟫
    have hsc_pos : 0 < s * c := hpos
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    let v : E3 := (q - x₀) - c • n
    have hv_orth : ⟪v, n⟫ = 0 := by
      simp [v, inner_sub_left, inner_smul_left, hn_norm, c]
    have hv_mem : v ∈ vectorSpan ℝ (t' : Set E3) := horth_mem_V v hv_orth
    obtain ⟨α, hα0, hαv⟩ := mem_vectorSpan_eq_sum_zero htne hv_mem
    obtain ⟨w, hwpos, hw1, hwx₀⟩ := hx₀
    have hinv_pos : 0 < (s * c)⁻¹ := inv_pos.mpr hsc_pos
    have hmin_pos : ∀ u ∈ t', 0 < w u / ((s * c)⁻¹ * (w u + |α u| + 1)) := fun u hu =>
      div_pos (hwpos u hu) (mul_pos hinv_pos (by linarith [hwpos u hu, abs_nonneg (α u)]))
    let bound : ℝ := Finset.inf' t' htne (fun u => w u / ((s * c)⁻¹ * (w u + |α u| + 1)))
    have hbound_pos : 0 < bound := (Finset.lt_inf'_iff htne).mpr hmin_pos
    refine ⟨min bound (s * c), lt_min hbound_pos hsc_pos, fun η hη0 hηlt => ?_⟩
    have hηb : η < bound := lt_of_lt_of_le hηlt (min_le_left _ _)
    let lam : ℝ := η * (s * c)⁻¹
    have hlam_pos : 0 < lam := mul_pos hη0 hinv_pos
    let μ : E3 → ℝ := fun u => if u = q then lam else w u - lam * w u - lam * α u
    refine ⟨μ, ?_, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hut
      · simp [μ, hlam_pos]
      · have huq : u ≠ q := fun h => hqt (h ▸ hut)
        simp only [μ, if_neg huq]
        have hlt_u : η < w u / ((s * c)⁻¹ * (w u + |α u| + 1)) :=
          lt_of_lt_of_le hηb (Finset.inf'_le _ hut)
        have hden_pos : 0 < (s * c)⁻¹ * (w u + |α u| + 1) :=
          mul_pos hinv_pos (by linarith [hwpos u hut, abs_nonneg (α u)])
        have hmul : η * ((s * c)⁻¹ * (w u + |α u| + 1)) < w u := (lt_div_iff₀ hden_pos).mp hlt_u
        have hlam_le : lam * (w u + α u) < w u := by
          have : lam * (w u + α u) ≤ lam * (w u + |α u| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [le_abs_self (α u)]) hlam_pos.le
          have hmul' : lam * (w u + |α u| + 1) < w u := by simpa [lam, mul_assoc] using hmul
          linarith
        linarith
    · rw [Finset.sum_insert hqt]
      have hcongr : ∑ u ∈ t', μ u = ∑ u ∈ t', (w u - lam * w u - lam * α u) :=
        Finset.sum_congr rfl fun u hu => by simp [μ, ne_of_mem_of_not_mem hu hqt]
      rw [hcongr]
      simp only [μ, if_true, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, hα0]
      ring
    · rw [Finset.sum_insert hqt]
      have hcongr : ∑ u ∈ t', μ u • u = ∑ u ∈ t', ((1 - lam) * w u - lam * α u) • u :=
        Finset.sum_congr rfl fun u hu => by
          simp only [μ, if_neg (ne_of_mem_of_not_mem hu hqt)]
          congr 1; ring
      rw [hcongr]
      simp only [μ, if_true, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum,
        hwx₀, hαv]
      have hnv : q - x₀ - v = c • n := by simp [v]
      have hcs : lam * c = η * s := by
        simp only [lam]
        have : s * c ≠ 0 := hsc_pos.ne'
        calc η * (s * c)⁻¹ * c = η * (s * s) * (s * c)⁻¹ * c := by rw [hs2, mul_one]
          _ = η * s * ((s * c) * (s * c)⁻¹) := by ring
          _ = η * s := by rw [mul_inv_cancel₀ this, mul_one]
      have h1 : lam • q + ((1 - lam) • x₀ - lam • v) = x₀ + (η * s) • n := by
        calc
          lam • q + ((1 - lam) • x₀ - lam • v)
              = x₀ + lam • (q - x₀ - v) := by module
          _ = x₀ + lam • (c • n) := by rw [hnv]
          _ = x₀ + (lam * c) • n := by rw [smul_smul]
          _ = x₀ + (η * s) • n := by rw [hcs]
      rw [smul_smul η s n, ← h1]
      module
  have hex_side : ∀ (s : ℝ), (s = 1 ∨ s = -1) →
      ∃ q : E3, q ∉ t' ∧ insert q t' ∈ L.faces ∧ 0 < s * ⟪q - x₀, n⟫ := by
    intro s hs
    have habs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    let y : E3 := x₀ + ((δ / 2) * s) • n
    have hy_ball : y ∈ Metric.ball x₀ δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by linarith : (0 : ℝ) < δ / 2), habs, hn_norm, mul_one]
      linarith
    obtain ⟨σ, hσ, hyσ⟩ := exists_face_mem_openSimplex L (hball hy_ball)
    have htσ : t' ⊆ σ := by
      by_contra hnot
      exact Set.disjoint_left.mp (havoid σ hσ hnot) hy_ball (openSimplex_subset_convexHull σ hyσ)
    have hyn : ⟪y - x₀, n⟫ = (δ / 2) * s := by
      simp [y, inner_smul_left, hn_norm]
    have hys : 0 < s * ⟪y - x₀, n⟫ := by
      rw [hyn]
      have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      have : s * ((δ / 2) * s) = δ / 2 := by linear_combination (δ / 2) * hs2
      linarith
    have hσ_ne : σ ≠ t' := by
      intro heq
      rw [heq] at hyσ
      have h0 := horth_aff y (convexHull_subset_affineSpan _ (openSimplex_subset_convexHull t' hyσ))
      rw [h0, mul_zero] at hys
      exact lt_irrefl 0 hys
    have hcard_le : σ.card ≤ 4 := by
      have h := card_le_finrank_succ_of_mem_faces L hσ
      rw [finrank_euclideanSpace_fin] at h
      exact h
    have hcard_gt : 3 < σ.card := by
      rw [← hcard]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨htσ, hσ_ne.symm⟩)
    have hdiff_card : (σ \ t').card = 1 := by rw [Finset.card_sdiff_of_subset htσ]; omega
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hqσ : q ∈ σ := (Finset.mem_sdiff.mp (hq_eq ▸ Finset.mem_singleton_self q)).1
    have hqt : q ∉ t' := (Finset.mem_sdiff.mp (hq_eq ▸ Finset.mem_singleton_self q)).2
    have hσ_eq : σ = insert q t' := by
      ext u
      by_cases hu : u ∈ t'
      · simp [htσ hu, hu]
      · simp only [Finset.mem_insert, hu, or_false]
        constructor
        · intro huσ
          have : u ∈ σ \ t' := Finset.mem_sdiff.mpr ⟨huσ, hu⟩
          rw [hq_eq, Finset.mem_singleton] at this
          exact this
        · rintro rfl; exact hqσ
    rw [hσ_eq] at hσ hyσ
    obtain ⟨w, hwpos, hw1, hwy⟩ := hyσ
    have hinner : ⟪y - x₀, n⟫ = w q * ⟪q - x₀, n⟫ := by
      have hy_sub : y - x₀ = ∑ u ∈ insert q t', w u • (u - x₀) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hwy, hw1, one_smul]
      rw [hy_sub, sum_inner, Finset.sum_insert hqt]
      have hrest : ∑ u ∈ t', ⟪w u • (u - x₀), n⟫ = 0 := Finset.sum_eq_zero fun u hu => by
        rw [real_inner_smul_left, horth_aff u (subset_affineSpan ℝ _ (Finset.mem_coe.mpr hu)), mul_zero]
      rw [hrest, add_zero, real_inner_smul_left]
    have hpos_q : 0 < s * ⟪q - x₀, n⟫ := by
      have hwq : 0 < w q := hwpos q (Finset.mem_insert_self q t')
      rw [hinner] at hys
      have : 0 < w q * (s * ⟪q - x₀, n⟫) := by linarith
      exact pos_of_mul_pos_right this hwq.le
    exact ⟨q, hqt, hσ, hpos_q⟩
  obtain ⟨q₁, hq₁t, hq₁f, hq₁pos⟩ := hex_side 1 (Or.inl rfl)
  obtain ⟨q₂, hq₂t, hq₂f, hq₂pos⟩ := hex_side (-1) (Or.inr rfl)
  have hq₁₂ : q₁ ≠ q₂ := fun h => by subst h; linarith
  have hset : ({q : E3 | {q} ∈ L.faces ∧ Disjoint t' {q} ∧ t' ∪ {q} ∈ L.faces} : Set E3) = {q₁, q₂} := by
    ext q
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨_, hdisj, hunion⟩
      have hqt : q ∉ t' := fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_singleton_self q)
      have hins : insert q t' ∈ L.faces := by
        rwa [show insert q t' = t' ∪ {q} by ext u; simp]
      have hcne : ⟪q - x₀, n⟫ ≠ 0 := by
        intro h0
        have hmem : q - x₀ ∈ vectorSpan ℝ (t' : Set E3) := horth_mem_V _ h0
        obtain ⟨α, hα0, hαv⟩ := mem_vectorSpan_eq_sum_zero htne hmem
        obtain ⟨w, _, hw1, hwx₀⟩ := hx₀
        have : ∃ c : E3 → ℝ, ∑ u ∈ t', c u = 1 ∧ ∑ u ∈ t', c u • u = q :=
          ⟨fun u => α u + w u, by rw [Finset.sum_add_distrib, hα0, hw1, zero_add],
           by simp_rw [add_smul]; rw [Finset.sum_add_distrib, hαv, hwx₀, sub_add_cancel]⟩
        exact ((affineIndependent_insert_iff hqt (L.indep ht')).mp (L.indep hins)) this
      rcases lt_or_gt_of_ne hcne with hneg | hpos
      · right
        obtain ⟨η₁, hη₁, hr₁⟩ := hray (-1) (Or.inr rfl) q hqt hins (by linarith)
        obtain ⟨η₂, hη₂, hr₂⟩ := hray (-1) (Or.inr rfl) q₂ hq₂t hq₂f hq₂pos
        let η := min η₁ η₂ / 2
        have hη0 : 0 < η := div_pos (lt_min hη₁ hη₂) (by norm_num)
        have hm₁ := hr₁ η hη0 (lt_of_lt_of_le (half_lt_self (lt_min hη₁ hη₂)) (min_le_left _ _))
        have hm₂ := hr₂ η hη0 (lt_of_lt_of_le (half_lt_self (lt_min hη₁ hη₂)) (min_le_right _ _))
        have heq := face_eq_of_mem_openSimplex L hins hq₂f hm₁ hm₂
        have hmem : q ∈ insert q₂ t' := heq ▸ Finset.mem_insert_self q t'
        exact (Finset.mem_insert.mp hmem).resolve_right hqt
      · left
        obtain ⟨η₁, hη₁, hr₁⟩ := hray 1 (Or.inl rfl) q hqt hins (by linarith)
        obtain ⟨η₂, hη₂, hr₂⟩ := hray 1 (Or.inl rfl) q₁ hq₁t hq₁f hq₁pos
        let η := min η₁ η₂ / 2
        have hη0 : 0 < η := div_pos (lt_min hη₁ hη₂) (by norm_num)
        have hm₁ := hr₁ η hη0 (lt_of_lt_of_le (half_lt_self (lt_min hη₁ hη₂)) (min_le_left _ _))
        have hm₂ := hr₂ η hη0 (lt_of_lt_of_le (half_lt_self (lt_min hη₁ hη₂)) (min_le_right _ _))
        have heq := face_eq_of_mem_openSimplex L hins hq₁f hm₁ hm₂
        have hmem : q ∈ insert q₁ t' := heq ▸ Finset.mem_insert_self q t'
        exact (Finset.mem_insert.mp hmem).resolve_right hqt
    · rintro (hq | hq)
      · rw [hq]
        refine ⟨L.down_closed hq₁f (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
          (Finset.singleton_nonempty _), Finset.disjoint_singleton_right.mpr hq₁t, ?_⟩
        rwa [show t' ∪ {q₁} = insert q₁ t' by ext u; simp]
      · rw [hq]
        refine ⟨L.down_closed hq₂f (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
          (Finset.singleton_nonempty _), Finset.disjoint_singleton_right.mpr hq₂t, ?_⟩
        rwa [show t' ∪ {q₂} = insert q₂ t' by ext u; simp]
  rw [hset, Set.ncard_pair hq₁₂]

private lemma weights_continuousOn_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] {σ : Finset E}
    (hσ : AffineIndependent ℝ ((↑) : σ → E)) {w : E} (hw : w ∈ σ) :
    ContinuousOn (fun y => weights σ y w) (convexHull ℝ (σ : Set E)) := by
  obtain ⟨A, hA⟩ := exists_affineMap_eqOn hσ (fun u => if u = w then (1 : ℝ) else 0)
  have hA0 : ∀ z : E, A z = A.linear z + A 0 := fun z => by
    have := A.map_vadd 0 z
    simpa [vadd_eq_add] using this
  have heq : EqOn (fun y => weights σ y w) A (convexHull ℝ (σ : Set E)) := by
    intro y hy
    have hsp := weights_spec hy
    have hAy : A y = ∑ u ∈ σ, weights σ y u * A u := by
      conv_lhs => rw [← hsp.2.2]
      rw [hA0, map_sum]
      calc
        (∑ u ∈ σ, A.linear (weights σ y u • u)) + A 0
            = (∑ u ∈ σ, weights σ y u * A.linear u) + (∑ u ∈ σ, weights σ y u) * A 0 := by
              rw [hsp.2.1, one_mul]
              congr 1
              exact Finset.sum_congr rfl fun u _ => by rw [map_smul, smul_eq_mul]
        _ = ∑ u ∈ σ, (weights σ y u * A.linear u + weights σ y u * A 0) := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        _ = ∑ u ∈ σ, weights σ y u * A u := Finset.sum_congr rfl fun u _ => by
              rw [hA0 u, mul_add]
    rw [hAy]
    have hsum : ∑ u ∈ σ, weights σ y u * A u = ∑ u ∈ σ, if u = w then weights σ y u else 0 := by
      refine Finset.sum_congr rfl fun u hu => by rw [hA u hu]; split_ifs <;> ring
    rw [hsum, Finset.sum_ite_eq', if_pos hw]
  exact A.continuous_of_finiteDimensional.continuousOn.congr heq

private lemma edge_link_connected_local (L : Geometry.SimplicialComplex ℝ E3) [Finite L.faces]
    {p' r' : E3} (hpr : p' ≠ r') (ht' : ({p', r'} : Finset E3) ∈ L.faces)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hball : Metric.ball ((1 - ε) • p' + ε • r') δ₀ ⊆ L.space)
    (havoid : ∀ σ ∈ L.faces, ¬ ({p', r'} : Finset E3) ⊆ σ →
      Disjoint (Metric.ball ((1 - ε) • p' + ε • r') δ₀) (convexHull ℝ (σ : Set E3)))
    (hne_link : (⋃ u ∈ {u | u ∈ L.faces ∧ Disjoint ({p', r'} : Finset E3) u ∧
        ({p', r'} : Finset E3) ∪ u ∈ L.faces}, convexHull ℝ (u : Set E3)).Nonempty) :
    IsConnected (⋃ u ∈ {u | u ∈ L.faces ∧ Disjoint ({p', r'} : Finset E3) u ∧
      ({p', r'} : Finset E3) ∪ u ∈ L.faces}, convexHull ℝ (u : Set E3)) := by
  classical
  let t' : Finset E3 := {p', r'}
  let linkF : Set (Finset E3) := {u | u ∈ L.faces ∧ Disjoint t' u ∧ t' ∪ u ∈ L.faces}
  let C_L : Set E3 := ⋃ u ∈ linkF, convexHull ℝ (u : Set E3)
  let x₀ : E3 := (1 - ε) • p' + ε • r'
  let ve : E3 := r' - p'
  have hve_ne : ve ≠ 0 := sub_ne_zero.mpr hpr.symm
  have hve_sq : 0 < ‖ve‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hve_ne)
  let α : E3 → ℝ := fun z => ⟪z - x₀, ve⟫ / ‖ve‖ ^ 2
  let perp : E3 → E3 := fun z => (z - x₀) - α z • ve
  have hperp_orth : ∀ z, ⟪perp z, ve⟫ = 0 := fun z => by
    simp only [perp, α, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
      conj_trivial]
    rw [div_mul_cancel₀ _ hve_sq.ne', sub_self]
  have hperp_cont : Continuous perp := by
    have hα : Continuous α := ((continuous_id.sub continuous_const).inner continuous_const).div_const _
    exact (continuous_id.sub continuous_const).sub (hα.smul continuous_const)
  have hα_cont : Continuous α :=
    ((continuous_id.sub continuous_const).inner continuous_const).div_const _
  have hCL_compact : IsCompact C_L :=
    ((Set.toFinite L.faces).subset fun _ hu => hu.1).isCompact_biUnion
      fun u _ => u.finite_toSet.isCompact_convexHull ℝ
  have hperp_pos : ∀ b ∈ C_L, 0 < ‖perp b‖ := by
    intro b hb
    rw [norm_pos_iff]
    intro h0
    obtain ⟨u, ⟨huF, hdisj, hunion⟩, hbu⟩ := mem_iUnion₂.mp hb
    have hb_eq : b = x₀ + α b • ve :=
      (eq_add_of_sub_eq (sub_eq_zero.mp h0)).trans (add_comm _ _)
    have hb_comb : b = (1 - ε - α b) • p' + (ε + α b) • r' := by
      have h1 : x₀ + α b • ve = (1 - ε - α b) • p' + (ε + α b) • r' := by
        simp only [x₀, ve]; module
      exact hb_eq.trans h1
    obtain ⟨w, hw0, hw1, hwb⟩ := mem_convexHull_iff_exists_weights.mp hbu
    let a : E3 → ℝ := fun v =>
      if v = p' then -(1 - ε - α b) else if v = r' then -(ε + α b) else w v
    have hdisj_p : p' ∉ u := fun h => Finset.disjoint_left.mp hdisj (by simp [t']) h
    have hdisj_r : r' ∉ u := fun h => Finset.disjoint_left.mp hdisj (by simp [t']) h
    have ha_u : ∀ v ∈ u, a v = w v := fun v hv => by
      have hvp : v ≠ p' := fun h => hdisj_p (h ▸ hv)
      have hvr : v ≠ r' := fun h => hdisj_r (h ▸ hv)
      simp [a, hvp, hvr]
    have ha0 : ∑ v ∈ t' ∪ u, a v = 0 := by
      rw [Finset.sum_union hdisj,
        show ∑ v ∈ u, a v = ∑ v ∈ u, w v from Finset.sum_congr rfl ha_u, hw1]
      simp only [t', Finset.sum_pair hpr, a, if_true, if_neg hpr.symm]
      ring
    have ha1 : ∑ v ∈ t' ∪ u, a v • v = 0 := by
      rw [Finset.sum_union hdisj,
        show ∑ v ∈ u, a v • v = ∑ v ∈ u, w v • v from
          Finset.sum_congr rfl fun v hv => by rw [ha_u v hv], hwb]
      simp only [t', Finset.sum_pair hpr, a, if_true, if_neg hpr.symm]
      have hsum : -(1 - ε - α b) • p' + -(ε + α b) • r' +
          ((1 - ε - α b) • p' + (ε + α b) • r') = 0 := by module
      calc
        -(1 - ε - α b) • p' + -(ε + α b) • r' + b
            = -(1 - ε - α b) • p' + -(ε + α b) • r' +
                ((1 - ε - α b) • p' + (ε + α b) • r') := congrArg _ hb_comb
        _ = 0 := hsum
    have hzero := eq_zero_of_sum_eq_zero_of_affineIndependent (L.indep hunion) ha0 ha1
    have hsum0 : ∑ v ∈ u, w v = 0 := Finset.sum_eq_zero fun v hv => by
      rw [← ha_u v hv]
      exact hzero v (Finset.mem_union_right t' hv)
    linarith
  obtain ⟨b_min, hb_min, hmin⟩ := hCL_compact.exists_isMinOn hne_link (continuous_norm.comp hperp_cont).continuousOn
  let m₀ : ℝ := ‖perp b_min‖
  have hm₀ : 0 < m₀ := hperp_pos b_min hb_min
  have hratio_cont : ContinuousOn (fun b => |α b| / ‖perp b‖) C_L :=
    (continuous_abs.comp hα_cont).continuousOn.div (continuous_norm.comp hperp_cont).continuousOn
      fun b hb => (hperp_pos b hb).ne'
  obtain ⟨b_max, hb_max, hmax⟩ := hCL_compact.exists_isMaxOn hne_link hratio_cont
  let M : ℝ := |α b_max| / ‖perp b_max‖
  have hM : 0 ≤ M := div_nonneg (abs_nonneg _) (norm_nonneg _)
  let ρ : ℝ := min (δ₀ / 4) (min (m₀ / 4) (ε / (4 * (M + 1))))
  have hρ_pos : 0 < ρ := lt_min (by linarith) (lt_min (by linarith) (div_pos hε0 (by positivity)))
  have hρ_δ : 2 * ρ < δ₀ := by
    have : ρ ≤ δ₀ / 4 := min_le_left _ _
    linarith
  have hρ_m : ρ ≤ m₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_M : 2 * ρ * (M + 1) < ε := by
    have h1 : ρ ≤ ε / (4 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hpos : 0 < 4 * (M + 1) := by positivity
    have h2 : ρ * (4 * (M + 1)) ≤ ε := (le_div_iff₀ hpos).mp h1
    linarith [mul_pos hρ_pos (by positivity : (0 : ℝ) < M + 1)]
  let P : Submodule ℝ E3 := (ℝ ∙ ve)ᗮ
  have hfinP : Module.finrank ℝ P = 2 := by
    have h1 : Module.finrank ℝ (ℝ ∙ ve) + Module.finrank ℝ P = Module.finrank ℝ E3 :=
      Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ve)
    have h2 : Module.finrank ℝ (ℝ ∙ ve) = 1 := finrank_span_singleton hve_ne
    have h3 : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
    omega
  let S : Set E3 := (fun v : P => x₀ + (v : E3)) '' Metric.sphere (0 : P) ρ
  have hS_conn : IsConnected S := by
    have hrank : 1 < Module.rank ℝ P := by
      rw [← Module.finrank_eq_rank, hfinP]; norm_num
    have hsph : IsConnected (Metric.sphere (0 : P) ρ) := isConnected_sphere hrank 0 hρ_pos.le
    exact hsph.image _ (continuous_const.add continuous_subtype_val).continuousOn
  have hS_ball : S ⊆ Metric.ball x₀ δ₀ := by
    rintro _ ⟨v, hv, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hv
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    change ‖(v : E3)‖ < δ₀
    have hv' : ‖(v : E3)‖ = ρ := hv
    linarith
  have hS_orth : ∀ y ∈ S, ⟪y - x₀, ve⟫ = 0 ∧ ‖y - x₀‖ = ρ := by
    rintro _ ⟨v, hv, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hv
    refine ⟨?_, ?_⟩
    · rw [add_sub_cancel_left]
      exact (Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.2)
    · rw [add_sub_cancel_left]; exact hv
  have hS_not_t' : ∀ y ∈ S, y ∉ convexHull ℝ (t' : Set E3) := by
    intro y hy hyc
    obtain ⟨w, _, hw1, hwy⟩ := mem_convexHull_iff_exists_weights.mp hyc
    have hy_eq : y - x₀ = (w r' - ε) • ve := by
      have hw' : w p' + w r' = 1 := by simpa [t', Finset.sum_pair hpr] using hw1
      have hwy' : w p' • p' + w r' • r' = y := by simpa [t', Finset.sum_pair hpr] using hwy
      have : w p' = 1 - w r' := by linarith
      rw [← hwy', this]; simp only [x₀, ve]; module
    have h0 : ⟪y - x₀, ve⟫ = 0 := (hS_orth y hy).1
    rw [hy_eq, real_inner_smul_left, real_inner_self_eq_norm_sq] at h0
    have hwr : w r' - ε = 0 := (mul_eq_zero.mp h0).resolve_right hve_sq.ne'
    have hnorm := (hS_orth y hy).2
    rw [hy_eq, hwr, zero_smul, norm_zero] at hnorm
    linarith
  -- Define canonical projection π : E3 → E3 on S
  let π_face (σ : Finset E3) (y : E3) : E3 :=
    (∑ w ∈ σ \ t', weights σ y w)⁻¹ • ∑ w ∈ σ \ t', weights σ y w • w
  let π (y : E3) : E3 :=
    if h : ∃ σ ∈ L.faces, y ∈ openSimplex σ then π_face h.choose y else 0
  have hπ_agree : ∀ σ ∈ L.faces, t' ⊆ σ → ∀ y ∈ S ∩ convexHull ℝ (σ : Set E3),
      0 < ∑ w ∈ σ \ t', weights σ y w ∧ π y = π_face σ y := by
    intro σ hσ htσ y ⟨hyS, hyσ⟩
    have hex : ∃ τ ∈ L.faces, y ∈ openSimplex τ := exists_face_mem_openSimplex L (hball (hS_ball hyS))
    let τ := hex.choose
    have hτ : τ ∈ L.faces := hex.choose_spec.1
    have hyτ : y ∈ openSimplex τ := hex.choose_spec.2
    have hτσ : τ ⊆ σ := face_subset_of_mem_openSimplex_of_mem_convexHull L hτ hσ hyτ hyσ
    have htτ : t' ⊆ τ := by
      by_contra hnot
      exact Set.disjoint_left.mp (havoid τ hτ hnot) (hS_ball hyS) (openSimplex_subset_convexHull τ hyτ)
    have hw_ext : ∀ u ∈ σ, weights σ y u = if u ∈ τ then weights τ y u else 0 := by
      have hsp := weights_spec (openSimplex_subset_convexHull τ hyτ)
      have hsum1 : ∑ u ∈ σ, (if u ∈ τ then weights τ y u else 0) = 1 := by
        rw [← Finset.sum_subset hτσ (fun u _ hu => by simp [hu])]
        simpa using hsp.2.1
      have hsumx : ∑ u ∈ σ, (if u ∈ τ then weights τ y u else 0) • u = y := by
        rw [← Finset.sum_subset hτσ (fun u _ hu => by simp [hu])]
        simpa using hsp.2.2
      exact weights_eq (L.indep hσ) hyσ hsum1 hsumx
    have hden_eq : ∑ u ∈ σ \ t', weights σ y u = ∑ u ∈ τ \ t', weights τ y u := by
      have hsub : τ \ t' ⊆ σ \ t' := Finset.sdiff_subset_sdiff hτσ (Finset.Subset.refl _)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun u hu => ?_
        have huτ : u ∈ τ := (Finset.mem_sdiff.mp hu).1
        rw [hw_ext u (hτσ huτ), if_pos huτ]
      · intro u hu hnot
        have huσ : u ∈ σ := (Finset.mem_sdiff.mp hu).1
        have hut : u ∉ t' := (Finset.mem_sdiff.mp hu).2
        have huτ : u ∉ τ := fun h => hnot (Finset.mem_sdiff.mpr ⟨h, hut⟩)
        rw [hw_ext u huσ, if_neg huτ]
    have hnum_eq : ∑ u ∈ σ \ t', weights σ y u • u = ∑ u ∈ τ \ t', weights τ y u • u := by
      have hsub : τ \ t' ⊆ σ \ t' := Finset.sdiff_subset_sdiff hτσ (Finset.Subset.refl _)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun u hu => ?_
        have huτ : u ∈ τ := (Finset.mem_sdiff.mp hu).1
        rw [hw_ext u (hτσ huτ), if_pos huτ]
      · intro u hu hnot
        have huσ : u ∈ σ := (Finset.mem_sdiff.mp hu).1
        have hut : u ∉ t' := (Finset.mem_sdiff.mp hu).2
        have huτ : u ∉ τ := fun h => hnot (Finset.mem_sdiff.mpr ⟨h, hut⟩)
        rw [hw_ext u huσ, if_neg huτ, zero_smul]
    have hpos_den : 0 < ∑ u ∈ τ \ t', weights τ y u := by
      have hne : (τ \ t').Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        have hteq : τ = t' := Finset.Subset.antisymm hemp htτ
        exact hS_not_t' y hyS (hteq ▸ openSimplex_subset_convexHull τ hyτ)
      obtain ⟨w₀, hw₀⟩ := hne
      have hwpos : 0 < weights τ y w₀ :=
        (mem_openSimplex_self_iff (L.indep hτ) (openSimplex_subset_convexHull τ hyτ)).mp hyτ w₀
          (Finset.mem_sdiff.mp hw₀).1
      exact lt_of_lt_of_le hwpos (Finset.single_le_sum
        (fun u hu => weights_nonneg (openSimplex_subset_convexHull τ hyτ) (Finset.mem_sdiff.mp hu).1)
        hw₀)
    refine ⟨hden_eq ▸ hpos_den, ?_⟩
    have hπy : π y = π_face τ y := dif_pos hex
    rw [hπy]
    simp only [π_face, hden_eq, hnum_eq]
  have hπ_cont : ContinuousOn π S := by
    let F_cov : Set (Finset E3) := {σ ∈ L.faces | t' ⊆ σ}
    have hF_fin : F_cov.Finite := (Set.toFinite L.faces).subset fun _ h => h.1
    have hScov : S = ⋃ σ ∈ F_cov, S ∩ convexHull ℝ (σ : Set E3) := by
      apply Subset.antisymm
      · intro y hyS
        obtain ⟨σ, hσ, hyσ⟩ := exists_face_mem_openSimplex L (hball (hS_ball hyS))
        have htσ : t' ⊆ σ := by
          by_contra hnot
          exact Set.disjoint_left.mp (havoid σ hσ hnot) (hS_ball hyS) (openSimplex_subset_convexHull σ hyσ)
        exact mem_biUnion ⟨hσ, htσ⟩ ⟨hyS, openSimplex_subset_convexHull σ hyσ⟩
      · exact iUnion₂_subset fun _ _ => inter_subset_left
    have hpiece : ∀ σ ∈ F_cov, ContinuousOn π (S ∩ convexHull ℝ (σ : Set E3)) := by
      intro σ ⟨hσ, htσ⟩
      have hden_c : ContinuousOn (fun y => ∑ w ∈ σ \ t', weights σ y w) (S ∩ convexHull ℝ (σ : Set E3)) :=
        continuousOn_finsetSum _ fun w hw =>
          (weights_continuousOn_of_mem (L.indep hσ) (Finset.mem_sdiff.mp hw).1).mono inter_subset_right
      have hnum_c : ContinuousOn (fun y => ∑ w ∈ σ \ t', weights σ y w • w) (S ∩ convexHull ℝ (σ : Set E3)) :=
        continuousOn_finsetSum _ fun w hw =>
          ((weights_continuousOn_of_mem (L.indep hσ) (Finset.mem_sdiff.mp hw).1).mono inter_subset_right).smul
            continuousOn_const
      have hpf_c : ContinuousOn (π_face σ) (S ∩ convexHull ℝ (σ : Set E3)) :=
        (hden_c.inv₀ fun y hy => (hπ_agree σ hσ htσ y hy).1.ne').smul hnum_c
      exact hpf_c.congr fun y hy => (hπ_agree σ hσ htσ y hy).2
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
    intro K hK
    have : Finite F_cov := hF_fin.to_subtype
    have hpre : (S.domRestrict π) ⁻¹' K =
        ⋃ σ : F_cov, {y : S | (y : E3) ∈ convexHull ℝ (σ.1 : Set E3)} ∩ (S.domRestrict π) ⁻¹' K := by
      ext y
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro hyK
        have hyS : (y : E3) ∈ ⋃ σ ∈ F_cov, S ∩ convexHull ℝ (σ : Set E3) := hScov ▸ y.2
        obtain ⟨σ, hσ, _, hyσ⟩ := mem_iUnion₂.mp hyS
        exact ⟨⟨σ, hσ⟩, hyσ, hyK⟩
      · rintro ⟨_, _, hyK⟩; exact hyK
    rw [hpre]
    refine isClosed_iUnion_of_finite fun σ => ?_
    have hcl : IsClosed {y : S | (y : E3) ∈ convexHull ℝ (σ.1 : Set E3)} :=
      (σ.1.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage continuous_subtype_val
    have hc : ContinuousOn (S.domRestrict π) {y : S | (y : E3) ∈ convexHull ℝ (σ.1 : Set E3)} :=
      (hpiece σ.1 σ.2).comp continuous_subtype_val.continuousOn fun y hy => ⟨y.2, hy⟩
    exact hc.preimage_isClosed_of_isClosed hcl hK
  have hπ_img : π '' S = C_L := by
    apply Subset.antisymm
    · rintro _ ⟨y, hyS, rfl⟩
      have hex : ∃ τ ∈ L.faces, y ∈ openSimplex τ := exists_face_mem_openSimplex L (hball (hS_ball hyS))
      let τ := hex.choose
      have hτ : τ ∈ L.faces := hex.choose_spec.1
      have hyτ : y ∈ openSimplex τ := hex.choose_spec.2
      have htτ : t' ⊆ τ := by
        by_contra hnot
        exact Set.disjoint_left.mp (havoid τ hτ hnot) (hS_ball hyS) (openSimplex_subset_convexHull τ hyτ)
      have hne : (τ \ t').Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hS_not_t' y hyS ((Finset.Subset.antisymm hemp htτ) ▸ openSimplex_subset_convexHull τ hyτ)
      have hlink : τ \ t' ∈ linkF := by
        refine ⟨L.down_closed hτ Finset.sdiff_subset hne, Finset.disjoint_sdiff, ?_⟩
        rwa [Finset.union_sdiff_of_subset htτ]
      have hag := hπ_agree τ hτ htτ y ⟨hyS, openSimplex_subset_convexHull τ hyτ⟩
      rw [hag.2]
      refine mem_biUnion hlink ?_
      rw [mem_convexHull_iff_exists_weights]
      let den := ∑ w ∈ τ \ t', weights τ y w
      refine ⟨fun w => den⁻¹ * weights τ y w,
        fun w hw => mul_nonneg (inv_nonneg.mpr hag.1.le)
          (weights_nonneg (openSimplex_subset_convexHull τ hyτ) (Finset.mem_sdiff.mp hw).1),
        by rw [← Finset.mul_sum, inv_mul_cancel₀ hag.1.ne'],
        by simp_rw [mul_smul, ← Finset.smul_sum]; rfl⟩
    · intro b hb
      obtain ⟨u, ⟨huF, hdisj, hunion⟩, hbu⟩ := mem_iUnion₂.mp hb
      have hpb_pos : 0 < ‖perp b‖ := hperp_pos b hb
      have hpb_ge : m₀ ≤ ‖perp b‖ := hmin hb
      let lam : ℝ := ρ / ‖perp b‖
      have hlam0 : 0 < lam := div_pos hρ_pos hpb_pos
      have hlam_half : lam ≤ 1 / 2 := by
        rw [div_le_iff₀ hpb_pos]
        linarith
      have h1mlam : 1 / 2 ≤ 1 - lam := by linarith
      let shift : ℝ := (lam / (1 - lam)) * α b
      have hshift_lt : |shift| < ε := by
        have hratio_le : |α b| / ‖perp b‖ ≤ M := hmax hb
        have h1 : lam / (1 - lam) ≤ 2 * lam := by
          rw [div_le_iff₀ (by linarith : 0 < 1 - lam)]
          nlinarith
        have habs_s : |shift| = (lam / (1 - lam)) * |α b| := by
          rw [abs_mul, abs_of_pos (div_pos hlam0 (by linarith))]
        calc
          |shift| = (lam / (1 - lam)) * |α b| := habs_s
          _ ≤ (2 * lam) * |α b| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ = 2 * ρ * (|α b| / ‖perp b‖) := by simp only [lam]; ring
          _ ≤ 2 * ρ * M := mul_le_mul_of_nonneg_left hratio_le (by positivity)
          _ < 2 * ρ * (M + 1) := by linarith
          _ < ε := hρ_M
      let x' : E3 := x₀ - shift • ve
      have hx'_mem : x' ∈ convexHull ℝ (t' : Set E3) := by
        have hx'_eq : x' = (1 - (ε - shift)) • p' + (ε - shift) • r' := by
          simp only [x', x₀, ve]; module
        rw [mem_convexHull_iff_exists_weights]
        refine ⟨fun v => if v = p' then 1 - (ε - shift) else ε - shift, ?_, ?_, ?_⟩
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · simp only [if_true]; linarith [le_abs_self shift, neg_le_abs shift]
          · rw [Finset.mem_singleton] at hv'; subst hv'
            simp only [if_neg hpr.symm]; linarith [le_abs_self shift, neg_le_abs shift]
        · simp [t', Finset.sum_pair hpr, if_neg hpr.symm]
        · simp only [t', Finset.sum_pair hpr, if_true, if_neg hpr.symm]
          exact hx'_eq.symm
      let y : E3 := (1 - lam) • x' + lam • b
      have hy_sub : y - x₀ = lam • perp b := by
        have h1 : (1 - lam) * shift = lam * α b := by
          simp only [shift]; field_simp [show (1 - lam : ℝ) ≠ 0 by linarith]
        have h2 : ((1 - lam) * shift) • ve = (lam * α b) • ve := congrArg (· • ve) h1
        have h3 : (1 - lam) • (x₀ - shift • ve) + lam • b - x₀ =
            lam • (b - x₀) - ((1 - lam) * shift) • ve := by
          rw [smul_sub, smul_smul]; module
        calc
          y - x₀ = lam • (b - x₀) - ((1 - lam) * shift) • ve := h3
          _ = lam • (b - x₀) - (lam * α b) • ve := by rw [h2]
          _ = lam • perp b := by simp only [perp]; module
      have hyS : y ∈ S := by
        refine ⟨⟨lam • perp b, Submodule.smul_mem P lam
          (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hperp_orth b))⟩, ?_, ?_⟩
        · rw [Metric.mem_sphere, dist_zero_right]
          change ‖lam • perp b‖ = ρ
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam0]
          simp only [lam]; exact div_mul_cancel₀ ρ hpb_pos.ne'
        · change x₀ + lam • perp b = y
          rw [← hy_sub, add_sub_cancel]
      have hy_conv : y ∈ convexHull ℝ ((t' ∪ u : Finset E3) : Set E3) := by
        have hx'u : x' ∈ convexHull ℝ ((t' ∪ u : Finset E3) : Set E3) :=
          convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left) hx'_mem
        have hbu' : b ∈ convexHull ℝ ((t' ∪ u : Finset E3) : Set E3) :=
          convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_right) hbu
        exact convex_convexHull ℝ _ hx'u hbu' (by linarith) hlam0.le (by ring)
      refine ⟨y, hyS, ?_⟩
      have hag := hπ_agree (t' ∪ u) hunion Finset.subset_union_left y ⟨hyS, hy_conv⟩
      rw [hag.2]
      -- Compute weights of y on t' ∪ u explicitly
      obtain ⟨wt, hwt0, hwt1, hwtx⟩ := mem_convexHull_iff_exists_weights.mp hx'_mem
      obtain ⟨wu, hwu0, hwu1, hwub⟩ := mem_convexHull_iff_exists_weights.mp hbu
      let w : E3 → ℝ := fun v => if v ∈ t' then (1 - lam) * wt v else lam * wu v
      have hw1 : ∑ v ∈ t' ∪ u, w v = 1 := by
        rw [Finset.sum_union hdisj]
        have h1 : ∑ v ∈ t', w v = (1 - lam) * ∑ v ∈ t', wt v := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v hv => by simp [w, hv]
        have h2 : ∑ v ∈ u, w v = lam * ∑ v ∈ u, wu v := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v hv => by
            have hvt : v ∉ t' := Finset.disjoint_right.mp hdisj hv
            simp [w, hvt]
        rw [h1, h2, hwt1, hwu1]; ring
      have hwy : ∑ v ∈ t' ∪ u, w v • v = y := by
        rw [Finset.sum_union hdisj]
        have h1 : ∑ v ∈ t', w v • v = (1 - lam) • ∑ v ∈ t', wt v • v := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun v hv => by simp [w, hv, mul_smul]
        have h2 : ∑ v ∈ u, w v • v = lam • ∑ v ∈ u, wu v • v := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun v hv => by
            have hvt : v ∉ t' := Finset.disjoint_right.mp hdisj hv
            simp [w, hvt, mul_smul]
        rw [h1, h2, hwtx, hwub]
      have hweq := weights_eq (L.indep hunion) hy_conv hw1 hwy
      have hsdiff : (t' ∪ u) \ t' = u := Finset.union_sdiff_cancel_left hdisj
      simp only [π_face, hsdiff]
      have hden : ∑ v ∈ u, weights (t' ∪ u) y v = lam := by
        have : ∑ v ∈ u, weights (t' ∪ u) y v = ∑ v ∈ u, lam * wu v :=
          Finset.sum_congr rfl fun v hv => by
            rw [hweq v (Finset.mem_union_right t' hv)]
            simp [w, Finset.disjoint_right.mp hdisj hv]
        rw [this, ← Finset.mul_sum, hwu1, mul_one]
      have hnum : ∑ v ∈ u, weights (t' ∪ u) y v • v = lam • b := by
        have : ∑ v ∈ u, weights (t' ∪ u) y v • v = ∑ v ∈ u, (lam * wu v) • v :=
          Finset.sum_congr rfl fun v hv => by
            rw [hweq v (Finset.mem_union_right t' hv)]
            simp [w, Finset.disjoint_right.mp hdisj hv]
        rw [this]
        simp_rw [mul_smul, ← Finset.smul_sum, hwub]
      rw [hden, hnum, inv_smul_smul₀ hlam0.ne']
  change IsConnected C_L
  rw [← hπ_img]
  exact hS_conn.image π hπ_cont

end OMA_H2_Bridge

end H2Bridge

section H2Assembly

open Set Topology Metric Filter Geometry
open scoped Manifold Topology

namespace OMA_H2_Bridge

open DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.SimplicialComplex

private lemma vertex_star_simplicialImage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {p : E} (hp : {p} ∈ K.faces) {f : E → E3}
    (haff : ∀ s ∈ (starComplex K p).faces, ∃ A : E →ᵃ[ℝ] E3, EqOn f A (convexHull ℝ (s : Set E)))
    (hinj : InjOn f (closedStar K p))
    (hnhds : f '' closedStar K p ∈ 𝓝 (f p)) :
    ∃ (L : Geometry.SimplicialComplex ℝ E3),
      L.faces.Finite ∧
      L.space = f '' closedStar K p ∧
      L.space ∈ 𝓝 (f p) ∧
      (∀ s ∈ (starComplex K p).faces, s.image f ∈ L.faces) ∧
      (∀ t' ∈ L.faces, ∃ s ∈ (starComplex K p).faces, t' = s.image f) ∧
      ContinuousOn f (closedStar K p) := by
  classical
  have hfinSt : Finite (starComplex K p).faces := (starComplex_faces_finite K p).to_subtype
  have hStspace : (starComplex K p).space = closedStar K p := starComplex_space K p hp
  have hsimp : EqOn (simplicialMap (starComplex K p) f) f (starComplex K p).space :=
    simplicialMap_eq_of_forall_affineOn (starComplex K p) f haff
  have hinjSt : InjOn f (starComplex K p).space := hStspace.symm ▸ hinj
  have hinj' : InjOn (simplicialMap (starComplex K p) f) (starComplex K p).space :=
    fun x hx y hy hxy => hinjSt hx hy (by rw [← hsimp hx, ← hsimp hy]; exact hxy)
  have hind : ∀ s ∈ (starComplex K p).faces,
      AffineIndependent ℝ ((↑) : {u // u ∈ s.image f} → E3) := fun s hs => by
    obtain ⟨A, hA⟩ := haff s hs
    have himgs : s.image f = s.image A :=
      Finset.image_congr fun w hw => hA (subset_convexHull ℝ _ hw)
    rw [himgs]
    refine affineIndependent_image_of_injOn_convexHull A ((starComplex K p).indep hs)
      fun x hx y hy hxy =>
        hinjSt ((starComplex K p).convexHull_subset_space hs hx)
          ((starComplex K p).convexHull_subset_space hs hy) ?_
    rw [hA hx, hA hy]
    exact hxy
  let L := simplicialImage (starComplex K p) f hind hinj'
  have hLspace : L.space = f '' closedStar K p := by
    rw [simplicialImage_space, hsimp.image_eq, hStspace]
  have hcont : ContinuousOn f (closedStar K p) := by
    have hpa := isPiecewiseAffineOn_space_of_forall_face (starComplex K p) haff
    rw [hStspace] at hpa
    exact hpa.continuousOn
  refine ⟨L, simplicialImage_faces_finite (starComplex K p) f hind hinj', hLspace,
    hLspace.symm ▸ hnhds,
    fun s hs => (mem_simplicialImage_faces_iff (starComplex K p) f hind hinj').mpr ⟨s, hs, rfl⟩,
    fun t' ht' => (mem_simplicialImage_faces_iff (starComplex K p) f hind hinj').mp ht',
    hcont⟩

private lemma exists_ball_avoiding_nonSupersets (L : Geometry.SimplicialComplex ℝ E3)
    [Finite L.faces] {t' : Finset E3} (ht' : t' ∈ L.faces)
    {x₀ : E3} (hx₀ : x₀ ∈ openSimplex t') {p₀ : E3} {r : ℝ}
    (hxball : x₀ ∈ Metric.ball p₀ r) (hrL : Metric.ball p₀ r ⊆ L.space) :
    ∃ δ > 0, Metric.ball x₀ δ ⊆ L.space ∧
      ∀ σ ∈ L.faces, ¬ t' ⊆ σ → Disjoint (Metric.ball x₀ δ) (convexHull ℝ (σ : Set E3)) := by
  let F_avoid : Set E3 := ⋃ σ ∈ {σ ∈ L.faces | ¬ t' ⊆ σ}, convexHull ℝ (σ : Set E3)
  have hF_closed : IsClosed F_avoid :=
    ((Set.toFinite L.faces).subset fun _ h => h.1).isClosed_biUnion
      fun σ _ => (σ.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hx_not : x₀ ∉ F_avoid := by
    intro hx
    obtain ⟨σ, ⟨hσ, hnot⟩, hxσ⟩ := mem_iUnion₂.mp hx
    exact hnot (face_subset_of_mem_openSimplex_of_mem_convexHull L ht' hσ hx₀ hxσ)
  have hopen : IsOpen (Metric.ball p₀ r ∩ F_avoidᶜ) := Metric.isOpen_ball.inter hF_closed.isOpen_compl
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen x₀ ⟨hxball, hx_not⟩
  refine ⟨δ, hδ, (hsub.trans inter_subset_left).trans hrL, fun σ hσ hnot => ?_⟩
  rw [Set.disjoint_left]
  intro y hy hyσ
  exact (hsub hy).2 (mem_biUnion ⟨hσ, hnot⟩ hyσ)

private lemma exists_locally_flat_triangulation
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SecondCountableTopology M] [ConnectedSpace M] (a : ChartedSpace E3 M)
    (ha : ∀ e ∈ a.atlas, ∀ e' ∈ a.atlas,
      IsPiecewiseAffineOn (e.symm.trans e') (e.symm.trans e').source) :
    ∃ n : ℕ,
      let E := EuclideanSpace ℝ (Fin n)
      let : DecidableEq E := Classical.decEq E
      ∃ K : SimplicialComplex ℝ E,
        let link (s : Finset E) := {t | t ∈ K.faces ∧ Disjoint s t ∧ s ∪ t ∈ K.faces}
        let star (p : E) := {t | t ∈ K.faces ∧ {p} ∪ t ∈ K.faces}
        let carrier (faces : Set (Finset E)) := ⋃ t ∈ faces, convexHull ℝ (t : Set E)
        K.faces.Finite ∧
        (∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4) ∧
        (∀ t ∈ K.faces, t.card = 2 → IsConnected (carrier (link t))) ∧
        (∀ t ∈ K.faces, t.card = 3 → ({q : E | {q} ∈ link t} : Set E).ncard = 2) ∧
        (∀ p : E, {p} ∈ K.faces →
          ∃ f : E → E3,
            (∀ s ∈ star p, ∃ aff : E →ᴬ[ℝ] E3,
              EqOn f aff (convexHull ℝ (s : Set E))) ∧
            InjOn f (carrier (star p)) ∧ (interior (f '' carrier (star p))).Nonempty) ∧
        Nonempty (M ≃ₜ K.space) := by
  classical
  let : ChartedSpace E3 M := a
  have : Nonempty M := inferInstance
  have : HasGroupoid M (plGroupoid 3) := hasGroupoid_plGroupoid_of_atlas a ha
  obtain ⟨T₀⟩ := exists_pLPiece_univ (n := 3) (X := M)
  let n : ℕ := T₀.ambientDim
  let E := EuclideanSpace ℝ (Fin n)
  let : DecidableEq E := Classical.decEq E
  let T : PLPieceIn E 3 M univ := T₀.piece
  have : Finite T.complex.faces := T.finite_faces.to_subtype
  -- Step 1: First subdivision so every vertex closedStar sits inside a chart source
  obtain ⟨K', hK', hfin', hstar'⟩ := exists_isSubdivision_closedStar_subset T.complex T.continuousOn
  let T' : PLPieceIn E 3 M univ := T.subdivide K' hK' hfin'
  have : Finite K'.faces := hfin'.to_subtype
  -- Step 2: Second subdivision refining all H-polytope covers of e_v ∘ T'.map on closedStar K' v
  let Vert' := {v : E // {v} ∈ K'.faces}
  have hVert'_fin : Finite Vert' := by
    refine Finite.of_injective (fun v : Vert' => (⟨{v.1}, v.2⟩ : K'.faces)) ?_
    intro v₁ v₂ h
    exact Subtype.ext (Finset.singleton_injective (congrArg Subtype.val h))
  choose e_v he_v hstar_v using fun v : Vert' => hstar' v.1 v.2
  have hcover_v : ∀ v : Vert', ∃ (m : ℕ) (C : Fin m → Set E) (A : Fin m → E →ᵃ[ℝ] E3),
      (∀ i, IsHPolytope (C i) ∧ C i ⊆ closedStar K' v.1 ∧ EqOn (e_v v ∘ T'.map) (A i) (C i)) ∧
      closedStar K' v.1 = ⋃ i, C i := by
    intro v
    have : Finite (starComplex K' v.1).faces := (starComplex_faces_finite K' v.1).to_subtype
    have hst : (starComplex K' v.1).space = closedStar K' v.1 := starComplex_space K' v.1 v.2
    have hpoly : IsPolyhedron (closedStar K' v.1) := hst ▸ isPolyhedron_space (starComplex K' v.1)
    have hpa : IsPiecewiseAffineOn (e_v v ∘ T'.map) (closedStar K' v.1) := by
      refine (T'.isPiecewiseAffineOn_chart (e_v v) (he_v v)).mono_of_isPolyhedron hpoly ?_
      intro x hx
      exact ⟨closedStar_subset_space K' v.1 hx, hstar_v v hx⟩
    exact exists_finite_hPolytope_cover hpoly.isCompact hpa
  choose m_v C_v A_v hCA_v hUn_v using hcover_v
  let Q : (Σ v : Vert', Fin (m_v v)) → Set E := fun p => C_v p.1 p.2
  have hQ_poly : ∀ p, IsPolyhedron (Q p) := fun p => (hCA_v p.1 p.2).1.isPolyhedron
  have hQ_sub : ∀ p, Q p ⊆ K'.space := fun p =>
    (hCA_v p.1 p.2).2.1.trans (closedStar_subset_space K' p.1.1)
  obtain ⟨K'', hK'', hfin'', hQ_eq⟩ := exists_isSubdivision_subcomplexes K' Q hQ_poly hQ_sub
  let T'' : PLPieceIn E 3 M univ := T'.subdivide K'' hK'' hfin''
  have : Finite K''.faces := hfin''.to_subtype
  -- Helper: every vertex w of K'' has a locally flat chart f_w on starComplex K'' w
  have hvertex_chart : ∀ w : E, {w} ∈ K''.faces →
      ∃ f : E → E3,
        (∀ s ∈ (starComplex K'' w).faces, ∃ A : E →ᵃ[ℝ] E3, EqOn f A (convexHull ℝ (s : Set E))) ∧
        InjOn f (closedStar K'' w) ∧
        f '' closedStar K'' w ∈ 𝓝 (f w) := by
    intro w hw
    have hwK' : w ∈ K'.space := hK''.space_eq ▸ K''.convexHull_subset_space hw
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self w)))
    obtain ⟨σ, hσ, hwσ⟩ := exists_face_mem_openSimplex K' hwK'
    obtain ⟨v₀, hv₀σ⟩ := K'.nonempty_of_mem_faces hσ
    have hv₀ : {v₀} ∈ K'.faces :=
      K'.down_closed hσ (Finset.singleton_subset_iff.mpr hv₀σ) (Finset.singleton_nonempty v₀)
    let v : Vert' := ⟨v₀, hv₀⟩
    have hst_sub : closedStar K'' w ⊆ closedStar K' v.1 :=
      closedStar_subset_of_isSubdivision hK'' hσ hwσ hv₀σ
    let e := e_v v
    have he : e ∈ atlas E3 M := he_v v
    let f : E → E3 := e ∘ T''.map
    have hstar_src : closedStar K'' w ⊆ T''.map ⁻¹' e.source := hst_sub.trans (hstar_v v)
    refine ⟨f, ?_, ?_, ?_⟩
    · intro s hs
      have hsK : s ∈ K''.faces := hs.1
      have hws : insert w s ∈ K''.faces := hs.2
      have hs_sub : convexHull ℝ (s : Set E) ⊆ closedStar K'' w := by
        have h1 : convexHull ℝ (s : Set E) ⊆ convexHull ℝ ((insert w s : Finset E) : Set E) :=
          convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert w s))
        exact h1.trans (subset_biUnion_of_mem (u := fun τ : Finset E => convexHull ℝ (τ : Set E))
          ⟨hws, subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self w s))⟩)
      have hx_open : s.centroid ℝ id ∈ openSimplex s :=
        centroid_mem_openSimplex (K''.nonempty_of_mem_faces hsK)
      have hx_st : s.centroid ℝ id ∈ closedStar K' v.1 :=
        hst_sub (hs_sub (openSimplex_subset_convexHull s hx_open))
      rw [hUn_v v] at hx_st
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx_st
      have hxi' : s.centroid ℝ id ∈ Q ⟨v, i⟩ := hxi
      rw [hQ_eq ⟨v, i⟩] at hxi'
      obtain ⟨s', ⟨hs'K, hs'C⟩, hxs'⟩ := mem_iUnion₂.mp hxi'
      have hss' : s ⊆ s' := face_subset_of_mem_openSimplex_of_mem_convexHull K'' hsK hs'K hx_open hxs'
      refine ⟨A_v v i, (hCA_v v i).2.2.mono ((convexHull_mono (Finset.coe_subset.mpr hss')).trans hs'C)⟩
    · exact e.injOn.comp (T''.bijOn.injOn.mono (closedStar_subset_space K'' w)) hstar_src
    · have hwK'' : w ∈ K''.space := K''.convexHull_subset_space hw
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self w)))
      have hgw : T''.map w ∈ e.source := hstar_src (mem_closedStar_self K'' hw)
      obtain ⟨O, hO, hwO, hOsub⟩ := mem_nhdsWithin.mp (closedStar_mem_nhdsWithin K'' w)
      have hψ : ContinuousOn (Function.invFunOn T''.map K''.space ∘ e.symm) e.target := by
        have h := (T''.isPiecewiseAffineOn_chart_symm e he).continuousOn
        rwa [preimage_univ, inter_univ] at h
      have hN : IsOpen (e.target ∩ (Function.invFunOn T''.map K''.space ∘ e.symm) ⁻¹' O) :=
        hψ.isOpen_inter_preimage e.open_target hO
      refine Filter.mem_of_superset (hN.mem_nhds ⟨e.map_source hgw, ?_⟩) ?_
      · change Function.invFunOn T''.map K''.space (e.symm (e (T''.map w))) ∈ O
        have hlinv : Function.invFunOn T''.map K''.space (T''.map w) = w :=
          T''.bijOn.injOn.leftInvOn_invFunOn hwK''
        rw [e.left_inv hgw, hlinv]
        exact hwO
      · rintro y ⟨hy, hyO⟩
        have hy' : Function.invFunOn T''.map K''.space (e.symm y) ∈ K''.space :=
          T''.bijOn.surjOn.mapsTo_invFunOn (mem_univ _)
        refine ⟨Function.invFunOn T''.map K''.space (e.symm y), hOsub ⟨hyO, hy'⟩, ?_⟩
        have hrinv : T''.map (Function.invFunOn T''.map K''.space (e.symm y)) = e.symm y :=
          T''.bijOn.invOn_invFunOn.2 (mem_univ _)
        change e (T''.map (Function.invFunOn T''.map K''.space (e.symm y))) = y
        rw [hrinv, e.right_inv hy]
  -- Useful identity: carrier (star p) = closedStar K'' p
  have hstar_eq : ∀ p : E, {p} ∈ K''.faces →
      (⋃ t ∈ {t | t ∈ K''.faces ∧ {p} ∪ t ∈ K''.faces}, convexHull ℝ (t : Set E)) = closedStar K'' p := by
    intro p hp
    have h1 : {t | t ∈ K''.faces ∧ {p} ∪ t ∈ K''.faces} = (starComplex K'' p).faces := by
      ext t
      simp [mem_starComplex_faces_iff, Finset.singleton_union]
    rw [h1, ← starComplex_space K'' p hp]
    rfl
  -- Property 2: Pure 3D
  have hpure : ∀ s ∈ K''.faces, ∃ t ∈ K''.faces, s ⊆ t ∧ t.card = 4 := by
    intro s hs
    obtain ⟨p, hps⟩ := K''.nonempty_of_mem_faces hs
    have hp : {p} ∈ K''.faces :=
      K''.down_closed hs (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
    obtain ⟨f, haff, hinj, hnhds⟩ := hvertex_chart p hp
    obtain ⟨L, hLfin, hLspace, hLnhds, hLimg, hLpre, _⟩ :=
      vertex_star_simplicialImage K'' hp haff hinj hnhds
    have : Finite L.faces := hLfin.to_subtype
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hLnhds
    have hsSt : s ∈ (starComplex K'' p).faces := ⟨hs, by rw [Finset.insert_eq_of_mem hps]; exact hs⟩
    have hs' : s.image f ∈ L.faces := hLimg s hsSt
    have hfps' : f p ∈ s.image f := Finset.mem_image_of_mem f hps
    obtain ⟨x₀, hx₀_open, hx₀_ball⟩ := exists_mem_openSimplex_ball hfps' hr
    have hx₀_cl : x₀ ∈ closure (Metric.ball (f p) r) := subset_closure hx₀_ball
    have hsub := closure_subset_biUnion_convexHull_faces_card_eq_finrank_succ L Metric.isOpen_ball hball hx₀_cl
    obtain ⟨t', ⟨ht'L, ht'card⟩, hx₀t'⟩ := mem_iUnion₂.mp hsub
    have hs't' : s.image f ⊆ t' :=
      face_subset_of_mem_openSimplex_of_mem_convexHull L hs' ht'L hx₀_open hx₀t'
    obtain ⟨t, htSt, rfl⟩ := hLpre t' ht'L
    have ht_sub_st : (t : Set E) ⊆ closedStar K'' p := fun v hv => by
      have hv_ins : v ∈ insert p t := Finset.mem_insert_of_mem hv
      exact (starComplex_space K'' p hp) ▸
        (starComplex K'' p).convexHull_subset_space htSt
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
    have hs_sub_st : (s : Set E) ⊆ closedStar K'' p := fun v hv =>
      (starComplex_space K'' p hp) ▸
        (starComplex K'' p).convexHull_subset_space hsSt
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
    have hst : s ⊆ t := by
      intro v hv
      have hfv : f v ∈ t.image f := hs't' (Finset.mem_image_of_mem f hv)
      obtain ⟨w, hw, hfw⟩ := Finset.mem_image.mp hfv
      have hvw : w = v := hinj (ht_sub_st hw) (hs_sub_st hv) hfw
      exact hvw ▸ hw
    have htcard : t.card = 4 := by
      rw [finrank_euclideanSpace_fin] at ht'card
      rw [← Finset.card_image_of_injOn (hinj.mono ht_sub_st)]
      exact ht'card
    exact ⟨t, htSt.1, hst, htcard⟩
  -- Assemble all 6 conjuncts
  refine ⟨n, K'', hfin'', hpure, ?_, ?_, ?_, ?_⟩
  · -- Property 3: Edge link connected
    intro t ht hcard
    obtain ⟨p, r, hpr, rfl⟩ := Finset.card_eq_two.mp hcard
    have hp : {p} ∈ K''.faces :=
      K''.down_closed ht (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self p {r}))
        (Finset.singleton_nonempty p)
    obtain ⟨f, haff, hinj, hnhds⟩ := hvertex_chart p hp
    obtain ⟨L, hLfin, hLspace, hLnhds, hLimg, hLpre, hcont⟩ :=
      vertex_star_simplicialImage K'' hp haff hinj hnhds
    have : Finite L.faces := hLfin.to_subtype
    obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp hLnhds
    have htSt : ({p, r} : Finset E) ∈ (starComplex K'' p).faces :=
      ⟨ht, by rw [Finset.insert_eq_of_mem (Finset.mem_insert_self p {r})]; exact ht⟩
    have ht_img : ({p, r} : Finset E).image f = {f p, f r} := by simp
    have ht'L : ({f p, f r} : Finset E3) ∈ L.faces := ht_img ▸ hLimg {p, r} htSt
    have hr_st : r ∈ closedStar K'' p :=
      (starComplex_space K'' p hp) ▸ (starComplex K'' p).convexHull_subset_space htSt
        (subset_convexHull ℝ _ (by simp))
    have hp_st : p ∈ closedStar K'' p := mem_closedStar_self K'' hp
    have hfpr : f p ≠ f r := fun h => hpr (hinj hp_st hr_st h)
    let ε : ℝ := min (1 / 4) (r₀ / (2 * (dist (f r) (f p) + 1)))
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hr₀ (by positivity))
    have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let x₀ : E3 := (1 - ε) • f p + ε • f r
    have hx₀_open : x₀ ∈ openSimplex ({f p, f r} : Finset E3) := by
      refine ⟨fun v => if v = f p then 1 - ε else ε, ?_, ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · simp only [if_true]; linarith
        · rw [Finset.mem_singleton] at hv'; subst hv'
          simp only [if_neg hfpr.symm]; exact hε0
      · simp [Finset.sum_pair hfpr, if_neg hfpr.symm]
      · simp [Finset.sum_pair hfpr, if_neg hfpr.symm, x₀]
    have hx₀_ball : x₀ ∈ Metric.ball (f p) r₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : x₀ - f p = ε • (f r - f p) := by simp only [x₀]; module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hε0, ← dist_eq_norm]
      have hεr : ε ≤ r₀ / (2 * (dist (f r) (f p) + 1)) := min_le_right _ _
      have hd : 0 ≤ dist (f r) (f p) := dist_nonneg
      calc
        ε * dist (f r) (f p) ≤ (r₀ / (2 * (dist (f r) (f p) + 1))) * dist (f r) (f p) :=
          mul_le_mul_of_nonneg_right hεr hd
        _ = (r₀ / 2) * (dist (f r) (f p) / (dist (f r) (f p) + 1)) := by field_simp
        _ < (r₀ / 2) * 1 := by
          apply mul_lt_mul_of_pos_left _ (by linarith)
          rw [div_lt_one (by linarith)]; linarith
        _ < r₀ := by linarith
    obtain ⟨δ₀, hδ₀, hball_δ, havoid⟩ :=
      exists_ball_avoiding_nonSupersets L ht'L hx₀_open hx₀_ball hball
    -- Bijection between link_{K''}({p, r}) and link_L({f p, f r})
    let linkK : Set (Finset E) := {u | u ∈ K''.faces ∧ Disjoint ({p, r} : Finset E) u ∧ ({p, r} : Finset E) ∪ u ∈ K''.faces}
    let linkL : Set (Finset E3) := {u | u ∈ L.faces ∧ Disjoint ({f p, f r} : Finset E3) u ∧ ({f p, f r} : Finset E3) ∪ u ∈ L.faces}
    let CK : Set E := ⋃ u ∈ linkK, convexHull ℝ (u : Set E)
    let CL : Set E3 := ⋃ u ∈ linkL, convexHull ℝ (u : Set E3)
    have hCK_sub : CK ⊆ closedStar K'' p := by
      intro x hx
      obtain ⟨u, ⟨_, _, hunion⟩, hxu⟩ := mem_iUnion₂.mp hx
      have hpu : p ∈ ({p, r} : Finset E) ∪ u := Finset.mem_union_left u (Finset.mem_insert_self p {r})
      exact mem_biUnion (x := ({p, r} : Finset E) ∪ u)
        ⟨hunion, subset_convexHull ℝ _ (Finset.mem_coe.mpr hpu)⟩
        (convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_right) hxu)
    have hCK_compact : IsCompact CK :=
      ((Set.toFinite K''.faces).subset fun _ h => h.1).isCompact_biUnion
        fun u _ => u.finite_toSet.isCompact_convexHull ℝ
    have hf_img_eq : f '' CK = CL := by
      apply Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨u, ⟨huF, hdisj, hunion⟩, hxu⟩ := mem_iUnion₂.mp hx
        have huSt : u ∈ (starComplex K'' p).faces := by
          refine ⟨huF, K''.down_closed hunion ?_ (Finset.insert_nonempty p u)⟩
          intro v hv
          rcases Finset.mem_insert.mp hv with hv' | hvu
          · rw [hv']; exact Finset.mem_union_left u (Finset.mem_insert_self p {r})
          · exact Finset.mem_union_right _ hvu
        have hunionSt : ({p, r} : Finset E) ∪ u ∈ (starComplex K'' p).faces :=
          ⟨hunion, by rw [Finset.insert_eq_of_mem (Finset.mem_union_left u (Finset.mem_insert_self p {r}))]; exact hunion⟩
        have hu_sub : (u : Set E) ⊆ closedStar K'' p := fun v hv =>
          (starComplex_space K'' p hp) ▸ (starComplex K'' p).convexHull_subset_space huSt
            (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
        have hdisj' : Disjoint ({f p, f r} : Finset E3) (u.image f) := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy2
          rcases Finset.mem_insert.mp hy1 with h1 | h2
          · have : p = v := hinj hp_st (hu_sub hv) h1.symm
            exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self p {r}) (this ▸ hv)
          · rw [Finset.mem_singleton] at h2
            have : r = v := hinj hr_st (hu_sub hv) h2.symm
            exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self r)) (this ▸ hv)
        have hunion' : ({f p, f r} : Finset E3) ∪ u.image f ∈ L.faces := by
          have : ({f p, f r} : Finset E3) ∪ u.image f = (({p, r} : Finset E) ∪ u).image f := by
            rw [Finset.image_union, ht_img]
          rw [this]
          exact hLimg _ hunionSt
        refine mem_biUnion ⟨hLimg u huSt, hdisj', hunion'⟩ ?_
        obtain ⟨A, hA⟩ := haff u huSt
        rw [hA hxu]
        have himgA : A '' convexHull ℝ (u : Set E) = convexHull ℝ (A '' (u : Set E)) :=
          A.image_convexHull (u : Set E)
        have hmemA : A x ∈ convexHull ℝ (A '' (u : Set E)) := himgA ▸ ⟨x, hxu, rfl⟩
        have hsetA : A '' (u : Set E) = ((u.image f : Finset E3) : Set E3) := by
          ext z
          simp only [mem_image, Finset.mem_coe, Finset.mem_image]
          constructor
          · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, hA (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw))⟩
          · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, (hA (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw))).symm⟩
        rwa [← hsetA]
      · intro y hy
        obtain ⟨u', ⟨hu'L, hdisj', hunion'⟩, hyu'⟩ := mem_iUnion₂.mp hy
        obtain ⟨u, huSt, rfl⟩ := hLpre u' hu'L
        obtain ⟨σ, hσSt, hσimg⟩ := hLpre _ hunion'
        have hu_sub : (u : Set E) ⊆ closedStar K'' p := fun v hv =>
          (starComplex_space K'' p hp) ▸ (starComplex K'' p).convexHull_subset_space huSt
            (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
        have hσ_sub : (σ : Set E) ⊆ closedStar K'' p := fun v hv =>
          (starComplex_space K'' p hp) ▸ (starComplex K'' p).convexHull_subset_space hσSt
            (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
        have hσ_eq : σ = ({p, r} : Finset E) ∪ u := by
          ext v
          constructor
          · intro hv
            have hfv : f v ∈ ({f p, f r} : Finset E3) ∪ u.image f := hσimg ▸ Finset.mem_image_of_mem f hv
            rcases Finset.mem_union.mp hfv with h1 | h2
            · rcases Finset.mem_insert.mp h1 with hp' | hr'
              · exact Finset.mem_union_left u (by rw [hinj (hσ_sub hv) hp_st hp']; exact Finset.mem_insert_self _ _)
              · rw [Finset.mem_singleton] at hr'
                exact Finset.mem_union_left u (by rw [hinj (hσ_sub hv) hr_st hr']; simp)
            · obtain ⟨w, hw, hfw⟩ := Finset.mem_image.mp h2
              exact Finset.mem_union_right _ (hinj (hu_sub hw) (hσ_sub hv) hfw ▸ hw)
          · intro hv
            have hv_st : v ∈ closedStar K'' p := by
              rcases Finset.mem_union.mp hv with h1 | h2
              · rcases Finset.mem_insert.mp h1 with rfl | h1'
                · exact hp_st
                · rw [Finset.mem_singleton] at h1'; exact h1' ▸ hr_st
              · exact hu_sub h2
            have hfv : f v ∈ σ.image f := by
              rw [← hσimg]
              rcases Finset.mem_union.mp hv with h1 | h2
              · apply Finset.mem_union_left
                rcases Finset.mem_insert.mp h1 with rfl | h1'
                · exact Finset.mem_insert_self _ _
                · rw [Finset.mem_singleton] at h1'; subst h1'; simp
              · exact Finset.mem_union_right _ (Finset.mem_image_of_mem f h2)
            obtain ⟨w, hw, hfw⟩ := Finset.mem_image.mp hfv
            exact hinj (hσ_sub hw) hv_st hfw ▸ hw
        have hdisj : Disjoint ({p, r} : Finset E) u := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          exact Finset.disjoint_left.mp hdisj'
            (by rcases Finset.mem_insert.mp hv1 with rfl | hv1'
                · exact Finset.mem_insert_self _ _
                · rw [Finset.mem_singleton] at hv1'; subst hv1'; simp)
            (Finset.mem_image_of_mem f hv2)
        have huLink : u ∈ linkK := ⟨huSt.1, hdisj, hσ_eq ▸ hσSt.1⟩
        obtain ⟨A, hA⟩ := haff u huSt
        have hsetA : A '' (u : Set E) = ((u.image f : Finset E3) : Set E3) := by
          ext z
          simp only [mem_image, Finset.mem_coe, Finset.mem_image]
          constructor
          · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, hA (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw))⟩
          · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, (hA (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw))).symm⟩
        rw [← hsetA, ← A.image_convexHull (u : Set E)] at hyu'
        obtain ⟨x, hxu, hAx⟩ := hyu'
        exact ⟨x, mem_biUnion huLink hxu, (hA hxu).trans hAx⟩
    -- Nonemptiness of linkK (hence CL) from hpure
    have hCK_ne : CK.Nonempty := by
      obtain ⟨σ, hσK, hsub, hσcard⟩ := hpure {p, r} ht
      have hne : (σ \ {p, r}).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub, Finset.card_pair hpr]; omega
      obtain ⟨q, hq⟩ := hne
      have huLink : σ \ {p, r} ∈ linkK :=
        ⟨K''.down_closed hσK Finset.sdiff_subset ⟨q, hq⟩, Finset.disjoint_sdiff,
          by rwa [Finset.union_sdiff_of_subset hsub]⟩
      exact ⟨q, mem_biUnion huLink (subset_convexHull ℝ _ (Finset.mem_coe.mpr hq))⟩
    have hCL_ne : CL.Nonempty := hf_img_eq ▸ hCK_ne.image f
    have hCL_conn : IsConnected CL :=
      edge_link_connected_local L hfpr ht'L hε0 hε1 hδ₀ hball_δ havoid hCL_ne
    -- Pull connectedness back along homeomorphism CK ≃ₜ CL
    have : CompactSpace CK := isCompact_iff_compactSpace.mp hCK_compact
    let g : CK → CL := fun x => ⟨f x.1, hf_img_eq ▸ ⟨x.1, x.2, rfl⟩⟩
    have hg_cont : Continuous g :=
      (continuousOn_iff_continuous_domRestrict.mp (hcont.mono hCK_sub)).subtype_mk _
    have hg_bij : Function.Bijective g := by
      refine ⟨fun x₁ x₂ h => Subtype.ext (hinj (hCK_sub x₁.2) (hCK_sub x₂.2) (congrArg Subtype.val h)), ?_⟩
      rintro ⟨y, hy⟩
      rw [← hf_img_eq] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨⟨x, hx⟩, rfl⟩
    let hhomeo : CK ≃ₜ CL := hg_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg_bij)
    have : ConnectedSpace CL := isConnected_iff_connectedSpace.mp hCL_conn
    have hCL_sub_conn : IsConnected (univ : Set CL) := isConnected_univ
    have hCK_sub_conn : IsConnected (univ : Set CK) := by
      have : (hhomeo.symm '' (univ : Set CL)) = univ :=
        Set.image_univ.trans hhomeo.symm.surjective.range_eq
      rw [← this]
      exact hCL_sub_conn.image hhomeo.symm hhomeo.symm.continuous.continuousOn
    have hval_img : (Subtype.val '' (univ : Set CK)) = CK := by ext x; simp
    have hCK_conn : IsConnected CK := by
      rw [← hval_img]
      exact hCK_sub_conn.image Subtype.val continuous_subtype_val.continuousOn
    simpa only [CK, linkK] using hCK_conn
  · -- Property 4: Triangle link ncard = 2
    intro t ht hcard
    have htne : t.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hpt⟩ := htne
    have hp : {p} ∈ K''.faces :=
      K''.down_closed ht (Finset.singleton_subset_iff.mpr hpt) (Finset.singleton_nonempty p)
    obtain ⟨f, haff, hinj, hnhds⟩ := hvertex_chart p hp
    obtain ⟨L, hLfin, hLspace, hLnhds, hLimg, hLpre, _⟩ :=
      vertex_star_simplicialImage K'' hp haff hinj hnhds
    have : Finite L.faces := hLfin.to_subtype
    obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp hLnhds
    have htSt : t ∈ (starComplex K'' p).faces := ⟨ht, by rw [Finset.insert_eq_of_mem hpt]; exact ht⟩
    have ht'L : t.image f ∈ L.faces := hLimg t htSt
    have ht_sub : (t : Set E) ⊆ closedStar K'' p := fun v hv =>
      (starComplex_space K'' p hp) ▸ (starComplex K'' p).convexHull_subset_space htSt
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
    have ht'card : (t.image f).card = 3 := by
      rw [Finset.card_image_of_injOn (hinj.mono ht_sub)]; exact hcard
    obtain ⟨x₀, hx₀_open, hx₀_ball⟩ :=
      exists_mem_openSimplex_ball (Finset.mem_image_of_mem f hpt) hr₀
    obtain ⟨δ, hδ, hball_δ, havoid⟩ :=
      exists_ball_avoiding_nonSupersets L ht'L hx₀_open hx₀_ball hball
    have hncardL := triangle_link_ncard_two_local L ht'L ht'card hx₀_open hδ hball_δ havoid
    let SK : Set E := {q : E | {q} ∈ K''.faces ∧ Disjoint t {q} ∧ t ∪ {q} ∈ K''.faces}
    let SL : Set E3 := {q' : E3 | {q'} ∈ L.faces ∧ Disjoint (t.image f) {q'} ∧ t.image f ∪ {q'} ∈ L.faces}
    have hSK_sub : SK ⊆ closedStar K'' p := fun q hq => by
      have hpu : p ∈ t ∪ {q} := Finset.mem_union_left {q} hpt
      have hqu : q ∈ t ∪ {q} := Finset.mem_union_right t (Finset.mem_singleton_self q)
      exact mem_biUnion (x := t ∪ {q})
        ⟨hq.2.2, subset_convexHull ℝ _ (Finset.mem_coe.mpr hpu)⟩
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr hqu))
    have himg : f '' SK = SL := by
      apply Subset.antisymm
      · rintro _ ⟨q, ⟨hqF, hdisj, hunion⟩, rfl⟩
        have hqSt : ({q} : Finset E) ∈ (starComplex K'' p).faces := by
          refine ⟨hqF, K''.down_closed hunion ?_ (Finset.insert_nonempty p {q})⟩
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Finset.mem_union_left {q} hpt
          · exact Finset.mem_union_right t hv'
        have hunionSt : t ∪ {q} ∈ (starComplex K'' p).faces :=
          ⟨hunion, by rw [Finset.insert_eq_of_mem (Finset.mem_union_left {q} hpt)]; exact hunion⟩
        refine ⟨by simpa using hLimg {q} hqSt, ?_, ?_⟩
        · rw [Finset.disjoint_singleton_right]
          intro hmem
          obtain ⟨v, hv, hfv⟩ := Finset.mem_image.mp hmem
          have hvq : v = q := hinj (ht_sub hv) (hSK_sub ⟨hqF, hdisj, hunion⟩) hfv
          exact Finset.disjoint_left.mp hdisj hv (hvq ▸ Finset.mem_singleton_self q)
        · have : t.image f ∪ {f q} = (t ∪ {q}).image f := by simp
          rw [this]
          exact hLimg _ hunionSt
      · intro q' ⟨hq'L, hdisj', hunion'⟩
        obtain ⟨u, huSt, huimg⟩ := hLpre {q'} hq'L
        obtain ⟨σ, hσSt, hσimg⟩ := hLpre _ hunion'
        have hu_sub : (u : Set E) ⊆ closedStar K'' p := fun v hv =>
          (starComplex_space K'' p hp) ▸ (starComplex K'' p).convexHull_subset_space huSt
            (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
        have hucard : u.card = 1 := by
          rw [← Finset.card_image_of_injOn (hinj.mono hu_sub), ← huimg, Finset.card_singleton]
        obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hucard
        have hfq : f q = q' := by
          have : ({f q} : Finset E3) = {q'} := by simpa using huimg.symm
          exact Finset.singleton_injective this
        subst hfq
        have hσ_sub : (σ : Set E) ⊆ closedStar K'' p := fun v hv =>
          (starComplex_space K'' p hp) ▸ (starComplex K'' p).convexHull_subset_space hσSt
            (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
        have hσ_eq : σ = t ∪ {q} := by
          ext v
          constructor
          · intro hv
            have hfv : f v ∈ t.image f ∪ {f q} := hσimg ▸ Finset.mem_image_of_mem f hv
            rcases Finset.mem_union.mp hfv with h1 | h2
            · obtain ⟨w, hw, hfw⟩ := Finset.mem_image.mp h1
              exact Finset.mem_union_left {q} (hinj (ht_sub hw) (hσ_sub hv) hfw ▸ hw)
            · rw [Finset.mem_singleton] at h2
              exact Finset.mem_union_right t (Finset.mem_singleton.mpr (hinj (hσ_sub hv) (hu_sub (Finset.mem_singleton_self q)) h2))
          · intro hv
            have hv_st : v ∈ closedStar K'' p := by
              rcases Finset.mem_union.mp hv with h1 | h2
              · exact ht_sub h1
              · rw [Finset.mem_singleton] at h2; exact h2 ▸ hu_sub (Finset.mem_singleton_self q)
            have hfv : f v ∈ σ.image f := by
              rw [← hσimg]
              rcases Finset.mem_union.mp hv with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_image_of_mem f h1)
              · rw [Finset.mem_singleton] at h2; subst h2; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
            obtain ⟨w, hw, hfw⟩ := Finset.mem_image.mp hfv
            exact hinj (hσ_sub hw) hv_st hfw ▸ hw
        have hdisj : Disjoint t {q} := by
          rw [Finset.disjoint_singleton_right]
          intro hqt
          exact Finset.disjoint_singleton_right.mp hdisj' (Finset.mem_image_of_mem f hqt)
        exact ⟨q, ⟨huSt.1, hdisj, hσ_eq ▸ hσSt.1⟩, rfl⟩
    have hSK_ncard : SK.ncard = 2 := by
      rw [← (hinj.mono hSK_sub).ncard_image, himg]
      exact hncardL
    dsimp only
    convert hSK_ncard using 2
    ext q
    simp only [SK, mem_ofPred_eq, Finset.disjoint_singleton_right, Finset.union_singleton]
    rfl
  · -- Property 5: Vertex star locally flat embedding
    intro p hp
    obtain ⟨f, haff, hinj, hnhds⟩ := hvertex_chart p hp
    refine ⟨f, ?_, ?_, ?_⟩
    · intro s hs
      have hsSt : s ∈ (starComplex K'' p).faces := by
        refine ⟨hs.1, ?_⟩
        convert hs.2 using 1
        ext x
        simp
      obtain ⟨A, hA⟩ := haff s hsSt
      exact ⟨⟨A, A.continuous_of_finiteDimensional⟩, hA⟩
    · dsimp only
      convert hinj using 1
      convert hstar_eq p hp using 2
    · dsimp only
      have : (⋃ t ∈ {t | t ∈ K''.faces ∧ {p} ∪ t ∈ K''.faces}, convexHull ℝ (t : Set E)) = closedStar K'' p := by
        convert hstar_eq p hp using 2
      rw [this]
      exact ⟨f p, mem_interior_iff_mem_nhds.mpr hnhds⟩
  · -- Property 6: Nonempty (M ≃ₜ K''.space)
    let g : K''.space → M := fun x => T''.map x.1
    have hg_cont : Continuous g := continuousOn_iff_continuous_domRestrict.mp T''.continuousOn
    have hg_bij : Function.Bijective g := by
      refine ⟨fun x₁ x₂ h => Subtype.ext (T''.bijOn.injOn x₁.2 x₂.2 h), fun y => ?_⟩
      obtain ⟨x, hx, rfl⟩ := T''.bijOn.surjOn (mem_univ y)
      exact ⟨⟨x, hx⟩, rfl⟩
    let hhomeo : K''.space ≃ₜ M := hg_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg_bij)
    exact ⟨hhomeo.symm⟩

end OMA_H2_Bridge

end H2Assembly

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1.H2 := by
  intro M _ _ _ _ _ a ha
  exact OMA_H2_Bridge.exists_locally_flat_triangulation M a
    (fun e he e' he' => OMA_H2_Bridge.isPiecewiseAffineOn_of_fin (ha e he e' he'))
