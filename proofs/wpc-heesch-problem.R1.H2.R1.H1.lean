-- Credit: @MBimrose
import OMAReductions.R_wpc_heesch_problem_R1_H2_R1
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Tactic

/-!
# wpc-heesch-problem.R1.H2.R1.H1 — polygonization of convex figures with one corona

A convex figure with a first corona has polygonal frontier: its frontier is covered
by the finitely many first-corona tiles, and each tile meets `S` in a convex set
with empty interior, hence in a proper affine subspace (a point or a segment).
-/

open Set
open OMA.S_wpc_heesch_problem

namespace OMA.P_wpc_heesch_problem_R1_H2_R1_H1

variable {S U : Set Plane}

lemma figure_isCompact (hfig : IsFigure S) : IsCompact S := by
  rcases hfig with ⟨φ⟩
  have : CompactSpace ↥(Metric.closedBall (0 : Plane) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Plane) 1)
  have : CompactSpace ↥S := φ.compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

lemma compact_of_mem_packing (hfig : IsFigure S) {T : Set (Set Plane)}
    (hpack : IsPacking S T) {U : Set Plane} (hU : U ∈ T) : IsCompact U := by
  rcases hpack.1 U hU with ⟨e, he⟩
  rw [← he]
  exact (figure_isCompact hfig).image e.continuous

lemma convex_of_mem_packing (hconv : Convex ℝ S) {T : Set (Set Plane)}
    (hpack : IsPacking S T) {U : Set Plane} (hU : U ∈ T) : Convex ℝ U := by
  rcases hpack.1 U hU with ⟨e, he⟩
  rw [← he]
  exact hconv.affine_image (e.toRealAffineIsometryEquiv : Plane →ᵃ[ℝ] Plane)

lemma interior_inter_eq_empty (h : Disjoint (interior U) (interior S)) :
    interior (U ∩ S) = ∅ := by
  rw [interior_inter]
  exact Set.disjoint_iff_inter_eq_empty.mp h

/-- **Polygonization**: a convex figure with a first corona has frontier covered
by finitely many proper affine subspaces (i.e. it is a convex polygon). -/
lemma exists_finset_affineSubspace_covering_frontier
    (hfig : IsFigure S) (hconv : Convex ℝ S) (hsurr : CanSurround S 1) :
    ∃ L : Finset (AffineSubspace ℝ Plane),
      (∀ l ∈ L, l ≠ ⊤) ∧ frontier S ⊆ ⋃ l ∈ L, (l : Set Plane) := by
  classical
  obtain ⟨layers, h0, hfin, hpack, hstep⟩ := hsurr
  have hSclosed : IsClosed S := (figure_isCompact hfig).isClosed
  have hstep0 := hstep 0 Nat.zero_lt_one
  set U1 : Set Plane := ⋃₀ (tilesThrough layers 1) with hU1
  have hSsub : S ⊆ interior U1 := by
    have h := hstep0.2
    have hs : ⋃₀ (tilesThrough layers 0) = S := by
      simp [tilesThrough, h0]
    rwa [hs] at h
  have htiles1 : tilesThrough layers 1 = layers 0 ∪ layers 1 := by
    ext V
    simp only [tilesThrough, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨i, hi, hV⟩
      interval_cases i
      · exact Or.inl hV
      · exact Or.inr hV
    · rintro (hV | hV)
      · exact ⟨0, by norm_num, hV⟩
      · exact ⟨1, le_rfl, hV⟩
  have hU1eq : U1 = S ∪ ⋃₀ (layers 1) := by
    rw [hU1, htiles1, Set.sUnion_union, h0]
    simp
  have hL1fin : (layers 1).Finite := hfin 1 le_rfl
  have hL1'fin : (layers 1 \ {S}).Finite := hL1fin.sdiff
  have hL1'sub : layers 1 \ {S} ⊆ tilesThrough layers 1 := by
    intro V hV
    exact Set.mem_iUnion₂.mpr ⟨1, le_rfl, hV.1⟩
  have hS_in : S ∈ tilesThrough layers 1 := Set.mem_iUnion₂.mpr ⟨0, by norm_num, by simp [h0]⟩
  have hL1'compact : IsCompact (⋃₀ (layers 1 \ {S})) := by
    rw [Set.sUnion_eq_biUnion]
    exact hL1'fin.isCompact_biUnion fun V hV =>
      compact_of_mem_packing hfig hpack (hL1'sub hV)
  -- Every frontier point lies in a first-corona tile different from `S`.
  have hcover : frontier S ⊆ ⋃₀ (layers 1 \ {S}) := by
    intro p hp
    have hpS : p ∈ S := (hSclosed.frontier_eq ▸ hp).1
    have hpint : p ∉ interior S := (hSclosed.frontier_eq ▸ hp).2
    by_contra hnot
    rcases Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds (hSsub hpS)) with ⟨ε, hε, hballU1⟩
    have hU1sub : U1 ⊆ S ∪ ⋃₀ (layers 1 \ {S}) := by
      rw [hU1eq]
      intro x hx
      rcases hx with hxS | hxU
      · exact Or.inl hxS
      · rcases Set.mem_sUnion.mp hxU with ⟨V, hV, hxV⟩
        by_cases hVS : V = S
        · exact Or.inl (hVS ▸ hxV)
        · exact Or.inr (Set.mem_sUnion.mpr ⟨V, ⟨hV, hVS⟩, hxV⟩)
    have hball_sub : Metric.ball p ε ⊆ S ∪ ⋃₀ (layers 1 \ {S}) :=
      Subset.trans hballU1 (Subset.trans interior_subset hU1sub)
    by_cases hsne : (⋃₀ (layers 1 \ {S})).Nonempty
    · have hpos : 0 < Metric.infDist p (⋃₀ (layers 1 \ {S})) :=
        (hL1'compact.isClosed.notMem_iff_infDist_pos hsne).mp hnot
      have hrpos : 0 < min ε (Metric.infDist p (⋃₀ (layers 1 \ {S}))) := lt_min hε hpos
      have hballS : Metric.ball p (min ε (Metric.infDist p (⋃₀ (layers 1 \ {S})))) ⊆ S := by
        intro x hx
        rw [Metric.mem_ball] at hx
        have hxε : x ∈ Metric.ball p ε := by
          rw [Metric.mem_ball]
          exact lt_of_lt_of_le hx (min_le_left _ _)
        have hxs : x ∉ ⋃₀ (layers 1 \ {S}) := by
          intro hxin
          have hle := Metric.infDist_le_dist_of_mem (x := p) (y := x) hxin
          rw [dist_comm] at hle
          have hxr : dist x p < Metric.infDist p (⋃₀ (layers 1 \ {S})) :=
            lt_of_lt_of_le hx (min_le_right _ _)
          linarith
        rcases hball_sub hxε with h | h
        · exact h
        · exact absurd h hxs
      exact hpint (mem_interior.mpr
        ⟨_, hballS, Metric.isOpen_ball, Metric.mem_ball_self hrpos⟩)
    · rw [Set.not_nonempty_iff_eq_empty] at hsne
      rw [hsne] at hball_sub
      have hballS : Metric.ball p ε ⊆ S := by
        intro x hx
        rcases hball_sub hx with h | h
        · exact h
        · exact absurd h (by simp)
      exact hpint (mem_interior.mpr
        ⟨_, hballS, Metric.isOpen_ball, Metric.mem_ball_self hε⟩)
  -- finitely many tiles, each giving a proper affine subspace
  let f : Set Plane → AffineSubspace ℝ Plane := fun V => affineSpan ℝ (V ∩ S)
  refine ⟨hL1'fin.toFinset.image f, ?_, ?_⟩
  · intro l hl
    rcases Finset.mem_image.mp hl with ⟨V, hV, rfl⟩
    have hV' : V ∈ layers 1 \ {S} := hL1'fin.mem_toFinset.mp hV
    have hVpack : V ∈ tilesThrough layers 1 := hL1'sub hV'
    have hVconv : Convex ℝ V := convex_of_mem_packing hconv hpack hVpack
    have hVS : V ≠ S := hV'.2
    have hdisj : Disjoint (interior V) (interior S) := hpack.2 hVpack hS_in hVS
    have hinter : interior (V ∩ S) = ∅ := interior_inter_eq_empty hdisj
    intro htop
    have hne : (interior (V ∩ S)).Nonempty :=
      (Convex.interior_nonempty_iff_affineSpan_eq_top (hVconv.inter hconv)).mpr htop
    rw [hinter] at hne
    exact hne.ne_empty rfl
  · intro p hp
    rcases Set.mem_sUnion.mp (hcover hp) with ⟨V, hV, hpV⟩
    have hpS : p ∈ S := (hSclosed.frontier_eq ▸ hp).1
    refine Set.mem_iUnion₂.mpr ⟨f V, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨V, hL1'fin.mem_toFinset.mpr hV, rfl⟩
    · exact subset_affineSpan ℝ (V ∩ S) ⟨hpV, hpS⟩

end OMA.P_wpc_heesch_problem_R1_H2_R1_H1

/-- The step `H1` of reduction `wpc-heesch-problem.R1.H2.R1`. -/
theorem OMA.solution : OMA.R_wpc_heesch_problem_R1_H2_R1.H1 := by
  intro S hfig hconv hsurr
  exact OMA.P_wpc_heesch_problem_R1_H2_R1_H1.exists_finset_affineSubspace_covering_frontier
    (S := S) hfig hconv hsurr
