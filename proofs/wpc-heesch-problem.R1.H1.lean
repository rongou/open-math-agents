/-
Proof of H1 for wpc-heesch-problem.R1:
Strictly convex planar figures cannot be surrounded by even one corona of congruent copies.
Credit: @bigdegenenergy
-/
import OMAReductions.R_wpc_heesch_problem_R1
import Mathlib.Analysis.Normed.Affine.MazurUlam

open OMA.S_wpc_heesch_problem

namespace OMA.P_wpc_heesch_problem_R1_H1

private lemma figure_isCompact {S : Set Plane} (hfig : IsFigure S) : IsCompact S := by
  rcases hfig with ⟨φ⟩
  have : CompactSpace ↥(Metric.closedBall (0 : Plane) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Plane) 1)
  have : CompactSpace ↥S := φ.compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

private lemma strictConvex_figure_interior_nonempty {S : Set Plane}
    (hfig : IsFigure S) (hsc : StrictConvex ℝ S) :
    (interior S).Nonempty := by
  rcases hfig with ⟨φ⟩
  let p₀ : Plane := 0
  let p₁ : Plane := !₂[1, 0]
  have hp₀ : p₀ ∈ Metric.closedBall (0 : Plane) 1 := by simp [p₀]
  have hp₁ : p₁ ∈ Metric.closedBall (0 : Plane) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖p₁‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [p₁, Fin.sum_univ_two]
    nlinarith [norm_nonneg p₁]
  have hne : (⟨p₀, hp₀⟩ : ↥(Metric.closedBall (0 : Plane) 1)) ≠ ⟨p₁, hp₁⟩ := by
    intro h
    have h0 : p₀ 0 = p₁ 0 := congrArg (fun z => z.1 0) h
    simp [p₀, p₁] at h0
  have hφne : (φ ⟨p₀, hp₀⟩).1 ≠ (φ ⟨p₁, hp₁⟩).1 := by
    intro h
    exact hne (φ.injective (Subtype.ext h))
  have hseg : openSegment ℝ (φ ⟨p₀, hp₀⟩).1 (φ ⟨p₁, hp₁⟩).1 ⊆ interior S :=
    hsc.openSegment_subset (φ ⟨p₀, hp₀⟩).2 (φ ⟨p₁, hp₁⟩).2 hφne
  exact ⟨midpoint ℝ (φ ⟨p₀, hp₀⟩).1 (φ ⟨p₁, hp₁⟩).1, hseg (midpoint_mem_openSegment _ _)⟩

private lemma frontier_infinite_of_closed_bounded_interior_nonempty
    {S : Set Plane} (hclosed : IsClosed S) (hbound : Bornology.IsBounded S)
    (hint : (interior S).Nonempty) :
    (frontier S).Infinite := by
  rcases hint with ⟨p, hp⟩
  rcases Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp) with ⟨r, hr, hball⟩
  rcases hbound.subset_ball p with ⟨R, hR⟩
  let A : Plane → Set ℝ := fun v => {t : ℝ | 0 ≤ t ∧ p + t • v ∈ S}
  have hA_nonempty : ∀ v : Plane, ‖v‖ = 1 → r / 2 ∈ A v := by
    intro v hv
    refine ⟨by positivity, ?_⟩
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      hv, mul_one]
    linarith
  have hA_bdd : ∀ v : Plane, ‖v‖ = 1 → BddAbove (A v) := by
    intro v hv
    refine ⟨R, fun t ht => ?_⟩
    have hmem : p + t • v ∈ Metric.ball p R := hR ht.2
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1,
      hv, mul_one] at hmem
    exact hmem.le
  have hA_closed : ∀ v : Plane, IsClosed (A v) := by
    intro v
    exact isClosed_Ici.inter (hclosed.preimage (by continuity))
  let ray : Plane → Plane := fun v => p + sSup (A v) • v
  have hray_frontier : ∀ v : Plane, ‖v‖ = 1 → ray v ∈ frontier S := by
    intro v hv
    have hsSup_mem : sSup (A v) ∈ A v :=
      (hA_closed v).csSup_mem ⟨r / 2, hA_nonempty v hv⟩ (hA_bdd v hv)
    have hS : ray v ∈ S := hsSup_mem.2
    have hnot_int : ray v ∉ interior S := by
      intro hint_ray
      rcases Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint_ray) with ⟨ε, hε, hball_ε⟩
      have hmem_ε : p + (sSup (A v) + ε / 2) • v ∈ S := by
        apply interior_subset
        apply hball_ε
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : p + (sSup (A v) + ε / 2) • v - ray v = (ε / 2) • v := by
          dsimp [ray]
          rw [add_smul]
          abel
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), hv, mul_one]
        linarith
      have hle : sSup (A v) + ε / 2 ≤ sSup (A v) :=
        le_csSup (hA_bdd v hv) ⟨by linarith [hsSup_mem.1], hmem_ε⟩
      linarith
    rw [frontier, hclosed.closure_eq]
    exact ⟨hS, hnot_int⟩
  have hray_inj : ∀ {v₁ v₂ : Plane}, ‖v₁‖ = 1 → ‖v₂‖ = 1 → ray v₁ = ray v₂ → v₁ = v₂ := by
    intro v₁ v₂ hv₁ hv₂ hEq
    have hsmul : sSup (A v₁) • v₁ = sSup (A v₂) • v₂ := by
      simpa [ray] using hEq
    have hs₁ : 0 < sSup (A v₁) :=
      lt_of_lt_of_le (by positivity) (le_csSup (hA_bdd v₁ hv₁) (hA_nonempty v₁ hv₁))
    have hs₂ : 0 < sSup (A v₂) :=
      lt_of_lt_of_le (by positivity) (le_csSup (hA_bdd v₂ hv₂) (hA_nonempty v₂ hv₂))
    have hnorm : sSup (A v₁) = sSup (A v₂) := by
      have h := congrArg norm hsmul
      simpa [norm_smul, Real.norm_of_nonneg hs₁.le, Real.norm_of_nonneg hs₂.le, hv₁, hv₂] using h
    rw [hnorm] at hsmul
    exact smul_right_injective Plane hs₂.ne' hsmul
  let w : ℕ → Plane := fun n => !₂[1, (n : ℝ)]
  have hw_ne : ∀ n : ℕ, w n ≠ 0 := by
    intro n h
    have h0 : (w n) 0 = (0 : Plane) 0 := congrArg (fun z => z 0) h
    simp [w] at h0
  let u : ℕ → Plane := fun n => (‖w n‖⁻¹) • w n
  have hu_norm : ∀ n : ℕ, ‖u n‖ = 1 := by
    intro n
    have hpos : 0 < ‖w n‖ := norm_pos_iff.mpr (hw_ne n)
    simp [u, norm_smul, abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hu_inj : Function.Injective u := by
    intro m n hmn
    have hm_pos : 0 < ‖w m‖ := norm_pos_iff.mpr (hw_ne m)
    have h0 : (u m) 0 = (u n) 0 := congrArg (fun z => z 0) hmn
    have hinv : ‖w m‖⁻¹ = ‖w n‖⁻¹ := by
      simpa [u, w] using h0
    have h1 : (u m) 1 = (u n) 1 := congrArg (fun z => z 1) hmn
    have hmul : ‖w m‖⁻¹ * (m : ℝ) = ‖w n‖⁻¹ * (n : ℝ) := by
      simpa [u, w] using h1
    rw [← hinv] at hmul
    have hreal : (m : ℝ) = (n : ℝ) := mul_left_cancel₀ (inv_ne_zero hm_pos.ne') hmul
    exact Nat.cast_injective hreal
  refine Set.infinite_of_injective_forall_mem (fun m n hmn => ?_)
    (fun n => hray_frontier (u n) (hu_norm n))
  exact hu_inj (hray_inj (hu_norm m) (hu_norm n) hmn)

end OMA.P_wpc_heesch_problem_R1_H1

theorem OMA.solution : OMA.R_wpc_heesch_problem_R1.H1 := by
  intro S hfig hsc hsurr
  have hcomp : IsCompact S := OMA.P_wpc_heesch_problem_R1_H1.figure_isCompact hfig
  have hclosed : IsClosed S := hcomp.isClosed
  have hbound : Bornology.IsBounded S := hcomp.isBounded
  have hint : (interior S).Nonempty :=
    OMA.P_wpc_heesch_problem_R1_H1.strictConvex_figure_interior_nonempty hfig hsc
  have hinf : (frontier S).Infinite :=
    OMA.P_wpc_heesch_problem_R1_H1.frontier_infinite_of_closed_bounded_interior_nonempty
      hclosed hbound hint
  rcases hsurr with ⟨layers, h0, hfin, hpack, hstep⟩
  have hfin1 : (layers 1).Finite := hfin 1 (le_refl 1)
  let L₁ : Set (Set Plane) := layers 1 \ {S}
  have hL₁_fin : L₁.Finite := hfin1.sdiff
  have hcov : S ⊆ interior (S ∪ ⋃₀ L₁) := by
    have h0sub := (hstep 0 Nat.zero_lt_one).2
    have hleft : ⋃₀ (tilesThrough layers 0) = S := by
      ext x
      simp [tilesThrough, h0]
    have hright : ⋃₀ (tilesThrough layers 1) = S ∪ ⋃₀ L₁ := by
      ext x
      simp only [tilesThrough, Set.mem_sUnion, Set.mem_iUnion, exists_prop, Set.mem_union, L₁,
        Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨U, ⟨i, hi, hUi⟩, hxU⟩
        have hi01 : i = 0 ∨ i = 1 := by omega
        rcases hi01 with rfl | rfl
        · rw [h0, Set.mem_singleton_iff] at hUi
          left
          exact hUi ▸ hxU
        · by_cases hUS : U = S
          · left
            exact hUS ▸ hxU
          · right
            exact ⟨U, ⟨hUi, hUS⟩, hxU⟩
      · rintro (hxS | ⟨U, ⟨hUi, _⟩, hxU⟩)
        · refine ⟨S, ⟨0, Nat.zero_le 1, ?_⟩, hxS⟩
          rw [h0]
          exact Set.mem_singleton S
        · exact ⟨U, ⟨1, le_refl 1, hUi⟩, hxU⟩
    rw [hleft, hright] at h0sub
    exact h0sub
  have hL₁_mem : ∀ U ∈ L₁, U ∈ tilesThrough layers 1 := by
    intro U hU
    rw [tilesThrough, Set.mem_iUnion₂]
    exact ⟨1, le_refl 1, hU.1⟩
  have hL₁_closed : IsClosed (⋃₀ L₁) := by
    rw [Set.sUnion_eq_biUnion]
    apply hL₁_fin.isClosed_biUnion
    intro U hU
    rcases hpack.1 U (hL₁_mem U hU) with ⟨e, rfl⟩
    exact (hcomp.image e.continuous).isClosed
  have hfront_sub : frontier S ⊆ S ∩ ⋃₀ L₁ := by
    intro x hx
    have hx_sub : x ∈ S ∧ x ∉ interior S := by
      simpa [frontier, hclosed.closure_eq] using hx
    refine ⟨hx_sub.1, ?_⟩
    by_contra hx_not
    have hx_int_union : x ∈ interior (S ∪ ⋃₀ L₁) := hcov hx_sub.1
    have hopen : IsOpen (interior (S ∪ ⋃₀ L₁) ∩ (⋃₀ L₁)ᶜ) :=
      isOpen_interior.inter hL₁_closed.isOpen_compl
    have hsubS : interior (S ∪ ⋃₀ L₁) ∩ (⋃₀ L₁)ᶜ ⊆ S := by
      intro y hy
      rcases interior_subset hy.1 with hyS | hyL
      · exact hyS
      · exact False.elim (hy.2 hyL)
    exact hx_sub.2 (interior_maximal hsubS hopen ⟨hx_int_union, hx_not⟩)
  have hinter_subsingleton : ∀ U ∈ L₁, (S ∩ U).Subsingleton := by
    intro U hU x hx y hy
    by_contra hxy
    have hS_mem : S ∈ tilesThrough layers 1 := by
      rw [tilesThrough, Set.mem_iUnion₂]
      refine ⟨0, Nat.zero_le 1, ?_⟩
      rw [h0]
      exact Set.mem_singleton S
    have hdisj : Disjoint (interior S) (interior U) :=
      hpack.2 hS_mem (hL₁_mem U hU) (Ne.symm hU.2)
    rcases hpack.1 U (hL₁_mem U hU) with ⟨e, rfl⟩
    have hscU : StrictConvex ℝ (e '' S) := by
      let f : Plane →ᵃ[ℝ] Plane := e.toRealAffineIsometryEquiv.toAffineMap
      have hf_eq : f '' S = e '' S := by
        ext z
        simp [f, e.coeFn_toRealAffineIsometryEquiv]
      rw [← hf_eq]
      exact hsc.affine_image e.toHomeomorph.isOpenMap
    have hm_S : midpoint ℝ x y ∈ interior S :=
      hsc.openSegment_subset hx.1 hy.1 hxy (midpoint_mem_openSegment x y)
    have hm_U : midpoint ℝ x y ∈ interior (e '' S) :=
      hscU.openSegment_subset hx.2 hy.2 hxy (midpoint_mem_openSegment x y)
    exact (Set.disjoint_iff.mp hdisj) ⟨hm_S, hm_U⟩
  have hfin_inter : (S ∩ ⋃₀ L₁).Finite := by
    have heq : S ∩ ⋃₀ L₁ = ⋃ U ∈ L₁, (S ∩ U) := by
      ext x
      simp
    rw [heq]
    exact hL₁_fin.biUnion fun U hU => (hinter_subsingleton U hU).finite
  exact hinf (hfin_inter.subset hfront_sub)
