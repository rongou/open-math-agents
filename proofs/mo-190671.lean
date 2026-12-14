import OMAStatements.S_mo_190671
import Mathlib
open Set Topology OMA.S_mo_190671
private theorem avoid {X K : Type*} [TopologicalSpace X] [TopologicalSpace K] [T2Space K] {e : X → K} (he : IsEmbedding e) {x : X} {s : Set X} (hs : IsCompact s) (hx : x ∈ interior s) : e x ∉ closure (closure (range e) \ range e) := by
  obtain ⟨u, hu, h⟩ := he.isInducing.isOpen_iff.mp (isOpen_interior (s := s))
  have hux : e x ∈ u := by change x ∈ e ⁻¹' u; rwa [h]
  have hsub : u ∩ range e ⊆ e '' s := by
    rintro _ ⟨hy, y, rfl⟩
    apply mem_image_of_mem
    apply interior_subset
    rwa [← h]
  have hc := (hs.image he.continuous).isClosed
  intro hh
  obtain ⟨y, hy, hyc, hyn⟩ := (mem_closure_iff.mp hh) u hu hux
  obtain ⟨z, _, hz⟩ := closure_minimal hsub hc (hu.inter_closure ⟨hy, hyc⟩)
  exact hyn ⟨z, hz⟩

theorem OMA.solution : type_of% @OMA.S_mo_190671.main := by
  intro X K m c t k h e he hd
  let R := (range e)ᶜ
  have eqn : e '' bad X = closure R \ R := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, fun hn => hn ⟨x,rfl⟩⟩
      by_contra hn
      obtain ⟨s, hs, hxs, hsub⟩ := exists_compact_subset isClosed_closure.isOpen_compl hn
      have hsR : s ⊆ range e := by
        intro z hz
        by_contra hz'
        exact hsub hz (subset_closure hz')
      apply hx
      refine ⟨e ⁻¹' s, he.isCompact_iff.mpr (by rwa [image_preimage_eq_of_subset hsR]), ?_⟩
      exact interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage he.continuous) hxs
    · rintro ⟨hy, hn⟩
      obtain ⟨x,rfl⟩ : y ∈ range e := not_not.mp hn
      refine ⟨x, ?_, rfl⟩
      rintro ⟨s, hs, hx⟩
      apply avoid he hs hx
      rw [hd.closure_range]
      exact closure_mono (fun z hz => ⟨Set.mem_univ z, hz⟩ : R ⊆ univ \ range e) hy
  rw [he.isCompact_iff, eqn]
  constructor
  · intro inst
    letI : LocallyCompactSpace R := inst
    apply IsClosed.isCompact
    rw [← closure_eq_iff_isClosed]
    apply Subset.antisymm _ subset_closure
    intro y hy
    refine ⟨closure_minimal sdiff_subset isClosed_closure hy, ?_⟩
    intro hyr
    let x : R := ⟨y,hyr⟩
    obtain ⟨s, hs, hx⟩ := exists_compact_mem_nhds x
    apply avoid IsEmbedding.subtypeVal hs (mem_interior_iff_mem_nhds.mpr hx)
    simpa using hy
  · intro hc
    have hl : IsLocallyClosed R := by
      refine ⟨(closure R \ R)ᶜ, closure R, hc.isClosed.isOpen_compl, isClosed_closure, ?_⟩
      ext x
      have hsub := @subset_closure _ _ R x
      simp only [mem_inter_iff, mem_compl_iff, mem_sdiff]
      tauto
    exact hl.locallyCompactSpace
