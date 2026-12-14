import OMAStatements.S_mo_247518
import Mathlib

-- Problem: mo-247518
-- Upstream: https://mathoverflow.net/questions/247518
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_247518

open SimpleGraph OMA.S_mo_247518

variable {V : Type} {G : SimpleGraph V} {A S C : Set V} {u v : V}

private theorem path_eq (hG : G.IsTree) {x y : V} {p q : G.Walk x y}
    (hp : p.IsPath) (hq : q.IsPath) : p = q :=
  (hG.existsUnique_path x y).unique hp hq

theorem endEdge_iff (hA : PathClosed G A) : EndEdge G A u v ↔ OnlyNeighbor G A u v := by
  constructor
  · rintro ⟨hu, hv, huv, h⟩
    refine ⟨hu, hv, huv, fun w hw huw ↦ ?_⟩
    have hm := h w hw huw.ne.symm huw.toWalk huw.isPath_toWalk
    simp only [huw.support_toWalk, List.mem_cons, List.mem_nil_iff, or_false] at hm
    exact (hm.resolve_left huv.ne.symm).symm
  · rintro ⟨hu, hv, huv, h⟩
    refine ⟨hu, hv, huv, fun z hz hzu p hp ↦ ?_⟩
    have ha := p.adj_snd (Walk.not_nil_of_ne hzu.symm)
    have hm : p.snd ∈ p.support := p.getVert_mem_support 1
    rwa [← h _ (hA hu hz p hp hm) ha]

private theorem exists_adj_mem (hG : G.IsTree) (hA : PathClosed G A) (hu : u ∈ A)
    (hz : ∃ z ∈ A, z ≠ u) : ∃ v ∈ A, G.Adj u v := by
  obtain ⟨z, hz, hzu⟩ := hz
  obtain ⟨p, hp⟩ := hG.connected.exists_isPath u z
  exact ⟨p.snd, hA hu hz p hp (p.getVert_mem_support 1),
    p.adj_snd (Walk.not_nil_of_ne hzu.symm)⟩

theorem delete_iff (hG : G.IsTree) (hA : PathClosed G A) (hu : u ∈ A)
    (hz : ∃ z ∈ A, z ≠ u) :
    PathClosed G (A \ {u}) ↔ ∃! v, EndEdge G A u v := by
  constructor
  · intro hdel
    obtain ⟨v, hv, huv⟩ := exists_adj_mem hG hA hu hz
    have honly : OnlyNeighbor G A u v := by
      refine ⟨hu, hv, huv, fun w hw huw ↦ ?_⟩
      by_contra hne
      let p := huv.toWalk.cons huw.symm
      have hp : p.IsPath := huv.isPath_toWalk.cons (by simp [huv.support_toWalk, huw.ne.symm, hne])
      have hm : u ∈ p.support := by simp [p, huv.support_toWalk]
      exact (hdel ⟨hw, huw.ne.symm⟩ ⟨hv, huv.ne.symm⟩ p hp hm).2 rfl
    refine ⟨v, endEdge_iff hA |>.mpr honly, fun w hw ↦ ?_⟩
    exact honly.2.2.2 w hw.2.1 hw.2.2.1
  · rintro ⟨v, ⟨_, _, huv, hend⟩, _⟩ x y hx hy p hp z hz'
    refine ⟨hA hx.1 hy.1 p hp hz', ?_⟩
    intro heq
    have hm : u ∈ p.support := by simpa only [Set.mem_singleton_iff.mp heq] using hz'
    obtain ⟨q, r, hq, hr, hqr⟩ := hp.mem_support_iff_exists_append.mp hm
    have hvq : v ∈ q.support := by
      simpa using hend x hx.1 hx.2 q.reverse hq.reverse
    have hvr : v ∈ r.support := hend y hy.1 hy.2 r hr
    exact (hqr ▸ hp).ne_of_mem_support_of_append huv.ne.symm hvq hvr rfl

theorem subset_hull : S ⊆ hull G S := fun _ hx _ _ hsub ↦ hsub hx

theorem hull_closed : PathClosed G (hull G S) := by
  intro x y hx hy p hp z hz B hB hSB
  exact hB (hx B hB hSB) (hy B hB hSB) p hp hz

private theorem finite_hull (hG : G.IsTree) (hS : S.Finite) (r : V) :
    (hull G S).Finite := by
  classical
  let p (x : V) := (hG.connected.exists_isPath r x).choose
  have hp (x : V) : (p x).IsPath := (hG.connected.exists_isPath r x).choose_spec
  -- The paths from the root to the generators form a finite set of vertices.
  let B := ⋃ x ∈ S, {z | z ∈ (p x).support}
  have hB : B.Finite := hS.biUnion fun x _ ↦ (p x).support.finite_toSet
  have hSB : S ⊆ B := by
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨x, hx, (p x).end_mem_support⟩
  have hclose : PathClosed G B := by
    intro x y hx hy q hq z hz
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨b, hb, hyb⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨px, tx, _, _, hpx⟩ := (hp a).mem_support_iff_exists_append.mp hxa
    obtain ⟨py, ty, _, _, hpy⟩ := (hp b).mem_support_iff_exists_append.mp hyb
    let w := px.reverse.append py
    have hqw : q = w.bypass := path_eq hG hq w.bypass_isPath
    have hzw : z ∈ w.support := w.support_bypass_subset_support (hqw ▸ hz)
    rcases (Walk.mem_support_append_iff px.reverse py).mp hzw with h | h
    · have h' : z ∈ px.support := by simpa using h
      exact Set.mem_iUnion₂.mpr ⟨a, ha, hpx ▸ px.support_subset_support_append_left tx h'⟩
    · exact Set.mem_iUnion₂.mpr ⟨b, hb, hpy ▸ py.support_subset_support_append_left ty h⟩
  exact hB.subset fun _ hx ↦ hx B hclose hSB

private theorem endEdge_outside (hG : G.IsTree) (hA : PathClosed G A) (hC : PathClosed G C)
    (hfin : A.Finite) (hnon : A.Nontrivial) (hout : (A \ C).Nonempty) :
    ∃ u v, EndEdge G A u v ∧ u ∉ C := by
  classical
  -- Root the tree in the intersection when possible.
  have hroot : ∃ r ∈ A, (∀ w ∈ A, w ∈ C → r ∈ C) ∧ ∃ z ∈ A \ C, z ≠ r := by
    by_cases h : (A ∩ C).Nonempty
    · obtain ⟨r, hrA, hrC⟩ := h
      obtain ⟨z, hz⟩ := hout
      exact ⟨r, hrA, fun _ _ _ ↦ hrC, z, hz, fun he ↦ hz.2 (he ▸ hrC)⟩
    · obtain ⟨r, hr, z, hz, hrz⟩ := hnon
      exact ⟨r, hr, fun w hw hwC ↦ (h ⟨w, hw, hwC⟩).elim, z,
        ⟨hz, fun hzC ↦ h ⟨z, hz, hzC⟩⟩, hrz.symm⟩
  obtain ⟨r, hrA, hrC, z, hz, hzr⟩ := hroot
  obtain ⟨u, hu, hmax⟩ :=
    Set.exists_max_image (A \ C) (G.dist r) (hfin.subset Set.sdiff_subset) hout
  have hru : r ≠ u := by
    intro he
    have hle := hmax z hz
    rw [← he, dist_self] at hle
    exact (hG.connected.pos_dist_of_ne hzr.symm).not_ge hle
  obtain ⟨p, hp, hlen⟩ := hG.connected.exists_path_of_dist r u
  have hadj := (p.adj_penultimate (Walk.not_nil_of_ne hru)).symm
  have hv := hA hrA hu.1 p hp (p.getVert_mem_support (p.length - 1))
  refine ⟨u, p.penultimate, (endEdge_iff hA).mpr ⟨hu.1, hv, hadj, ?_⟩, hu.2⟩
  intro w hw huw
  by_cases hm : w ∈ p.support
  · exact hG.isAcyclic.eq_penultimate_of_adj_end hp huw hm
  · have hq := hp.concat hm huw
    have hwC : w ∉ C := by
      intro hwC
      exact hu.2 (hC (hrC w hw hwC) hwC _ hq
        (p.support_subset_support_concat huw p.end_mem_support))
    obtain ⟨q, hq', hqdist⟩ := hG.connected.exists_path_of_dist r w
    have he := path_eq hG hq' hq
    rw [he, Walk.length_concat, hlen] at hqdist
    exact False.elim (Nat.not_succ_le_self _ (hqdist ▸ hmax w ⟨hw, hwC⟩))

private theorem endEdge_neighbor_mem (hG : G.IsTree) (he : EndEdge G A u v)
    {B D : Set V} (hB : PathClosed G B) (hD : PathClosed G D)
    (huB : u ∈ B) (huD : u ∉ D) (hmeet : (B ∩ D).Nonempty)
    {z : V} (hzA : z ∈ A) (hzu : z ≠ u) (hz : z ∈ B ∪ D) : v ∈ B := by
  classical
  obtain ⟨_, _, huv, hend⟩ := he
  obtain ⟨p, hp⟩ := hG.connected.exists_isPath u z
  have hv := hend z hzA hzu p hp
  rcases hz with hzB | hzD
  · exact hB huB hzB p hp hv
  · obtain ⟨t, htB, htD⟩ := hmeet
    obtain ⟨q, hq⟩ := hG.connected.exists_isPath u t
    obtain ⟨r, hr⟩ := hG.connected.exists_isPath t z
    have hs := hG.isAcyclic.eq_snd_of_adj_start hp huv hv
    have hedge : s(u, v) ∈ p.edges := hs ▸ p.mk_start_snd_mem_edges (Walk.not_nil_of_ne hzu.symm)
    -- The edge survives on the walk through the intersection, whose second part avoids u.
    have hpath := path_eq hG hp (q.append r).bypass_isPath
    have hmem := (q.append r).edges_bypass_subset_edges (hpath ▸ hedge)
    rw [Walk.edges_append, List.mem_append] at hmem
    rcases hmem with hn | hn
    · exact hB huB htB q hq (q.snd_mem_support_of_mem_edges hn)
    · exact (huD (hD htD hzD r hr (r.fst_mem_support_of_mem_edges hn))).elim

theorem hull_endEdges (hG : G.IsTree) (hfin : S.Finite) (hnon : S.Nontrivial)
    {A₁ A₂ : Set V} (h₁ : PathClosed G A₁) (h₂ : PathClosed G A₂) (hcover : S ⊆ A₁ ∪ A₂) :
    (∀ u v, EndEdge G (hull G S) u v →
      u ∈ S ∧ (u ∉ A₁ ∩ A₂ →
        (u ∈ A₁ \ A₂ ∧ ((A₁ ∩ A₂).Nonempty → v ∈ A₁)) ∨
        (u ∈ A₂ \ A₁ ∧ ((A₁ ∩ A₂).Nonempty → v ∈ A₂)))) ∧
    (¬ S ⊆ A₁ ∩ A₂ ↔ ∃ u v, EndEdge G (hull G S) u v ∧ u ∉ A₁ ∩ A₂) := by
  have hA : PathClosed G (hull G S) := hull_closed
  have hS : S ⊆ hull G S := subset_hull
  have hC : PathClosed G (A₁ ∩ A₂) := by
    intro x y hx hy p hp z hz
    exact ⟨h₁ hx.1 hy.1 p hp hz, h₂ hx.2 hy.2 p hp hz⟩
  refine ⟨?_, ?_⟩
  · intro u v he
    have honly := (endEdge_iff hA).mp he
    have hu : u ∈ S := by
      by_contra hu
      have hdel := (delete_iff hG hA he.1 ⟨v, he.2.1, he.2.2.1.ne.symm⟩).mpr
        ⟨v, he, fun w hw ↦ honly.2.2.2 w hw.2.1 hw.2.2.1⟩
      exact (he.1 _ hdel (fun x hx ↦ ⟨hS hx, fun hxu ↦ hu (hxu ▸ hx)⟩)).2 rfl
    refine ⟨hu, fun hout ↦ ?_⟩
    obtain ⟨z, hz, hzu⟩ := hnon.exists_ne u
    rcases hcover hu with hu₁ | hu₂
    · have hno₂ : u ∉ A₂ := fun hu₂ ↦ hout ⟨hu₁, hu₂⟩
      exact Or.inl ⟨⟨hu₁, hno₂⟩, fun hmeet ↦
        endEdge_neighbor_mem hG he h₁ h₂ hu₁ hno₂ hmeet (hS hz) hzu (hcover hz)⟩
    · have hno₁ : u ∉ A₁ := fun hu₁ ↦ hout ⟨hu₁, hu₂⟩
      exact Or.inr ⟨⟨hu₂, hno₁⟩, fun hmeet ↦
        endEdge_neighbor_mem hG he h₂ h₁ hu₂ hno₁ (by simpa only [Set.inter_comm] using hmeet)
          (hS hz) hzu (by simpa only [Set.union_comm] using hcover hz)⟩
  · constructor
    · intro h
      obtain ⟨s, hs, hsC⟩ := Set.not_subset.mp h
      exact endEdge_outside hG hA hC (finite_hull hG hfin s) (hnon.mono hS)
        ⟨s, hS hs, hsC⟩
    · rintro ⟨u, v, he, hu⟩ h
      exact hu (he.1 _ hC h)

end OMA.Aux_mo_247518

theorem OMA.solution : type_of% @OMA.S_mo_247518.main := by
  intro V G hG
  refine ⟨?_, ?_, ?_⟩
  · exact fun A hA u v ↦ OMA.Aux_mo_247518.endEdge_iff hA
  · exact fun A hA u hu hz ↦ OMA.Aux_mo_247518.delete_iff hG hA hu hz
  · exact fun S A₁ A₂ hfin hnon h₁ h₂ hcover ↦
      OMA.Aux_mo_247518.hull_endEdges hG hfin hnon h₁ h₂ hcover
