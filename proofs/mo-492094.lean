import OMAStatements.S_mo_492094
import Mathlib
open Set
private lemma checker {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ConnectedSpace Y] {A B : Set X} {C D : Set Y} (cover : C ∪ D = univ) (a : A.Nonempty) (p : IsPreconnected A) (q : IsPreconnected B) (bb : (B ∩ closure A).Nonempty) (d : Dense C) : IsConnected (A ×ˢ C ∪ B ×ˢ D) := by
  obtain ⟨b,hb,hba⟩ := bb
  obtain ⟨x,hx⟩ := a
  obtain ⟨c,hc⟩ := d.nonempty
  refine ⟨⟨(x,c), Or.inl ⟨hx,hc⟩⟩, ?_⟩
  intro U V hu hv hcov hU hV
  by_contra hn
  have row {T : Set X} (ht : IsPreconnected T) (y : Y) (sub : ∀ z ∈ T, (z,y) ∈ A ×ˢ C ∪ B ×ˢ D) {W Z : Set (X × Y)} (hw : IsOpen W) (hz : IsOpen Z) (eqn : W ∪ Z = U ∪ V) (bad : W ∩ Z = U ∩ V) (hit : ∃ z ∈ T, (z,y) ∈ W) : ∀ z ∈ T, (z,y) ∈ W := by
    intro z hzt
    by_contra nh
    let f := fun t : X => (t,y)
    have cf : Continuous f := continuous_id.prodMk continuous_const
    have cv : T ⊆ f ⁻¹' W ∪ f ⁻¹' Z := fun t ht' => by simpa [f, ← eqn] using hcov (sub t ht')
    obtain ⟨t,htt,hw',hz'⟩ := ht _ _ (hw.preimage cf) (hz.preimage cf) cv hit ⟨z,hzt,(cv hzt).resolve_left nh⟩
    exact hn ⟨(t,y),sub t htt, bad ▸ (show (t,y) ∈ W ∩ Z from ⟨hw',hz'⟩)⟩
  let tr := fun W : Set (X × Y) => ⋃ z ∈ closure A, (fun y : Y => (z,y)) ⁻¹' W
  have op {W} (h : IsOpen W) : IsOpen (tr W) := isOpen_iUnion fun z => isOpen_iUnion fun _ => h.preimage (continuous_const.prodMk continuous_id)
  have inc {z y W} (hz : z ∈ closure A) (h : (z,y) ∈ W) : y ∈ tr W := mem_iUnion₂.mpr ⟨z,hz,h⟩
  have transfer {W Z} (hw : IsOpen W) (hz : IsOpen Z) (e : W ∪ Z = U ∪ V) (i : W ∩ Z = U ∩ V) {z : X × Y} (hs : z ∈ A ×ˢ C ∪ B ×ˢ D) (h : z ∈ W) : z.2 ∈ tr W := by
    rcases hs with hA | hB
    · exact inc (subset_closure hA.1) h
    · exact inc hba (row q z.2 (fun t ht => Or.inr ⟨ht,hB.2⟩) hw hz e i ⟨z.1,hB.1,h⟩ b hb)
  have cv : univ ⊆ tr U ∪ tr V := by
    intro y _
    have hy : y ∈ C ∪ D := cover.symm ▸ mem_univ y
    rcases hy with h|h
    · exact (hcov (show (x,y) ∈ A ×ˢ C ∪ B ×ˢ D from Or.inl ⟨hx,h⟩)).imp (inc (subset_closure hx)) (inc (subset_closure hx))
    · exact (hcov (show (b,y) ∈ A ×ˢ C ∪ B ×ˢ D from Or.inr ⟨hb,h⟩)).imp (inc hba) (inc hba)
  obtain ⟨u,hus,huu⟩ := hU
  obtain ⟨v,hvs,hvv⟩ := hV
  obtain ⟨y,_,hy⟩ := isPreconnected_univ _ _ (op hu) (op hv) cv ⟨u.2,trivial,transfer hu hv rfl rfl hus huu⟩ ⟨v.2,trivial,transfer hv hu (union_comm ..) (inter_comm ..) hvs hvv⟩
  obtain ⟨t,⟨htu,htv⟩,ht⟩ := d.inter_open_nonempty _ ((op hu).inter (op hv)) ⟨y,hy⟩
  have hit {W} (hw : IsOpen W) (hh : t ∈ tr W) : ∃ z ∈ A, (z,t) ∈ W := by
    obtain ⟨z,hz,hm⟩ := mem_iUnion₂.mp hh
    obtain ⟨s,hs,ha⟩ := mem_closure_iff.mp hz _ (hw.preimage (continuous_id.prodMk continuous_const)) hm
    exact ⟨s,ha,hs⟩
  obtain ⟨s,hs,hsv⟩ := hit hv htv
  exact hn ⟨(s,t),Or.inl ⟨hs,ht⟩,row p t (fun z h => Or.inl ⟨h,ht⟩) hu hv rfl rfl (hit hu htu) s hs,hsv⟩

theorem OMA.solution : type_of% @OMA.S_mo_492094.main := by
  intro X Y _ _ _ A B C D _ _ e _ a p q b c d
  exact ⟨checker e a p q b c, checker ((union_comm D C).trans e) a p q b d⟩
