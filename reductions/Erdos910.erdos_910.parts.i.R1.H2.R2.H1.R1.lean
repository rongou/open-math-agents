import OMAReductions.R_Erdos910_erdos_910_parts_i_R1_H2_R2

-- Credit: @Ethant35
/-
# Compact deletions and biconnected subspaces in Erdős 910

Author: Ethan

A cut in a connected subspace produces two connected wings meeting in
one point. The intersection hypothesis forces that point to disperse
the subspace. Either there is such a subspace or all subspaces are
free of dispersion points.

In both cases compact sets turn out to be countable. First handle
deletions on a countable compact support by recursively shrinking a
putative separator. Next, every compact part has dense complement:
two disjoint compact neighborhoods would yield disjoint connected
pieces. Finally, in an uncountable compact part, choose continuum many
points containing no continuous copy of Cantor space. A separation of
their complement would give a compact countable separator. This is
impossible away from the possible dispersion point. Restoring points
independently then contradicts the bound on connected subsets.

What remains is the homeomorphism problem for a countable union of
wings with a common dispersion point, and for spaces in which every
two nondegenerate connected subsets meet outside any compact part of
the first. Both cases allow arbitrary deletions supported on a compact
subset, provided the possible dispersion point is retained.
-/

namespace OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R2_H1_R1

open Set Cardinal
open scoped Cardinal

section Elementary
variable {α : Type*} [TopologicalSpace α] {X Y Z A B K : Set α} {p : α}

/-- Refine a relatively clopen piece of the puncture and keep track of the
two relative closedness conditions in the original ambient set. -/
theorem inherit_wing {Z : Set α} (hcl : closure Z ∩ Y ⊆ Z)
    (hop : closure (Y \ Z) ∩ Z ⊆ {p}) (hA : A ⊆ Z)
    (hclA : closure A ∩ Z ⊆ A) (hclB : closure B ∩ Z ⊆ B)
    (hi : A ∩ B = {p}) (hu : A ∪ B = Z) :
    closure A ∩ Y ⊆ A ∧ closure (Y \ A) ∩ A ⊆ {p} := by
  constructor
  · intro x hx
    exact hclA ⟨hx.1,hcl ⟨closure_mono hA hx.1,hx.2⟩⟩
  · intro x hx
    have hsub : Y \ A ⊆ (Y \ Z) ∪ B := by
      intro z hz
      by_cases hm : z ∈ Z
      · rw [← hu] at hm
        exact Or.inr (hm.resolve_left hz.2)
      · exact Or.inl ⟨hz.1,hm⟩
    have hh := closure_mono hsub hx.1
    rw [closure_union] at hh
    rcases hh with h | h
    · exact hop ⟨h,hA hx.2⟩
    · rw [← hi]
      exact ⟨hx.2,hclB ⟨h,hA hx.2⟩⟩

/-- No compact countable subset of the first set can account for the entire
intersection, if all of its points are permitted deletions. -/
theorem unavoidable_intersection {W : Set α} (hmeet : ∀ A ⊆ X, IsConnected A → A.Nontrivial →
      ∀ B ⊆ X, IsConnected B → B.Nontrivial → (A ∩ B).Nonempty)
    (hdel : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial →
      ∀ K ⊆ Y, IsCompact K → K.Countable → ∀ D ⊆ K, D ⊆ W →
        IsConnected (Y \ D) ∧ (Y \ D).Nontrivial) (hA : A ⊆ X) (hac : IsConnected A)
    (han : A.Nontrivial) (hB : B ⊆ X) (hbc : IsConnected B) (hbn : B.Nontrivial)
    (hK : K ⊆ A) (hkc : IsCompact K) (hcnt : K.Countable) (hkw : K ⊆ W) :
    ∃ x ∈ A ∩ B, x ∉ K := by
  obtain ⟨hc,hn⟩ := hdel A hA hac han K hK hkc hcnt K Subset.rfl hkw
  obtain ⟨x,hx,hxb⟩ := hmeet _ (sdiff_subset.trans hA) hc hn B hB hbc hbn
  exact ⟨x,⟨hx.1,hxb⟩,hx.2⟩

/-- The wings can be selected in arbitrary nonempty subfamilies. -/
theorem union_of_wings {F : ℕ → Set α}
    (hc : ∀ i, IsConnected (F i)) (hn : ∀ i, (F i).Nontrivial) (hp : ∀ i, p ∈ F i)
    {I : Set ℕ} (hi : I.Nonempty) :
    IsConnected (⋃ i ∈ I, F i) ∧ (⋃ i ∈ I, F i).Nontrivial := by
  obtain ⟨i,hi⟩ := hi
  have hnt := (hn i).mono (show F i ⊆ ⋃ j ∈ I, F j from
    fun _ hx => mem_iUnion₂.mpr ⟨i,hi,hx⟩)
  refine ⟨⟨hnt.nonempty,?_⟩,hnt⟩
  have h := isPreconnected_iUnion (s := fun j : I => F j.val)
    ⟨p,mem_iInter.mpr (fun j => hp j.val)⟩ (fun j => (hc j.val).isPreconnected)
  rwa [Set.iUnion_subtype] at h

end Elementary

section Wings
variable {α : Type*} [TopologicalSpace α] [T1Space α] {X Y A B : Set α} {p : α}

/-- A closed side of a separation away from a point is connected after putting
the point back.  This version works in the ambient space. -/
theorem closed_wing (hc : IsConnected Y) (hp : p ∈ Y)
    (hA : IsClosed A) (hB : IsClosed B) (hcover : Y \ {p} ⊆ A ∪ B)
    (hsep : (Y \ {p}) ∩ (A ∩ B) = ∅) :
    IsConnected (Y ∩ insert p A) := by
  refine ⟨⟨p, hp, by simp⟩, isPreconnected_iff_subset_of_disjoint_closed.mpr ?_⟩
  have aux : ∀ U V : Set α, IsClosed U → IsClosed V → Y ∩ insert p A ⊆ U ∪ V →
      (Y ∩ insert p A) ∩ (U ∩ V) = ∅ → p ∈ U → Y ∩ insert p A ⊆ U := by
    intro U V hU hV hcov hdis hpU
    have hx := isPreconnected_iff_subset_of_disjoint_closed.mp hc.isPreconnected
      (U ∪ insert p B) (V ∩ insert p A) (hU.union (isClosed_singleton.union hB)) (hV.inter (isClosed_singleton.union hA))
    simp only [Set.subset_def, mem_inter_iff, mem_union, mem_insert_iff, mem_sdiff,
      mem_singleton_iff, Set.eq_empty_iff_forall_notMem] at *
    grind
  intro U V hU hV hcov hdis
  rcases hcov ⟨hp, by simp⟩ with hpU | hpV
  · exact Or.inl (aux U V hU hV hcov hdis hpU)
  · exact Or.inr (aux V U hV hU (by rwa [union_comm]) (by rwa [inter_comm V U]) hpV)

theorem infinite_connected (hc : IsConnected Y) (hnt : Y.Nontrivial) : Y.Infinite := by
  intro hfin
  obtain ⟨p, hp⟩ := hc.nonempty
  obtain ⟨q, hq, hne⟩ := hnt.exists_ne p
  have h := isPreconnected_iff_subset_of_disjoint_closed.mp hc.isPreconnected
    {p} (Y \ {p}) isClosed_singleton (hfin.sdiff.isClosed)
  simp only [Set.subset_def, mem_inter_iff, mem_union, mem_sdiff, mem_singleton_iff,
    Set.eq_empty_iff_forall_notMem] at *
  grind

/-- Split a cut point into two closed, nondegenerate, connected wings.
The last clause records how the wings separate the puncture. -/
theorem split_cut (hc : IsConnected Y) (hp : p ∈ Y) (hcut : ¬ IsPreconnected (Y \ {p})) :
    ∃ A B : Set α, A ⊆ Y ∧ B ⊆ Y ∧ IsConnected A ∧ IsConnected B ∧
      A.Nontrivial ∧ B.Nontrivial ∧ A ∩ B = {p} ∧ A ∪ B = Y ∧
      closure A ∩ Y ⊆ A ∧ closure B ∩ Y ⊆ B ∧
      ∀ C ⊆ Y \ {p}, IsPreconnected C → C ⊆ A ∨ C ⊆ B := by
  rw [isPreconnected_iff_subset_of_disjoint_closed] at hcut
  push Not at hcut
  obtain ⟨U, V, hU, hV, hcov, hsep, h₁, h₂⟩ := hcut
  have hleft := closed_wing hc hp hU hV hcov hsep
  have hright := closed_wing hc hp hV hU (by rwa [union_comm]) (by rwa [inter_comm V U])
  refine ⟨Y ∩ insert p U, Y ∩ insert p V, inter_subset_left, inter_subset_left, hleft, hright,
    (Set.nontrivial_iff_exists_ne (s := Y ∩ insert p U) (x := p) ⟨hp, by simp⟩).mpr ?_,
    (Set.nontrivial_iff_exists_ne (s := Y ∩ insert p V) (x := p) ⟨hp, by simp⟩).mpr ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Set.subset_def, mem_inter_iff, mem_union, mem_sdiff, mem_singleton_iff,
      mem_insert_iff] at *
    grind
  · simp only [Set.subset_def, mem_inter_iff, mem_union, mem_sdiff, mem_singleton_iff,
      mem_insert_iff] at *
    grind
  · ext x
    simp only [Set.subset_def, mem_inter_iff, mem_union, mem_sdiff, mem_singleton_iff,
      mem_insert_iff, Set.eq_empty_iff_forall_notMem] at *
    grind
  · ext x
    simp only [Set.subset_def, mem_inter_iff, mem_union, mem_sdiff, mem_singleton_iff,
      mem_insert_iff] at *
    grind
  · exact fun x hx => ⟨hx.2, closure_minimal inter_subset_right
      (show IsClosed (insert p U) from isClosed_singleton.union hU) hx.1⟩
  · exact fun x hx => ⟨hx.2, closure_minimal inter_subset_right
      (show IsClosed (insert p V) from isClosed_singleton.union hV) hx.1⟩
  · intro C hC hpre
    have h := isPreconnected_iff_subset_of_disjoint_closed.mp hpre U V hU hV (hC.trans hcov)
      (Set.eq_empty_of_subset_empty (by
        rw [← hsep]
        exact inter_subset_inter hC Subset.rfl))
    exact h.imp (fun hsub x hx => ⟨(hC hx).1, Or.inr (hsub hx)⟩)
      (fun hsub x hx => ⟨(hC hx).1, Or.inr (hsub hx)⟩)

/-- In a biconnected space every cut point disperses the whole space. -/
theorem cut_disperses (hmeet : ∀ A ⊆ X, IsConnected A → A.Nontrivial →
      ∀ B ⊆ X, IsConnected B → B.Nontrivial → (A ∩ B).Nonempty)
    (hYX : Y ⊆ X) (hc : IsConnected Y) (hp : p ∈ Y) (hcut : ¬ IsPreconnected (Y \ {p})) :
    IsTotallyDisconnected (Y \ {p}) := by
  obtain ⟨U,V,hU,hV,hUc,hVc,hUn,hVn,hi,_,_,_,hs⟩ := split_cut hc hp hcut
  intro C hC hpre
  by_contra hns
  have hn := Set.not_subsingleton_iff.mp hns
  have h := hmeet C ((hC.trans sdiff_subset).trans hYX) ⟨hn.nonempty, hpre⟩ hn
  rcases hs C hC hpre with hu | hv
  · obtain ⟨x,hx,hv⟩ := h V (hV.trans hYX) hVc hVn
    exact (hC hx).2 (hi ▸ (show x ∈ U ∩ V from ⟨hu hx, hv⟩))
  · obtain ⟨x,hx,hu⟩ := h U (hU.trans hYX) hUc hUn
    exact (hC hx).2 (hi ▸ (show x ∈ U ∩ V from ⟨hu, hv hx⟩))

/-- A dispersed nondegenerate connected set can always be divided into
two nondegenerate connected sets meeting only at its distinguished point. -/
theorem fork_at_dispersion (hc : IsConnected Y) (hn : Y.Nontrivial)
    (hd : IsTotallyDisconnected (Y \ {p})) :
    ∃ U V : Set α, U ⊆ Y ∧ V ⊆ Y ∧ IsConnected U ∧ IsConnected V ∧
      U.Nontrivial ∧ V.Nontrivial ∧ U ∩ V = {p} ∧ U ∪ V = Y ∧
      closure U ∩ Y ⊆ U ∧ closure V ∩ Y ⊆ V := by
  have hp : p ∈ Y := by
    by_contra h
    rw [sdiff_singleton_eq_self h] at hd
    exact hn.not_subsingleton (hd _ Subset.rfl hc.isPreconnected)
  have hnc := ((infinite_connected hc hn).sdiff (Set.finite_singleton p)).nontrivial
  have hcut : ¬ IsPreconnected (Y \ {p}) := fun h => hnc.not_subsingleton (hd _ Subset.rfl h)
  obtain ⟨U,V,hU,hV,hUc,hVc,hUn,hVn,hi,hu,hcl,hcr,_⟩ := split_cut hc hp hcut
  exact ⟨U,V,hU,hV,hUc,hVc,hUn,hVn,hi,hu,hcl,hcr⟩

/-- Uniqueness of the dispersion point, valid in every connected T1 subspace. -/
theorem unique_dispersion (hc : IsConnected Y) (hn : Y.Nontrivial)
    (hd : IsTotallyDisconnected (Y \ {p})) {q : α} (he : IsTotallyDisconnected (Y \ {q})) :
    q = p := by
  obtain ⟨U,V,hU,hV,hUc,hVc,hUn,hVn,hi,_⟩ := fork_at_dispersion hc hn hd
  have mem : ∀ S ⊆ Y, IsConnected S → S.Nontrivial → q ∈ S := by
    intro S hs hsc hsn
    by_contra h
    exact hsn.not_subsingleton (he S (fun x hx => ⟨hs hx, by
      rintro rfl; exact h hx⟩) hsc.isPreconnected)
  exact Set.mem_singleton_iff.mp (hi ▸ (show q ∈ U ∩ V from
    ⟨mem U hU hUc hUn, mem V hV hVc hVn⟩))

/-- Countably many nondegenerate connected wings all meeting at the same
point. Off that point each is relatively clopen in the original space. -/
theorem countable_wings (hc : IsConnected Y) (hn : Y.Nontrivial)
    (hp : p ∈ Y) (hd : IsTotallyDisconnected (Y \ {p})) :
    ∃ F : ℕ → Set α, (∀ i, F i ⊆ Y ∧ IsConnected (F i) ∧ (F i).Nontrivial ∧
      p ∈ F i ∧ closure (F i) ∩ Y ⊆ F i ∧ closure (Y \ F i) ∩ F i ⊆ {p}) ∧
      Pairwise (fun i j => F i ∩ F j = {p}) := by
  classical
  let T := {Z : Set α // Z ⊆ Y ∧ IsConnected Z ∧ Z.Nontrivial ∧
      p ∈ Z ∧ closure Z ∩ Y ⊆ Z ∧ closure (Y \ Z) ∩ Z ⊆ {p}}
  let root : T := ⟨Y, Subset.rfl, hc, hn, hp, inter_subset_right, by simp⟩
  have split : ∀ Z : T, ∃ L R : T, L.val ⊆ Z.val ∧ R.val ⊆ Z.val ∧ L.val ∩ R.val = {p} := by
    intro Z
    obtain ⟨hz,hzc,hzn,_,hcl,hop⟩ := Z.property
    have hzdisp : IsTotallyDisconnected (Z.val \ {p}) := fun K hK =>
      hd K (hK.trans (sdiff_subset_sdiff_left hz))
    obtain ⟨A,B,ha,hb,hac,hbc,han,hbn,hi,hu,hca,hcb⟩ := fork_at_dispersion hzc hzn hzdisp
    have hpair : p ∈ A ∩ B := by rw [hi]; simp
    have hl := inherit_wing hcl hop ha hca hcb hi hu
    have hr := inherit_wing hcl hop hb hcb hca (by rwa [inter_comm]) (by rwa [union_comm])
    exact ⟨⟨A, ha.trans hz, hac, han, hpair.1, hl⟩,
      ⟨B, hb.trans hz, hbc, hbn, hpair.2, hr⟩, ha, hb, hi⟩
  choose L R hs using split
  let tail : ℕ → T := fun i => R^[i] root
  have step (i : ℕ) : tail (i+1) = R (tail i) := Function.iterate_succ_apply' _ _ _
  have hmono : Antitone (fun i => (tail i).val) := antitone_nat_of_succ_le (fun i => by
    simp only [step]
    exact (hs (tail i)).2.1)
  let F : ℕ → Set α := fun i => (L (tail i)).val
  have hpF (i : ℕ) : p ∈ F i := (L (tail i)).property.2.2.2.1
  have ordered : ∀ i j, i < j → F i ∩ F j = {p} := by
    intro i j hij
    have hsub : F j ⊆ (R (tail i)).val := by
      rw [← step]
      exact ((hs (tail j)).1).trans (hmono hij)
    apply Subset.antisymm
    · exact (inter_subset_inter Subset.rfl hsub).trans (hs (tail i)).2.2.subset
    · exact singleton_subset_iff.mpr ⟨hpF i, hpF j⟩
  refine ⟨F,fun i => (L (tail i)).property, ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact ordered i j h
  · rw [inter_comm]; exact ordered j i h

end Wings

section Supports
variable {α : Type*} [TopologicalSpace α] [T3Space α] {X Y A B S K D : Set α}

/-- If restoring x still leaves a separation, restore a whole neighborhood of
x.  This produces a smaller compact support for the remaining deletions. -/
theorem shrink_support (hs : IsCompact S) {x : α} (hx : x ∈ Y)
    (hbad : ¬ IsPreconnected (Y \ ((D ∩ S) \ {x}))) :
    ∃ T ⊆ S, IsCompact T ∧ x ∉ T ∧ ¬ IsPreconnected (Y \ (D ∩ T)) := by
  let Z := Y \ ((D ∩ S) \ {x})
  have hxZ : x ∈ Z := ⟨hx, fun h => h.2 rfl⟩
  have sep : ∃ U V : Set α, IsClosed U ∧ IsClosed V ∧ Z ⊆ U ∪ V ∧
      Z ∩ (U ∩ V) = ∅ ∧ x ∈ U ∧ ¬ Z ⊆ U := by
    change ¬ IsPreconnected Z at hbad
    rw [isPreconnected_iff_subset_of_disjoint_closed] at hbad
    push Not at hbad
    obtain ⟨U,V,hu,hv,hcov,hsep,h1,h2⟩ := hbad
    rcases hcov hxZ with h | h
    · exact ⟨U,V,hu,hv,hcov,hsep,h,h1⟩
    · exact ⟨V,U,hv,hu,by rwa [union_comm],by rwa [inter_comm V U],h,h2⟩
  obtain ⟨U,V,hu,hv,hcov,hsep,hxu,h1⟩ := sep
  have hnot : x ∉ V := fun hxv => Set.notMem_empty x
    (hsep ▸ (show x ∈ Z ∩ (U ∩ V) from ⟨hxZ,hxu,hxv⟩))
  obtain ⟨N,hxn,hclosed,havoid⟩ := exists_mem_nhds_isClosed_subset
    (hv.isOpen_compl.mem_nhds hnot)
  have hxN := mem_interior_iff_mem_nhds.mpr hxn
  refine ⟨S \ interior N, sdiff_subset, hs.diff isOpen_interior, fun h => h.2 hxN, ?_⟩
  let W := Y \ (D ∩ (S \ interior N))
  have sub : Z ⊆ W := by
    intro z hz
    exact ⟨hz.1, fun h => hz.2 ⟨⟨h.1,h.2.1⟩,fun he => h.2.2 (he ▸ hxN)⟩⟩
  have restore : ∀ z ∈ W, z ∈ Z ∨ z ∈ N := by
    intro z hz
    by_cases h : z ∈ interior N
    · exact Or.inr (interior_subset h)
    · exact Or.inl ⟨hz.1, fun h' => hz.2 ⟨h'.1.1,h'.1.2,h⟩⟩
  have cover : W ⊆ (U ∪ N) ∪ V := by
    intro z hz
    rcases restore z hz with hz' | hz'
    · rcases hcov hz' with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · exact Or.inl (Or.inr hz')
  have separate : W ∩ ((U ∪ N) ∩ V) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz,hun,hv'⟩
    have hn : z ∉ N := fun h => havoid h hv'
    have h : z ∈ Z ∩ (U ∩ V) := ⟨(restore z hz).resolve_right hn, hun.resolve_right hn, hv'⟩
    rw [hsep] at h
    exact h
  intro hpre
  obtain ⟨y,hy,hyu⟩ := Set.not_subset.mp h1
  have hyv := (hcov hy).resolve_left hyu
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre _ _ (hu.union hclosed) hv
      cover separate with h | h
  · exact havoid ((h (sub hy)).resolve_left hyu) hyv
  · exact hnot (h (sub hxZ))

/-- A deletion supported on a countable compact subset cannot disconnect Y
unless some single deletion disconnects an intermediate connected subspace.
The intermediate subspace contains everything left after the original deletion. -/
theorem compact_countable_deletion (hc : IsConnected Y)
    (hk : IsCompact K) (hcnt : K.Countable) (hky : K ⊆ Y) (hdk : D ⊆ K)
    (herase : ∀ Z ⊆ Y, Y \ D ⊆ Z → IsConnected Z → Z.Nontrivial →
      ∀ x ∈ D, IsPreconnected (Z \ {x})) :
    IsPreconnected (Y \ D) := by
  classical
  by_contra hbad
  let T := {S : Set α // S ⊆ K ∧ IsCompact S ∧ ¬ IsPreconnected (Y \ (D ∩ S))}
  let start : T := ⟨K, Subset.rfl, hk, by rwa [inter_eq_self_of_subset_left hdk]⟩
  have ne (S : T) : S.val.Nonempty := by
    by_contra h
    apply S.property.2.2
    rw [Set.not_nonempty_iff_eq_empty.mp h, inter_empty, sdiff_empty]
    exact hc.isPreconnected
  have skip : ∀ x : K, ∀ S : T, ∃ R : T, R.val ⊆ S.val ∧ x.val ∉ R.val := by
    intro x S
    have hx := hky x.property
    have restored : ¬ IsPreconnected (Y \ ((D ∩ S.val) \ {x.val})) := by
      intro h
      apply S.property.2.2
      by_cases hm : x.val ∈ D ∩ S.val
      · let Z := Y \ ((D ∩ S.val) \ {x.val})
        have hxZ : x.val ∈ Z := ⟨hx, fun hh => hh.2 rfl⟩
        have he : Z \ {x.val} = Y \ (D ∩ S.val) := by
          ext z
          simp only [Z,mem_sdiff,mem_singleton_iff,mem_inter_iff] at *
          grind
        have hn : Z.Nontrivial := by
          apply Set.not_subsingleton_iff.mp
          intro hsub
          apply S.property.2.2
          rw [← he]
          have hs : (Z \ {x.val}).Subsingleton := fun _ ha _ hb => hsub ha.1 hb.1
          exact hs.isPreconnected
        rw [← he]
        exact herase Z sdiff_subset (fun _ hy => ⟨hy.1,fun hh => hy.2 hh.1.1⟩)
          ⟨⟨x.val,hxZ⟩,h⟩ hn x.val hm.1
      · rwa [sdiff_singleton_eq_self hm] at h
    obtain ⟨R,hsub,hr,hxR,hbadR⟩ := shrink_support S.property.2.1 hx restored
    exact ⟨⟨R,hsub.trans S.property.1,hr,hbadR⟩,hsub,hxR⟩
  choose nextSet hnext using skip
  obtain ⟨f,hf⟩ := Set.Countable.exists_surjective (ne start) hcnt
  let seq : ℕ → T := Nat.rec start (fun n S => nextSet (f n) S)
  have step (n : ℕ) : (seq (n+1)).val ⊆ (seq n).val ∧ (f n).val ∉ (seq (n+1)).val :=
    hnext (f n) (seq n)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => (seq n).val) (fun n => (step n).1) (fun n => ne (seq n)) hk
    (fun n => (seq n).property.2.1.isClosed)
  have hxK : x ∈ K := mem_iInter.mp hx 0
  obtain ⟨n,hn⟩ := hf ⟨x,hxK⟩
  apply (step n).2
  rw [hn]
  exact mem_iInter.mp hx (n+1)

/-- Apply the compact support argument to the biconnected setting. -/
theorem robust_deletions {W : Set α} (hmeet : ∀ A ⊆ X, IsConnected A → A.Nontrivial →
      ∀ B ⊆ X, IsConnected B → B.Nontrivial → (A ∩ B).Nonempty)
    (hallow : ∀ C ⊆ X, IsConnected C → C.Nontrivial →
      ∀ x ∈ W, ¬ IsTotallyDisconnected (C \ {x}))
    (hlarge : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → ¬ Y.Countable) :
    ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial →
      ∀ K ⊆ Y, IsCompact K → K.Countable → ∀ D ⊆ K, D ⊆ W →
        IsConnected (Y \ D) ∧ (Y \ D).Nontrivial := by
  intro Y hy hc hn K hk hkc hkcnt D hd hw
  have hn' : (Y \ D).Nontrivial := by
    apply Set.not_subsingleton_iff.mp
    intro hs
    apply hlarge Y hy hc hn
    have hu := hs.countable.union (hkcnt.mono hd)
    rwa [sdiff_union_of_subset (hd.trans hk)] at hu
  refine ⟨⟨hn'.nonempty, compact_countable_deletion hc hkc hkcnt hk hd ?_⟩,hn'⟩
  intro Z hz _ hzc hzn x hx
  by_cases hm : x ∈ Z
  · by_contra hcut
    exact hallow _ (hz.trans hy) hzc hzn x (hw hx)
      (cut_disperses hmeet (hz.trans hy) hzc hm hcut)
  · rw [sdiff_singleton_eq_self hm]
    exact hzc.isPreconnected
end Supports

section Selection

/-- An infinite system of distinct representatives. No regularity of the
index cardinal is needed: well-order the indices by the initial ordinal. -/
theorem distinct_representatives {ι α : Type} (F : ι → Set α)
    (hF : ∀ i, #ι ≤ #(F i)) :
    ∃ g : ι → α, Function.Injective g ∧ ∀ i, g i ∈ F i := by
  classical
  obtain ⟨order, wf, htype⟩ := Cardinal.exists_ord_eq_type_lt ι
  have available : ∀ i : ι, ∀ f : Iio i → α, ∃ x ∈ F i, x ∉ range f := by
    intro i f
    apply Set.not_subset.mp
    intro h
    exact (Cardinal.mk_Iio_lt i htype).not_ge
      ((hF i).trans ((Cardinal.mk_le_mk_of_subset h).trans Cardinal.mk_range_le))
  let step (i : ι) (prev : ∀ j : ι, j < i → α) :=
    (available i (fun j => prev j.val j.property)).choose
  let g : ι → α := wellFounded_lt.fix (C := fun _ => α) step
  have spec (i : ι) : g i ∈ F i ∧ g i ∉ range (fun j : Iio i => g j.val) := by
    have he : g i = step i (fun j _ => g j) := WellFounded.fix_eq wellFounded_lt step i
    rw [he]
    exact (available i (fun j => g j.val)).choose_spec
  have ne (i j : ι) (h : i < j) : g i ≠ g j := fun he =>
    (spec j).2 ⟨⟨i,h⟩,he⟩
  refine ⟨g,?_,fun i => (spec i).1⟩
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (ne i j h he).elim
  · exact h
  · exact (ne j i h he.symm).elim

/-- Reserve one point of every Cantor image and independently select a
continuum of distinct points of K avoiding all those reservations. -/
theorem bernstein_in_large_set {α : Type} [TopologicalSpace α] {K : Set α}
    (hK : 𝔠 ≤ #K) (hmaps : #C((ℕ → Bool), α) ≤ 𝔠) :
    ∃ D ⊆ K, 𝔠 ≤ #D ∧
      ∀ f : (ℕ → Bool) → α, Continuous f → Function.Injective f → ¬ range f ⊆ D := by
  classical
  let I := C((ℕ → Bool), α) ⊕ (ℕ → Bool)
  have heq : #(ℕ → Bool) = 𝔠 := by simp [Cardinal.two_power_aleph0]
  have hi : #I ≤ 𝔠 := by
    dsimp [I]
    rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,heq]
    exact Cardinal.add_le_of_le Cardinal.aleph0_lt_continuum.le hmaps le_rfl
  let F : I → Set α := Sum.elim
    (fun f : C((ℕ → Bool), α) => if Function.Injective f then range f else K)
    (fun _ => K)
  have large : ∀ i : I, #I ≤ #(F i) := by
    rintro (f | s)
    · by_cases hf : Function.Injective f
      · change #I ≤ #↥(if Function.Injective f then range f else K)
        rw [if_pos hf,Cardinal.mk_range_eq f hf,heq]
        exact hi
      · change #I ≤ #↥(if Function.Injective f then range f else K)
        rw [if_neg hf]
        exact hi.trans hK
    · exact hi.trans hK
  obtain ⟨g,hg,hgF⟩ := distinct_representatives F large
  let points : (ℕ → Bool) → α := fun s => g (.inr s)
  refine ⟨range points,?_,?_,?_⟩
  · rintro _ ⟨s,rfl⟩
    exact hgF (.inr s)
  · have hpoints : Function.Injective points := fun _ _ h => Sum.inr.inj (hg h)
    exact (Cardinal.mk_range_eq points hpoints).trans heq |>.ge
  · intro f hc hfi hsub
    let u : C((ℕ → Bool), α) := ⟨f,hc⟩
    have hmem : g (.inl u) ∈ range f := by
      have h := hgF (.inl u)
      change g (.inl u) ∈ (if Function.Injective u then range u else K) at h
      rw [if_pos (show Function.Injective u from hfi)] at h
      exact h
    obtain ⟨s,he⟩ := hsub hmem
    cases hg he

theorem large_inter_allowed {α : Type} {D W : Set α}
    (h : 𝔠 ≤ #D) (hw : Wᶜ.Subsingleton) : 𝔠 ≤ #↥(D ∩ W) := by
  by_contra! hsmall
  have hcov : D ⊆ (D ∩ W) ∪ Wᶜ := by
    intro x hx
    by_cases hm : x ∈ W
    · exact Or.inl ⟨hx,hm⟩
    · exact Or.inr hm
  have hlt := Cardinal.add_lt_of_lt Cardinal.aleph0_lt_continuum.le hsmall
    (hw.countable.le_aleph0.trans_lt Cardinal.aleph0_lt_continuum)
  exact hlt.not_ge ((h.trans (Cardinal.mk_le_mk_of_subset hcov)).trans
    (Cardinal.mk_union_le _ _))

end Selection

section CompactParts
variable {α : Type} [TopologicalSpace α] [T3Space α] {X Y K : Set α}

/-- A compact relative neighborhood in a nondegenerate connected space
must contain a nondegenerate connected set. Otherwise it is profinite, and
a clopen neighborhood away from its boundary separates the original space. -/
theorem compact_neighborhood (hc : IsConnected Y) (hn : Y.Nontrivial)
    (hkc : IsCompact K) {x : α} (hx : x ∈ Y)
    (hx' : x ∉ closure (Y \ K)) : ∃ A ⊆ K, IsConnected A ∧ A.Nontrivial := by
  classical
  by_contra hnone
  have htd : IsTotallyDisconnected K := by
    intro A ha hpre
    by_contra hns
    have ha' := Set.not_subsingleton_iff.mp hns
    exact hnone ⟨A,ha,⟨ha'.nonempty,hpre⟩,ha'⟩
  have hxK : x ∈ K := by
    by_contra h
    exact hx' (subset_closure ⟨hx,h⟩)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hkc
  let : TotallyDisconnectedSpace K := totallyDisconnectedSpace_subtype_iff.mpr htd
  let z : K := ⟨x,hxK⟩
  obtain ⟨C,hC,hz,hsub⟩ := compact_exists_isClopen_in_isOpen (x := z)
    (isClosed_closure.isOpen_compl.preimage continuous_subtype_val)
    (show z.val ∉ closure (Y \ K) from hx')
  let A : Set α := Subtype.val '' C
  let B : Set α := Subtype.val '' Cᶜ ∪ closure (Y \ K)
  have ha : IsClosed A := (hC.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hb : IsClosed B := (hC.compl.isClosed.isCompact.image continuous_subtype_val).isClosed.union
    isClosed_closure
  have cover : Y ⊆ A ∪ B := by
    intro y hy
    by_cases h : y ∈ K
    · by_cases hm : (⟨y,h⟩ : K) ∈ C
      · exact Or.inl ⟨⟨y,h⟩,hm,rfl⟩
      · exact Or.inr (Or.inl ⟨⟨y,h⟩,hm,rfl⟩)
    · exact Or.inr (Or.inr (subset_closure ⟨hy,h⟩))
  have disj : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,ha',rfl⟩ (⟨b,hb',he⟩ | h)
    · exact hb' (Subtype.ext he ▸ ha')
    · exact hsub ha' h
  have sep : Y ∩ (A ∩ B) = ∅ := by rw [Set.disjoint_iff_inter_eq_empty.mp disj, inter_empty]
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hc.isPreconnected _ _ ha hb cover sep with
    h | h
  · apply hn.not_subsingleton
    apply htd Y _ hc.isPreconnected
    intro y hy
    obtain ⟨w,_,rfl⟩ := h hy
    exact w.property
  · exact Set.disjoint_left.mp disj (show x ∈ A from ⟨z,hz,rfl⟩) (h hx)

/-- Every compact part is relatively nowhere dense. Two small disjoint
compact neighborhoods would give forbidden disjoint connected subsets. -/
theorem dense_away_from_compact (hmeet : ∀ A ⊆ X, IsConnected A → A.Nontrivial →
      ∀ B ⊆ X, IsConnected B → B.Nontrivial → (A ∩ B).Nonempty)
    (hy : Y ⊆ X) (hc : IsConnected Y) (hn : Y.Nontrivial)
    (hK : K ⊆ Y) (hkc : IsCompact K) : Y ⊆ closure (Y \ K) := by
  by_contra h
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp h
  have many : (Y \ closure (Y \ K)).Nontrivial := by
    by_contra hh
    have hs : (Y \ closure (Y \ K)).Subsingleton := not_not.mp (mt Set.not_subsingleton_iff.mp hh)
    have cover : Y ⊆ {x} ∪ closure (Y \ K) := by
      intro y hy'
      by_cases hm : y ∈ closure (Y \ K)
      · exact Or.inr hm
      · exact Or.inl (hs ⟨hy',hm⟩ ⟨hx,hx'⟩)
    have sep : Y ∩ ({x} ∩ closure (Y \ K)) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨_,rfl,hxcl⟩
      exact hx' hxcl
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hc.isPreconnected _ _
        isClosed_singleton isClosed_closure cover sep with hs' | hs'
    · exact hn.not_subsingleton (fun _ ha _ hb => (Set.mem_singleton_iff.mp (hs' ha)).trans
        (Set.mem_singleton_iff.mp (hs' hb)).symm)
    · exact hx' (hs' hx)
  have localPiece : ∀ z ∈ Y \ closure (Y \ K), ∀ U : Set α, IsOpen U → z ∈ U →
      ∃ A ⊆ K, A ⊆ U ∧ IsConnected A ∧ A.Nontrivial := by
    intro z hz U hu hzu
    obtain ⟨N,hzn,hclosed,hsub⟩ := exists_mem_nhds_isClosed_subset (hu.mem_nhds hzu)
    have havoid : z ∉ closure (Y \ (K ∩ N)) := by
      have hss : Y \ (K ∩ N) ⊆ (Y \ K) ∪ (interior N)ᶜ := by
        intro y hy'
        by_cases hm : y ∈ K
        · exact Or.inr (fun h' => hy'.2 ⟨hm,interior_subset h'⟩)
        · exact Or.inl ⟨hy'.1,hm⟩
      intro hz'
      have hcl := closure_mono hss hz'
      rw [closure_union,isOpen_interior.isClosed_compl.closure_eq] at hcl
      exact (hcl.resolve_left hz.2) (mem_interior_iff_mem_nhds.mpr hzn)
    obtain ⟨A,ha,hac,han⟩ := compact_neighborhood hc hn (hkc.inter_right hclosed) hz.1 havoid
    exact ⟨A, ha.trans inter_subset_left, (ha.trans inter_subset_right).trans hsub, hac, han⟩
  obtain ⟨y,hy',hne⟩ := many.exists_ne x
  obtain ⟨U,V,hu,hv,hyu,hxv,hd⟩ := t2_separation hne
  obtain ⟨A,ha,hau,hac,han⟩ := localPiece y hy' U hu hyu
  obtain ⟨B,hb,hbv,hbc,hbn⟩ := localPiece x ⟨hx,hx'⟩ V hv hxv
  obtain ⟨z,hza,hzb⟩ := hmeet A ((ha.trans hK).trans hy) hac han
    B ((hb.trans hK).trans hy) hbc hbn
  exact Set.disjoint_left.mp hd (hau hza) (hbv hzb)

/-- A dense complement detects separation by a closed overlap. When the
deleted set lies in a compact set, that overlap is compact too. -/
theorem remove_cantor_free [PolishSpace α] {D W : Set α}
    (hK : K ⊆ Y) (hkc : IsCompact K) (hd : D ⊆ K) (hw : D ⊆ W)
    (hdense : Y ⊆ closure (Y \ D))
    (hfree : ∀ f : (ℕ → Bool) → α, Continuous f → Function.Injective f → ¬ range f ⊆ D)
    (hdel : ∀ F ⊆ Y, IsCompact F → F.Countable → F ⊆ W → IsConnected (Y \ F)) :
    IsPreconnected (Y \ D) := by
  apply isPreconnected_iff_subset_of_disjoint_closed.mpr
  intro U V hu hv hcov hsep
  let F := K ∩ (U ∩ V)
  have hall : Y ⊆ U ∪ V := hdense.trans (closure_minimal hcov (hu.union hv))
  have hd' : ∀ x ∈ Y, x ∈ U ∩ V → x ∈ D := by
    intro x hx huv
    by_contra h
    have hx' : x ∈ (Y \ D) ∩ (U ∩ V) := ⟨⟨hx,h⟩,huv⟩
    rw [hsep] at hx'
    exact hx'
  have hf : F ⊆ D := fun x hx => hd' x (hK hx.1) hx.2
  have hfc : IsCompact F := hkc.inter_right (hu.inter hv)
  have hcount : F.Countable := by
    by_contra h
    obtain ⟨f,hf',hc,hi⟩ := hfc.isClosed.exists_nat_bool_injection_of_not_countable h
    exact hfree f hc hi (hf'.trans hf)
  have hconn := hdel F ((hf.trans hd).trans hK) hfc hcount (hf.trans hw)
  have hsep' : (Y \ F) ∩ (U ∩ V) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,huv⟩
    exact hx.2 ⟨hd (hd' x hx.1 huv),huv⟩
  have hs : Y \ D ⊆ Y \ F := sdiff_subset_sdiff_right hf
  exact (isPreconnected_iff_subset_of_disjoint_closed.mp hconn.isPreconnected
    U V hu hv (sdiff_subset.trans hall) hsep').imp hs.trans hs.trans

/-- If one point at most is protected, no compact uncountable subset can
exist. Take a large Cantor-free selection, erase it, then freely add back
arbitrary subsets of it. There would be too many connected supersets. -/
theorem countable_compacts [PolishSpace α] {W : Set α}
    (hmeet : ∀ A ⊆ X, IsConnected A → A.Nontrivial →
      ∀ B ⊆ X, IsConnected B → B.Nontrivial → (A ∩ B).Nonempty)
    (hc : IsConnected X) (hn : X.Nontrivial)
    (hlim : ∀ C ⊆ X, IsConnected C → C.Nontrivial →
      ¬ 𝔠 ≤ #↥((closure C ∩ X) \ C))
    (hmaps : #C((ℕ → Bool), α) ≤ 𝔠) (hw : Wᶜ.Subsingleton)
    (hdel : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial →
      ∀ K ⊆ Y, IsCompact K → K.Countable → ∀ D ⊆ K, D ⊆ W →
        IsConnected (Y \ D) ∧ (Y \ D).Nontrivial) :
    ∀ K ⊆ X, IsCompact K → K.Countable := by
  intro K hk hkc
  by_contra hbad
  obtain ⟨f,hf,hfc,hfi⟩ := hkc.isClosed.exists_nat_bool_injection_of_not_countable hbad
  have hlarge : 𝔠 ≤ #K := by
    calc
      𝔠 = #(ℕ → Bool) := by simp [Cardinal.two_power_aleph0]
      _ = #(range f) := (Cardinal.mk_range_eq f hfi).symm
      _ ≤ #K := Cardinal.mk_le_mk_of_subset hf
  obtain ⟨D,hd,hbig,hfree⟩ := bernstein_in_large_set hlarge hmaps
  let A := D ∩ W
  have ha : A ⊆ K := inter_subset_left.trans hd
  have hdense : X ⊆ closure (X \ A) :=
    (dense_away_from_compact hmeet Subset.rfl hc hn hk hkc).trans
      (closure_mono (sdiff_subset_sdiff_right ha))
  have hpre := remove_cantor_free hk hkc ha (show A ⊆ W from inter_subset_right) hdense
    (fun g hg hi hs => hfree g hg hi (hs.trans inter_subset_left))
    (fun F hs hfc' hcnt hf' => (hdel X Subset.rfl hc hn F hs hfc' hcnt F Subset.rfl hf').1)
  have hnt : (X \ A).Nontrivial := by
    apply Set.not_subsingleton_iff.mp
    intro hs
    exact hn.not_subsingleton (fun _ hx _ hy => hs.closure (hdense hx) (hdense hy))
  apply hlim _ sdiff_subset ⟨hnt.nonempty,hpre⟩ hnt
  apply (large_inter_allowed hbig hw).trans
  apply Cardinal.mk_le_mk_of_subset
  exact fun x hx => ⟨⟨hdense (hk (ha hx)),hk (ha hx)⟩,fun h => h.2 hx⟩

end CompactParts

/-- A countable union of relatively closed connected wings, meeting only
at the dispersion point. Every nonempty subunion is a copy of the whole. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) // Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} ≤ 𝔠 →
    (∀ K ⊆ X, IsCompact K → K.Countable) →
    ∀ p ∈ X, IsTotallyDisconnected (X \ {p}) →
    (∃ F : ℕ → Set (EuclideanSpace ℝ (Fin n)), (⋃ i, F i) = X ∧
      (∀ i, F i ⊆ X ∧ IsConnected (F i) ∧ (F i).Nontrivial ∧ p ∈ F i ∧
        closure (F i) ∩ X ⊆ F i ∧ closure (X \ F i) ∩ F i ⊆ {p}) ∧
      Pairwise (fun i j => F i ∩ F j = {p}) ∧
      ∀ I : Set ℕ, I.Nonempty → Nonempty (↥(⋃ i ∈ I, F i) ≃ₜ X)) →
    (∀ Y ⊆ X, IsConnected Y → Y.Nontrivial →
      ∀ K ⊆ Y, IsCompact K → ∀ D ⊆ K, p ∉ D →
        IsConnected (Y \ D) ∧ Nonempty (↥(Y \ D) ≃ₜ Y)) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

/-- Each connected pair meets outside every compact part of the first,
and compactly supported deletions preserve the type of every connected part. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) // Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} ≤ 𝔠 →
    (∀ K ⊆ X, IsCompact K → K.Countable) →
    (∀ A ⊆ X, IsConnected A → A.Nontrivial →
      ∀ B ⊆ X, IsConnected B → B.Nontrivial →
        ∀ K ⊆ A, IsCompact K → ∃ x ∈ A ∩ B, x ∉ K) →
    (∀ Y ⊆ X, IsConnected Y → Y.Nontrivial →
      ∀ K ⊆ Y, IsCompact K → ∀ D ⊆ K,
        IsConnected (Y \ D) ∧ Nonempty (↥(Y \ D) ≃ₜ Y)) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

-- The parent reduction supplies the counting lemmas used in this section.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos910.erdos_910.parts.i.R1.H2.R2.lean#L18-L108 (via LTS Wiki)
open OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R2

section Euclidean
variable {n : ℕ} {X Z : Set (EuclideanSpace ℝ (Fin n))}

theorem restrict_count (h : Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) // Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} ≤ 𝔠)
    (hz : Z ⊆ X) :
    Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) // Y ⊆ Z ∧ IsConnected Y ∧ Y.Nontrivial} ≤ 𝔠 := by
  let f : {Y : Set (EuclideanSpace ℝ (Fin n)) // Y ⊆ Z ∧ IsConnected Y ∧ Y.Nontrivial} →
      {Y : Set (EuclideanSpace ℝ (Fin n)) // Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} :=
    fun Y => ⟨Y.val, Y.property.1.trans hz, Y.property.2⟩
  have hi : Function.Injective f := by
    intro A B he
    have hval : (f A).val = (f B).val := congrArg Subtype.val he
    exact Subtype.ext hval
  exact (Cardinal.mk_le_of_injective hi).trans h

/-- Collect the consequences for an arbitrary subspace with at most one
point excluded from the hereditary single-point deletion hypothesis. -/
theorem compact_consequences {W : Set (EuclideanSpace ℝ (Fin n))}
    (hc : IsConnected X) (hn : X.Nontrivial)
    (hsmall : Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) // Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} ≤ 𝔠)
    (hmeet : ∀ A ⊆ X, IsConnected A → A.Nontrivial →
      ∀ B ⊆ X, IsConnected B → B.Nontrivial → (A ∩ B).Nonempty)
    (hw : Wᶜ.Subsingleton)
    (hallow : ∀ C ⊆ X, IsConnected C → C.Nontrivial →
      ∀ x ∈ W, ¬ IsTotallyDisconnected (C \ {x}))
    (hequiv : ∀ A ⊆ X, IsConnected A → A.Nontrivial →
      ∀ B ⊆ X, IsConnected B → B.Nontrivial → Nonempty (A ≃ₜ B)) :
    (∀ K ⊆ X, IsCompact K → K.Countable) ∧
    (∀ Y ⊆ X, IsConnected Y → Y.Nontrivial →
      ∀ K ⊆ Y, IsCompact K → ∀ D ⊆ K, D ⊆ W →
        IsConnected (Y \ D) ∧ Nonempty (↥(Y \ D) ≃ₜ Y)) ∧
    (∀ A ⊆ X, IsConnected A → A.Nontrivial →
      ∀ B ⊆ X, IsConnected B → B.Nontrivial →
        ∀ K ⊆ A, IsCompact K → K ⊆ W → ∃ x ∈ A ∩ B, x ∉ K) := by
  have hlarge : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → ¬ Y.Countable := by
    intro Y _ hy hnt hcnt
    exact Cardinal.aleph0_lt_continuum.not_ge ((continuum_le_mk_connected hy hnt).trans
      hcnt.le_aleph0)
  have hlim : ∀ C ⊆ X, IsConnected C → C.Nontrivial →
      ¬ 𝔠 ≤ #↥((closure C ∩ X) \ C) := by
    intro C hsub hcc hcn hh
    exact (Cardinal.cantor 𝔠).not_ge
      ((connected_intermediate_cardinality hsub hcc hcn hh).trans hsmall)
  have hdel := robust_deletions hmeet hallow hlarge
  have hmaps : #C((ℕ → Bool), EuclideanSpace ℝ (Fin n)) ≤ 𝔠 :=
    count_continuous_maps (euclidean_card_le_continuum n)
  have hcount := countable_compacts hmeet hc hn hlim hmaps hw hdel
  refine ⟨hcount,?_,?_⟩
  · intro Y hy hyc hyn K hk hkc D hd hdw
    obtain ⟨hconn,hnt⟩ := hdel Y hy hyc hyn K hk hkc (hcount K (hk.trans hy) hkc) D hd hdw
    exact ⟨hconn,hequiv _ (sdiff_subset.trans hy) hconn hnt Y hy hyc hyn⟩
  · intro A ha hac han B hb hbc hbn K hk hkc hkw
    exact unavoidable_intersection hmeet hdel ha hac han hb hbc hbn hk hkc
      (hcount K (hk.trans ha) hkc) hkw

end Euclidean

theorem main : H1 → H2 → OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R2.H1 := by
  classical
  intro h1 h2 n X hc hn _hseg hsmall hnodisjoint
  by_contra hnone
  have copy : ∀ A ⊆ X, IsConnected A → A.Nontrivial → Nonempty (A ≃ₜ X) := by
    intro A ha hac han
    by_contra h
    exact hnone ⟨A,ha,hac,han,h⟩
  have equivalent : ∀ A ⊆ X, IsConnected A → A.Nontrivial →
      ∀ B ⊆ X, IsConnected B → B.Nontrivial → Nonempty (A ≃ₜ B) := by
    intro A ha hac han B hb hbc hbn
    obtain ⟨f⟩ := copy A ha hac han
    obtain ⟨g⟩ := copy B hb hbc hbn
    exact ⟨f.trans g.symm⟩
  have meet : ∀ A ⊆ X, IsConnected A → A.Nontrivial →
      ∀ B ⊆ X, IsConnected B → B.Nontrivial → (A ∩ B).Nonempty := by
    intro A ha hac han B hb hbc hbn
    by_contra h
    exact hnodisjoint ⟨A,ha,hac,han,B,hb,hbc,hbn,
      Set.disjoint_left.mpr (fun _ hA hB => h ⟨_,hA,hB⟩)⟩
  by_cases dispersed : ∃ Z ⊆ X, IsConnected Z ∧ Z.Nontrivial ∧
      ∃ p, IsTotallyDisconnected (Z \ {p})
  · obtain ⟨Z,hz,hzc,hzn,p,hd⟩ := dispersed
    have hp : p ∈ Z := by
      by_contra h
      rw [sdiff_singleton_eq_self h] at hd
      exact hzn.not_subsingleton (hd _ Subset.rfl hzc.isPreconnected)
    obtain ⟨F,hf,hpair⟩ := countable_wings hzc hzn hp hd
    let S := ⋃ i, F i
    have hsz : S ⊆ Z := iUnion_subset (fun i => (hf i).1)
    have hsx := hsz.trans hz
    have hps : p ∈ S := mem_iUnion.mpr ⟨0,(hf 0).2.2.2.1⟩
    have unions := fun {I : Set ℕ} (hi : I.Nonempty) =>
      union_of_wings (F := F) (fun i => (hf i).2.1) (fun i => (hf i).2.2.1)
        (fun i => (hf i).2.2.2.1) hi
    have hs : IsConnected S ∧ S.Nontrivial := by
      simpa [S] using unions (Set.univ_nonempty : (univ : Set ℕ).Nonempty)
    have hdS : IsTotallyDisconnected (S \ {p}) := fun A ha =>
      hd A (ha.trans (sdiff_subset_sdiff_left hsz))
    have hsCount := restrict_count hsmall hsx
    have hallow : ∀ C ⊆ S, IsConnected C → C.Nontrivial →
        ∀ x ∈ ({p}ᶜ : Set (EuclideanSpace ℝ (Fin n))), ¬ IsTotallyDisconnected (C \ {x}) := by
      intro C hC hcc hcn x hx hdx
      have hdp : IsTotallyDisconnected (C \ {p}) := fun A ha =>
        hdS A (ha.trans (sdiff_subset_sdiff_left hC))
      exact hx (unique_dispersion hcc hcn hdp hdx)
    obtain ⟨hct,hdel,_⟩ := compact_consequences hs.1 hs.2 hsCount
      (fun A ha hac han B hb => meet A (ha.trans hsx) hac han B (hb.trans hsx))
      (W := {p}ᶜ) (by simp) hallow
      (fun A ha hac han B hb => equivalent A (ha.trans hsx) hac han B (hb.trans hsx))
    have hfamily : ∃ F : ℕ → Set (EuclideanSpace ℝ (Fin n)), (⋃ i, F i) = S ∧
      (∀ i, F i ⊆ S ∧ IsConnected (F i) ∧ (F i).Nontrivial ∧ p ∈ F i ∧
        closure (F i) ∩ S ⊆ F i ∧ closure (S \ F i) ∩ F i ⊆ {p}) ∧
      Pairwise (fun i j => F i ∩ F j = {p}) ∧
      ∀ I : Set ℕ, I.Nonempty → Nonempty (↥(⋃ i ∈ I, F i) ≃ₜ S) := by
      refine ⟨F,rfl,?_,hpair,?_⟩
      · intro i
        obtain ⟨_,hfc,hfn,hfp,hcl,hop⟩ := hf i
        exact ⟨subset_iUnion F i,hfc,hfn,hfp,(inter_subset_inter Subset.rfl hsz).trans hcl,
          (inter_subset_inter (closure_mono (sdiff_subset_sdiff_left hsz)) Subset.rfl).trans hop⟩
      · intro I hi
        have hu := unions hi
        exact equivalent _ (iUnion₂_subset (fun i _ => (hf i).1.trans hz)) hu.1 hu.2
          S hsx hs.1 hs.2
    have wit := h1 n S hs.1 hs.2 hsCount hct p hps hdS hfamily (by
      intro Y hy hyc hyn K hk hkc D hD hpd
      exact hdel Y hy hyc hyn K hk hkc D hD (fun x hx he => hpd ((Set.mem_singleton_iff.mp he) ▸ hx)))
    obtain ⟨Y,hy,hyc,hyn,hne⟩ := wit
    exact hne (equivalent Y (hy.trans hsx) hyc hyn S hsx hs.1 hs.2)
  · have hallow : ∀ C ⊆ X, IsConnected C → C.Nontrivial →
        ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin n))), ¬ IsTotallyDisconnected (C \ {x}) :=
      fun C hC hcc hcn x _ hd => dispersed ⟨C,hC,hcc,hcn,x,hd⟩
    obtain ⟨hct,hdel,hinter⟩ := compact_consequences hc hn hsmall meet
      (W := univ) (by simp) hallow equivalent
    exact hnone (h2 n X hc hn hsmall hct
      (fun A ha hac han B hb hbc hbn K hk hkc =>
        hinter A ha hac han B hb hbc hbn K hk hkc (subset_univ K))
      (fun Y hy hyc hyn K hk hkc D hD =>
        hdel Y hy hyc hyn K hk hkc D hD (subset_univ D)))

end OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R2_H1_R1
