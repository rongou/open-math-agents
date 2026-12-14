import OMAReductions.R_Erdos910_erdos_910_parts_i_R3
import Mathlib

/-! A continuum irreducible between two distinct points stays connected when one
of those points is removed. The punctured continuum is noncompact. -/

open Set

namespace OMA.Erdos910Compact

variable {A : Type*} [TopologicalSpace A] [T2Space A]

/-- A nonempty decreasing family of compact connected sets has preconnected intersection. -/
private theorem preconnected_iInter_of_directed [NormalSpace A]
    {ι : Type*} [Nonempty ι] {K : ι → Set A} (hdir : Directed (· ⊇ ·) K)
    (hcompact : ∀ i, IsCompact (K i)) (hconn : ∀ i, IsConnected (K i)) :
    IsPreconnected (⋂ i, K i) := by
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed
    (isClosed_iInter fun i => (hcompact i).isClosed)]
  intro S T hS hT hcover hdisj
  obtain ⟨U, V, hU, hV, hSU, hTV, hUV⟩ := normal_separation hS hT hdisj
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_isCompact hdir hcompact fun x hx =>
    (hU.union hV).mem_nhds (union_subset_union hSU hTV (hcover hx))
  rcases (hconn i).isPreconnected.subset_or_subset hU hV hUV hi with hiU | hiV
  · exact Or.inl (Disjoint.left_le_of_le_sup_right hcover
      (hUV.mono ((iInter_subset K i).trans hiU) hTV))
  · exact Or.inr (Disjoint.left_le_of_le_sup_left hcover
      (hUV.symm.mono ((iInter_subset K i).trans hiV) hSU))

/-- Any two points in a continuum lie in a subcontinuum minimal among those containing them. -/
private theorem exists_minimal_continuum [NormalSpace A] {X : Set A}
    (hX : IsConnected X) (hXc : IsCompact X) {a b : A} (ha : a ∈ X) (hb : b ∈ X) :
    ∃ K ⊆ X, Minimal (fun K : Set A => IsCompact K ∧ IsConnected K ∧ a ∈ K ∧ b ∈ K) K := by
  let family : Set (Set A) := {K | IsCompact K ∧ IsConnected K ∧ a ∈ K ∧ b ∈ K}
  apply zorn_superset_nonempty family _ X ⟨hXc, hX, ha, hb⟩
  intro chain hchain hlinear hne
  have : Nonempty chain := nonempty_subtype.mpr hne
  have hdir : Directed (· ⊇ ·) (fun K : chain => K.val) := by
    intro S T
    rcases hlinear.total S.property T.property with h | h
    · exact ⟨S, Subset.rfl, h⟩
    · exact ⟨T, h, Subset.rfl⟩
  have hc (K : chain) : IsCompact K.val := (hchain K.property).1
  have hconn (K : chain) : IsConnected K.val := (hchain K.property).2.1
  have ha' : a ∈ ⋂₀ chain := mem_sInter.mpr fun K hK => (hchain hK).2.2.1
  have hb' : b ∈ ⋂₀ chain := mem_sInter.mpr fun K hK => (hchain hK).2.2.2
  obtain ⟨K, hK⟩ := hne
  have hclosed : IsClosed (⋂₀ chain) := isClosed_sInter fun L hL => (hchain hL).1.isClosed
  refine ⟨⋂₀ chain, ⟨(hchain hK).1.of_isClosed_subset hclosed (sInter_subset_of_mem hK),
    ⟨⟨a, ha'⟩, ?_⟩, ha', hb'⟩, fun L hL => sInter_subset_of_mem hL⟩
  rw [sInter_eq_iInter]
  exact preconnected_iInter_of_directed hdir hc hconn

omit [T2Space A] in
/-- When two closed sets intersect at most at `b` and the first contains `b`,
collapsing the second set to `b` gives a continuous retraction onto the first. -/
private theorem isConnected_left_of_union {S T : Set A} {b : A}
    (hS : IsClosed S) (hT : IsClosed T) (hb : b ∈ S) (hST : S ∩ T ⊆ {b})
    (hconn : IsConnected (S ∪ T)) : IsConnected S := by
  classical
  let f := S.piecewise id (fun _ => b)
  have hfid : EqOn f id S := by
    intro x hx
    simp [f, hx]
  have hfconst : EqOn f (fun _ => b) T := by
    intro x hx
    by_cases hxS : x ∈ S
    · exact (hfid hxS).trans (mem_singleton_iff.mp (hST ⟨hxS, hx⟩))
    · simp [f, hxS]
  have hf : ContinuousOn f (S ∪ T) :=
    (continuous_id.continuousOn.congr hfid).union_of_isClosed
      (continuous_const.continuousOn.congr hfconst) hS hT
  have himage : f '' (S ∪ T) = S := by
    refine Subset.antisymm ?_ (fun x hx => ⟨x, Or.inl hx, hfid hx⟩)
    rintro _ ⟨x, hx | hx, rfl⟩
    · simpa only [hfid hx, id_eq] using hx
    · simpa only [hfconst hx] using hb
  rw [← himage]
  exact hconn.image f hf

/-- Deleting an endpoint of irreducibility leaves the continuum connected. -/
private theorem connected_puncture_of_minimal {K : Set A} {a b : A} (hab : a ≠ b)
    (hmin : Minimal (fun K : Set A => IsCompact K ∧ IsConnected K ∧ a ∈ K ∧ b ∈ K) K) :
    IsConnected (K \ {b}) := by
  obtain ⟨hKc, hKconn, ha, hb⟩ := hmin.prop
  have haY : a ∈ K \ {b} := ⟨ha, hab⟩
  refine ⟨⟨a, haY⟩, ?_⟩
  by_contra h
  rw [isPreconnected_iff_subset_of_disjoint_closed] at h
  push Not at h
  obtain ⟨U, V, hU, hV, hcover, hdisj, hnU, hnV⟩ := h
  wlog haU : a ∈ U generalizing U V
  · have haV : a ∈ V := (hcover haY).resolve_left haU
    exact this V U hV hU (union_comm U V ▸ hcover) (inter_comm U V ▸ hdisj) hnV hnU haV
  let S := insert b (K ∩ U)
  let T := insert b (K ∩ V)
  have hS : IsClosed S := isClosed_singleton.union (hKc.isClosed.inter hU)
  have hT : IsClosed T := isClosed_singleton.union (hKc.isClosed.inter hV)
  have hSK : S ⊆ K := insert_subset_iff.mpr ⟨hb, inter_subset_left⟩
  have hTK : T ⊆ K := insert_subset_iff.mpr ⟨hb, inter_subset_left⟩
  have hbS : b ∈ S := mem_insert _ _
  have hST : S ∩ T ⊆ {b} := by
    intro x hx
    by_contra hxb
    have hxU := (mem_insert_iff.mp hx.1).resolve_left hxb
    have hxV := (mem_insert_iff.mp hx.2).resolve_left hxb
    have hx' : x ∈ (K \ {b}) ∩ (U ∩ V) := ⟨⟨hxU.1, hxb⟩, hxU.2, hxV.2⟩
    rw [hdisj] at hx'
    exact hx'
  have hunion : S ∪ T = K := by
    refine Subset.antisymm (union_subset hSK hTK) ?_
    intro x hx
    by_cases hxb : x = b
    · subst x
      exact Or.inl hbS
    · rcases hcover (show x ∈ K \ {b} from ⟨hx, hxb⟩) with hxU | hxV
      · exact Or.inl (mem_insert_of_mem _ ⟨hx, hxU⟩)
      · exact Or.inr (mem_insert_of_mem _ ⟨hx, hxV⟩)
  have hSconn : IsConnected S := isConnected_left_of_union hS hT hbS hST (hunion ▸ hKconn)
  have heq : S = K := hmin.eq_of_le
    ⟨hKc.of_isClosed_subset hS hSK, hSconn, mem_insert_of_mem _ ⟨ha, haU⟩, hbS⟩ hSK
  apply hnU
  intro x hx
  have hxS : x ∈ S := heq.symm ▸ hx.1
  exact ((mem_insert_iff.mp hxS).resolve_left hx.2).2

private theorem not_isCompact_puncture {K : Set A} {a b : A}
    (hc : IsConnected K) (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b) :
    ¬ IsCompact (K \ {b}) := by
  intro hcompact
  have hcover : K ⊆ (K \ {b}) ∪ {b} :=
    (sdiff_union_of_subset (singleton_subset_iff.mpr hb)).ge
  rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hc.isPreconnected)
      _ _ hcompact.isClosed isClosed_singleton hcover (by simp) with h | h
  · exact (h hb).2 (mem_singleton b)
  · exact hab (mem_singleton_iff.mp (h ha))

end OMA.Erdos910Compact

open OMA.Erdos910Compact in
theorem OMA.solution : OMA.R_Erdos910_erdos_910_parts_i_R3.H1 := by
  intro n X hX hXn hXc
  obtain ⟨a, ha, b, hb, hab⟩ := hXn
  obtain ⟨K, hKX, hmin⟩ := exists_minimal_continuum hX hXc ha hb
  obtain ⟨_, hK, haK, hbK⟩ := hmin.prop
  have hnc := not_isCompact_puncture hK haK hbK hab
  refine ⟨K \ {b}, sdiff_subset.trans hKX, connected_puncture_of_minimal hab hmin, ?_, ?_⟩
  · exact Set.not_subsingleton_iff.mp fun h => hnc h.isCompact
  · rintro ⟨e⟩
    have : CompactSpace X := isCompact_iff_compactSpace.mp hXc
    exact hnc (isCompact_iff_compactSpace.mpr e.symm.compactSpace)
