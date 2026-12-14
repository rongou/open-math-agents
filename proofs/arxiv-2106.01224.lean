import OMAStatements.S_arxiv_2106_01224

open OMA.S_arxiv_2106_01224

namespace OMA.P_arxiv_2106_01224

lemma sUnion_inj {α : Type*} {S A B : Set (Set α)}
    (hS : Blocks S) (hA : A ⊆ S) (hB : B ⊆ S) (h : ⋃₀ A = ⋃₀ B) : A = B := by
  ext s
  constructor
  · intro hs
    obtain ⟨x, hx⟩ := hS.1 s (hA hs)
    have hxB : x ∈ ⋃₀ B := h ▸ ⟨s, hs, hx⟩
    obtain ⟨t, htB, hxt⟩ := hxB
    have hst : s = t := by
      by_contra hne
      exact Set.disjoint_left.mp (hS.2 s (hA hs) t (hB htB) hne) hx hxt
    exact hst ▸ htB
  · intro hs
    obtain ⟨x, hx⟩ := hS.1 s (hB hs)
    have hxA : x ∈ ⋃₀ A := h.symm ▸ ⟨s, hs, hx⟩
    obtain ⟨t, htA, hxt⟩ := hxA
    have hst : s = t := by
      by_contra hne
      exact Set.disjoint_left.mp (hS.2 s (hB hs) t (hA htA) hne) hx hxt
    exact hst ▸ htA

lemma sUnion_diff_blocks {α : Type*} {S B C : Set (Set α)}
    (hS : Blocks S) (hB : B ⊆ S) (hC : C ⊆ S) :
    ⋃₀ (B \ C) = (⋃₀ B) \ (⋃₀ C) := by
  ext x
  constructor
  · rintro ⟨s, ⟨hsB, hsC⟩, hxs⟩
    refine ⟨⟨s, hsB, hxs⟩, ?_⟩
    rintro ⟨t, htC, hxt⟩
    have hst : s = t := by
      by_contra hne
      exact Set.disjoint_left.mp (hS.2 s (hB hsB) t (hC htC) hne) hxs hxt
    exact hsC (hst ▸ htC)
  · rintro ⟨⟨s, hsB, hxs⟩, hxC⟩
    refine ⟨s, ⟨hsB, ?_⟩, hxs⟩
    intro hsC
    exact hxC ⟨s, hsC, hxs⟩

end OMA.P_arxiv_2106_01224

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_01224.main := by
  intro α
  refine ⟨?_, ?_, ?_⟩
  · intro S A B C hS hA hB hC
    refine ⟨?_, ?_, ?_⟩
    · rw [← Set.sUnion_union]
      exact ⟨OMA.P_arxiv_2106_01224.sUnion_inj hS hA (Set.union_subset hB hC),
        fun h => congrArg Set.sUnion h⟩
    · rw [← OMA.P_arxiv_2106_01224.sUnion_diff_blocks hS hB hC]
      exact ⟨OMA.P_arxiv_2106_01224.sUnion_inj hS hA (Set.diff_subset.trans hB),
        fun h => congrArg Set.sUnion h⟩
    · exact not_congr ⟨OMA.P_arxiv_2106_01224.sUnion_inj hS hA hB,
        fun h => congrArg Set.sUnion h⟩
  · intro s t
    ext u
    constructor
    · rintro ⟨hsub, hinter, a, b, rfl⟩
      have ha : a ∈ s ∨ a ∈ t := by
        obtain ⟨r, hr, har⟩ := hsub (by simp : a ∈ ({a, b} : Set α))
        rcases Set.mem_insert_iff.mp hr with rfl | hr
        · exact Or.inl har
        · rw [Set.mem_singleton_iff.mp hr] at har
          exact Or.inr har
      have hb : b ∈ s ∨ b ∈ t := by
        obtain ⟨r, hr, hbr⟩ := hsub (by simp : b ∈ ({a, b} : Set α))
        rcases Set.mem_insert_iff.mp hr with rfl | hr
        · exact Or.inl hbr
        · rw [Set.mem_singleton_iff.mp hr] at hbr
          exact Or.inr hbr
      have hs : a ∈ s ∨ b ∈ s := by
        obtain ⟨x, hx1, hx2⟩ := hinter s (by simp)
        rcases Set.mem_insert_iff.mp hx1 with rfl | hx1
        · exact Or.inl hx2
        · rw [Set.mem_singleton_iff.mp hx1] at hx2
          exact Or.inr hx2
      have ht : a ∈ t ∨ b ∈ t := by
        obtain ⟨x, hx1, hx2⟩ := hinter t (by simp)
        rcases Set.mem_insert_iff.mp hx1 with rfl | hx1
        · exact Or.inl hx2
        · rw [Set.mem_singleton_iff.mp hx1] at hx2
          exact Or.inr hx2
      by_cases has : a ∈ s
      · by_cases hbt : b ∈ t
        · exact ⟨a, has, b, hbt, rfl⟩
        · exact ⟨b, hb.resolve_right hbt, a, ht.resolve_right hbt, by ext x; simp [or_comm]⟩
      · exact ⟨b, hs.resolve_left has, a, ha.resolve_left has, by ext x; simp [or_comm]⟩
    · rintro ⟨a, has, b, hbt, rfl⟩
      refine ⟨?_, ?_, a, b, rfl⟩
      · intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact ⟨s, by simp, has⟩
        · rw [Set.mem_singleton_iff.mp hx]
          exact ⟨t, by simp, hbt⟩
      · intro r hr
        rcases Set.mem_insert_iff.mp hr with rfl | hr
        · exact ⟨a, by simp, has⟩
        · rw [Set.mem_singleton_iff.mp hr]
          exact ⟨b, by simp, hbt⟩
  · intro S T
    ext u
    constructor
    · rintro ⟨a, ⟨s, hsS, has⟩, b, ⟨t, htT, hbt⟩, rfl⟩
      exact ⟨UnorderedProduct s t, ⟨s, hsS, t, htT, rfl⟩, ⟨a, has, b, hbt, rfl⟩⟩
    · rintro ⟨v, ⟨s, hsS, t, htT, rfl⟩, ⟨a, has, b, hbt, rfl⟩⟩
      exact ⟨a, ⟨s, hsS, has⟩, b, ⟨t, htT, hbt⟩, rfl⟩
