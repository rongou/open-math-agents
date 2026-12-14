import OMAStatements.S_mo_447093
import Mathlib

namespace OMA.S_mo_447093

/-- The top function on reversed addresses: the longest suffix of the reversed address whose
tail (reversed back) is a cut node, or the empty list. -/
def topR (C : Finset (List Bool)) : List Bool → List Bool
  | [] => []
  | b :: r => if r.reverse ∈ C then b :: r else topR C r

/-- The top of the block of `u` when the edges below the nodes of `C` are cut. -/
def top (C : Finset (List Bool)) (u : List Bool) : List Bool := (topR C u.reverse).reverse

lemma top_nil (C : Finset (List Bool)) : top C [] = [] := by simp [top, topR]

lemma top_snoc (C : Finset (List Bool)) (v : List Bool) (b : Bool) :
    top C (v ++ [b]) = if v ∈ C then v ++ [b] else top C v := by
  by_cases h : v ∈ C <;> simp [top, topR, h]

lemma top_prefix (C : Finset (List Bool)) (u : List Bool) : top C u <+: u := by
  induction u using List.reverseRecOn with
  | nil => simp [top_nil]
  | append_singleton v b ih =>
    rw [top_snoc]
    split_ifs
    · exact List.prefix_refl _
    · exact ih.trans (List.prefix_append _ _)

lemma top_top (C : Finset (List Bool)) (u : List Bool) : top C (top C u) = top C u := by
  induction u using List.reverseRecOn with
  | nil => simp [top_nil]
  | append_singleton v b ih =>
    rw [top_snoc]
    split_ifs with h
    · rw [top_snoc, if_pos h]
    · exact ih

lemma nil_mem_nodes (T : FBT) : [] ∈ T.nodes := by
  cases T <;> simp [FBT.nodes]

lemma mem_nodes_false (l r : FBT) (v : List Bool) :
    false :: v ∈ (FBT.node l r).nodes ↔ v ∈ l.nodes := by
  simp [FBT.nodes]

lemma mem_nodes_true (l r : FBT) (v : List Bool) :
    true :: v ∈ (FBT.node l r).nodes ↔ v ∈ r.nodes := by
  simp [FBT.nodes]

lemma nodes_snoc (T : FBT) :
    ∀ (v : List Bool) (b : Bool), v ++ [b] ∈ T.nodes → v ∈ T.nodes := by
  induction T with
  | leaf => intro v b h; simp [FBT.nodes] at h
  | node l r ihl ihr =>
    intro v b h
    cases v with
    | nil => exact nil_mem_nodes _
    | cons c v =>
      cases c
      · rw [List.cons_append, mem_nodes_false] at h
        rw [mem_nodes_false]
        exact ihl v b h
      · rw [List.cons_append, mem_nodes_true] at h
        rw [mem_nodes_true]
        exact ihr v b h

lemma nodes_sib (T : FBT) :
    ∀ (v : List Bool), v ++ [false] ∈ T.nodes ↔ v ++ [true] ∈ T.nodes := by
  induction T with
  | leaf => intro v; simp [FBT.nodes]
  | node l r ihl ihr =>
    intro v
    cases v with
    | nil =>
      rw [List.nil_append, List.nil_append, mem_nodes_false, mem_nodes_true]
      exact iff_of_true (nil_mem_nodes l) (nil_mem_nodes r)
    | cons c v =>
      cases c
      · rw [List.cons_append, List.cons_append, mem_nodes_false, mem_nodes_false]
        exact ihl v
      · rw [List.cons_append, List.cons_append, mem_nodes_true, mem_nodes_true]
        exact ihr v

lemma internal_eq (T : FBT) :
    T.internal = (T.nodes.filter (fun v => v ++ [false] ∈ T.nodes)).card := by
  induction T with
  | leaf => simp [FBT.internal, FBT.nodes]
  | node l r ihl ihr =>
    have key : (FBT.node l r).nodes.filter (fun v => v ++ [false] ∈ (FBT.node l r).nodes) =
        insert [] ((l.nodes.filter (fun v => v ++ [false] ∈ l.nodes)).image (List.cons false) ∪
          (r.nodes.filter (fun v => v ++ [false] ∈ r.nodes)).image (List.cons true)) := by
      ext v
      cases v with
      | nil =>
        simp only [Finset.mem_filter, List.nil_append, mem_nodes_false, Finset.mem_insert,
          true_or, iff_true]
        exact ⟨nil_mem_nodes _, nil_mem_nodes _⟩
      | cons c v =>
        cases c
        · simp [mem_nodes_false]
        · simp [mem_nodes_true]
    rw [key, Finset.card_insert_of_notMem (by simp), Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (List.cons_injective),
      Finset.card_image_of_injective _ (List.cons_injective), FBT.internal, ihl, ihr]
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_image] at ha hb
    obtain ⟨x, -, rfl⟩ := ha
    obtain ⟨y, -, h⟩ := hb
    simp at h

/-- The set of internal nodes below which a partition cuts. -/
def cut {N : Finset (List Bool)} (P : Finpartition N) : Finset (List Bool) :=
  N.filter (fun v => v ++ [false] ∈ N ∧ v ++ [false] ∉ P.part v)

lemma mem_cut {N : Finset (List Bool)} {P : Finpartition N} {v : List Bool} :
    v ∈ cut P ↔ v ∈ N ∧ v ++ [false] ∈ N ∧ v ++ [false] ∉ P.part v := by
  simp [cut]

lemma sib_part {N : Finset (List Bool)} (P : Finpartition N)
    (hP : ∀ B ∈ P.parts, IsFullBinarySubtree B) {v : List Bool} (hv : v ∈ N) (b : Bool) :
    v ++ [b] ∈ P.part v ↔ v ++ [false] ∈ P.part v := by
  obtain ⟨t, -, -, -, h⟩ := hP _ (P.part_mem.2 hv)
  cases b
  · rfl
  · exact (h v (P.mem_part hv)).symm

lemma top_mem_part {N : Finset (List Bool)} (hs : ∀ v b, v ++ [b] ∈ N → v ∈ N)
    (hb : ∀ v, v ++ [false] ∈ N ↔ v ++ [true] ∈ N) (P : Finpartition N)
    (hP : ∀ B ∈ P.parts, IsFullBinarySubtree B) :
    ∀ u, u ∈ N → top (cut P) u ∈ P.part u := by
  intro u
  induction u using List.reverseRecOn with
  | nil => intro h; rw [top_nil]; exact P.mem_part h
  | append_singleton v b ih =>
    intro hu
    rw [top_snoc]
    by_cases hv : v ∈ cut P
    · rw [if_pos hv]; exact P.mem_part hu
    · rw [if_neg hv]
      have hvN : v ∈ N := hs v b hu
      have hvf : v ++ [false] ∈ N := by
        cases b
        · exact hu
        · exact (hb v).2 hu
      have h1 : v ++ [false] ∈ P.part v := by
        by_contra h
        exact hv (mem_cut.2 ⟨hvN, hvf, h⟩)
      have h2 : v ++ [b] ∈ P.part v := (sib_part P hP hvN b).2 h1
      rw [P.part_eq_of_mem (P.part_mem.2 hvN) h2]
      exact ih hvN

lemma top_eq_of_mem_part {N : Finset (List Bool)} (hs : ∀ v b, v ++ [b] ∈ N → v ∈ N)
    (hb : ∀ v, v ++ [false] ∈ N ↔ v ++ [true] ∈ N) (P : Finpartition N)
    (hP : ∀ B ∈ P.parts, IsFullBinarySubtree B) :
    ∀ u, u ∈ N → ∀ w, w ∈ P.part u → top (cut P) w = top (cut P) u := by
  intro u hu
  have hB := P.part_mem.2 hu
  obtain ⟨t, htB, hpre, hdrop, hsib⟩ := hP _ hB
  have key : ∀ w, w ∈ P.part u → top (cut P) w = t := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro hw
      rw [top_nil]
      exact (List.prefix_nil.1 (hpre _ hw)).symm
    | append_singleton v b ih =>
      intro hw
      have hwN : v ++ [b] ∈ N := P.part_subset u hw
      have hvN : v ∈ N := hs v b hwN
      have hvf : v ++ [false] ∈ N := by
        cases b
        · exact hwN
        · exact (hb v).2 hwN
      rw [top_snoc]
      by_cases hwt : v ++ [b] = t
      · have hvC : v ∈ cut P := by
          refine mem_cut.2 ⟨hvN, hvf, fun h => ?_⟩
          have h2 : v ++ [b] ∈ P.part v := (sib_part P hP hvN b).2 h
          have h3 : P.part (v ++ [b]) = P.part v := P.part_eq_of_mem (P.part_mem.2 hvN) h2
          have h4 : P.part (v ++ [b]) = P.part u := P.part_eq_of_mem hB hw
          have h5 : v ∈ P.part u := by rw [← h4, h3]; exact P.mem_part hvN
          have h6 := (hpre v h5).length_le
          rw [← hwt] at h6
          simp at h6
        rw [if_pos hvC]; exact hwt
      · have hvB : v ∈ P.part u := by
          have := hdrop _ hw hwt
          simpa using this
        have h3 : P.part v = P.part u := P.part_eq_of_mem hB hvB
        have hvC : v ∉ cut P := by
          intro h
          apply (mem_cut.1 h).2.2
          rw [h3]
          cases b
          · exact hw
          · exact (hsib v hvB).2 hw
        rw [if_neg hvC]; exact ih hvB
  intro w hw
  rw [key w hw, key u (P.mem_part hu)]

lemma mem_part_iff {N : Finset (List Bool)} (hs : ∀ v b, v ++ [b] ∈ N → v ∈ N)
    (hb : ∀ v, v ++ [false] ∈ N ↔ v ++ [true] ∈ N) (P : Finpartition N)
    (hP : ∀ B ∈ P.parts, IsFullBinarySubtree B) {u : List Bool} (hu : u ∈ N) (w : List Bool) :
    w ∈ P.part u ↔ w ∈ N ∧ top (cut P) u = top (cut P) w := by
  constructor
  · intro hw
    exact ⟨P.part_subset u hw, (top_eq_of_mem_part hs hb P hP u hu w hw).symm⟩
  · rintro ⟨hw, h⟩
    have h1 := top_mem_part hs hb P hP u hu
    have h2 := top_mem_part hs hb P hP w hw
    rw [← h] at h2
    have h3 : P.part (top (cut P) u) = P.part u := P.part_eq_of_mem (P.part_mem.2 hu) h1
    have h4 : P.part (top (cut P) u) = P.part w := P.part_eq_of_mem (P.part_mem.2 hw) h2
    rw [← h3, h4]
    exact P.mem_part hw

lemma eq_of_part_eq {N : Finset (List Bool)} (P Q : Finpartition N)
    (h : ∀ u ∈ N, P.part u = Q.part u) : P = Q := by
  have key : ∀ (P Q : Finpartition N), (∀ u ∈ N, P.part u = Q.part u) → P.parts ⊆ Q.parts := by
    intro P Q h B hB
    obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts hB
    have huN := P.le hB hu
    rw [← P.part_eq_of_mem hB hu, h u huN]
    exact Q.part_mem.2 huN
  exact Finpartition.ext (Finset.Subset.antisymm (key P Q h) (key Q P (fun u hu => (h u hu).symm)))

lemma cut_injective {N : Finset (List Bool)} (hs : ∀ v b, v ++ [b] ∈ N → v ∈ N)
    (hb : ∀ v, v ++ [false] ∈ N ↔ v ++ [true] ∈ N) (P Q : Finpartition N)
    (hP : ∀ B ∈ P.parts, IsFullBinarySubtree B) (hQ : ∀ B ∈ Q.parts, IsFullBinarySubtree B)
    (h : cut P = cut Q) : P = Q := by
  apply eq_of_part_eq
  intro u hu
  ext w
  rw [mem_part_iff hs hb P hP hu, mem_part_iff hs hb Q hQ hu, h]

lemma exists_fiber (N : Finset (List Bool)) (f : List Bool → List Bool) :
    ∃ P : Finpartition N, ∀ a ∈ N, ∀ b, b ∈ P.part a ↔ b ∈ N ∧ f a = f b := by
  classical
  refine ⟨Finpartition.ofSetSetoid (Setoid.ker f) N, fun a ha b => ?_⟩
  rw [Finpartition.mem_part_ofSetSetoid_iff_rel, Setoid.ker_def]
  simp [ha]

lemma exists_dec {N : Finset (List Bool)} (hs : ∀ v b, v ++ [b] ∈ N → v ∈ N)
    (hb : ∀ v, v ++ [false] ∈ N ↔ v ++ [true] ∈ N) (C : Finset (List Bool))
    (hC : ∀ v ∈ C, v ∈ N ∧ v ++ [false] ∈ N) :
    ∃ P : Finpartition N, (∀ B ∈ P.parts, IsFullBinarySubtree B) ∧ cut P = C := by
  obtain ⟨P, hpart⟩ := exists_fiber N (top C)
  have htopN : ∀ u, u ∈ N → top C u ∈ N := by
    intro u
    induction u using List.reverseRecOn with
    | nil => intro h; rw [top_nil]; exact h
    | append_singleton v b ih =>
      intro hu
      rw [top_snoc]
      split_ifs
      · exact hu
      · exact ih (hs v b hu)
  refine ⟨P, ?_, ?_⟩
  · intro B hB
    obtain ⟨u, huB⟩ := P.nonempty_of_mem_parts hB
    have hu : u ∈ N := P.le hB huB
    rw [← P.part_eq_of_mem hB huB]
    refine ⟨top C u, (hpart u hu _).2 ⟨htopN u hu, (top_top C u).symm⟩, ?_, ?_, ?_⟩
    · intro v hv
      rw [((hpart u hu v).1 hv).2]
      exact top_prefix C v
    · intro v hv hne
      obtain ⟨hvN, hEq⟩ := (hpart u hu v).1 hv
      rcases List.eq_nil_or_concat' v with rfl | ⟨v', b, rfl⟩
      · rw [top_nil] at hEq; exact absurd hEq.symm hne
      · rw [top_snoc] at hEq
        by_cases hc : v' ∈ C
        · rw [if_pos hc] at hEq; exact absurd hEq.symm hne
        · rw [if_neg hc] at hEq
          rw [List.dropLast_concat]
          exact (hpart u hu v').2 ⟨hs v' b hvN, hEq⟩
    · intro v hv
      obtain ⟨hvN, hEq⟩ := (hpart u hu v).1 hv
      rw [hpart u hu, hpart u hu, top_snoc, top_snoc]
      by_cases hc : v ∈ C
      · rw [if_pos hc, if_pos hc]
        have hlen := (top_prefix C v).length_le
        constructor
        · rintro ⟨-, h⟩; rw [← hEq, h] at hlen; simp at hlen
        · rintro ⟨-, h⟩; rw [← hEq, h] at hlen; simp at hlen
      · rw [if_neg hc, if_neg hc, hb v]
  · ext v
    rw [mem_cut]
    constructor
    · rintro ⟨hvN, hvf, hnot⟩
      by_contra hc
      apply hnot
      rw [hpart v hvN]
      exact ⟨hvf, by rw [top_snoc, if_neg hc]⟩
    · intro hc
      obtain ⟨hvN, hvf⟩ := hC v hc
      refine ⟨hvN, hvf, ?_⟩
      rw [hpart v hvN]
      rintro ⟨-, h⟩
      rw [top_snoc, if_pos hc] at h
      have hlen := (top_prefix C v).length_le
      rw [h] at hlen
      simp at hlen

lemma card_dec (T : FBT) :
    Fintype.card {P : Finpartition T.nodes // IsDecomposition P} = 2 ^ T.internal := by
  have hs := nodes_snoc T
  have hb := nodes_sib T
  have key : Fintype.card {P : Finpartition T.nodes // IsDecomposition P} =
      Fintype.card {C // C ∈ (T.nodes.filter (fun v => v ++ [false] ∈ T.nodes)).powerset} := by
    refine Fintype.card_of_bijective (f := fun P => ⟨cut P.1, ?_⟩) ⟨?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro v hv
      have := mem_cut.1 hv
      exact Finset.mem_filter.2 ⟨this.1, this.2.1⟩
    · intro P Q h
      have h' : cut P.1 = cut Q.1 := congrArg Subtype.val h
      exact Subtype.ext (cut_injective hs hb P.1 Q.1 P.2 Q.2 h')
    · rintro ⟨C, hC⟩
      rw [Finset.mem_powerset] at hC
      obtain ⟨P, hP, hcut⟩ := exists_dec hs hb C (fun v hv => Finset.mem_filter.1 (hC hv))
      exact ⟨⟨P, hP⟩, Subtype.ext hcut⟩
  rw [key, Fintype.card_coe, Finset.card_powerset, internal_eq]

lemma nodes_fbs (T : FBT) : IsFullBinarySubtree T.nodes := by
  refine ⟨[], nil_mem_nodes T, fun v _ => List.nil_prefix, fun v hv hne => ?_,
    fun v _ => nodes_sib T v⟩
  rcases List.eq_nil_or_concat' v with rfl | ⟨v', b, rfl⟩
  · exact absurd rfl hne
  · rw [List.dropLast_concat]
    exact nodes_snoc T v' b hv

lemma card_dec_two (T : FBT) :
    Fintype.card {P : Finpartition T.nodes // IsDecomposition P ∧ 2 ≤ P.parts.card} + 1 =
      Fintype.card {P : Finpartition T.nodes // IsDecomposition P} := by
  have hne : T.nodes ≠ ⊥ := by
    intro h
    have := nil_mem_nodes T
    rw [h] at this
    simp at this
  rw [Fintype.card_subtype, Fintype.card_subtype]
  have key : (Finset.univ.filter (fun P : Finpartition T.nodes => IsDecomposition P)) =
      insert (Finpartition.indiscrete hne)
        (Finset.univ.filter (fun P : Finpartition T.nodes =>
          IsDecomposition P ∧ 2 ≤ P.parts.card)) := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hP
      by_cases h : 2 ≤ P.parts.card
      · exact Or.inr ⟨hP, h⟩
      · left
        have hpos : 0 < P.parts.card := Finset.card_pos.2 (P.parts_nonempty hne)
        have h1 : P.parts.card = 1 := by omega
        obtain ⟨B, hB⟩ := Finset.card_eq_one.1 h1
        have h2 := P.sup_parts
        rw [hB, Finset.sup_singleton] at h2
        apply Finpartition.ext
        rw [hB]
        simp [Finpartition.indiscrete, ← h2]
    · rintro (rfl | h)
      · intro B hB
        simp only [Finpartition.indiscrete, Finset.mem_singleton] at hB
        rw [hB]
        exact nodes_fbs T
      · exact h.1
  rw [key, Finset.card_insert_of_notMem]
  simp [Finpartition.indiscrete]

end OMA.S_mo_447093

theorem OMA.solution : type_of% @OMA.S_mo_447093.main := by
  intro T
  have h1 := OMA.S_mo_447093.card_dec_two T
  have h2 := OMA.S_mo_447093.card_dec T
  refine ⟨?_, h2⟩
  omega
