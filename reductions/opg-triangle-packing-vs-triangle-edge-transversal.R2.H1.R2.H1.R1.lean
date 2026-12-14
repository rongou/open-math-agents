import OMAReductions.R_opg_triangle_packing_vs_triangle_edge_transversal_R2_H1_R2

/-!
# Minimum support-link order and non-bipartiteness in the K4-free Tuza core

In the K4-free all-packing core where every supported edge belongs to at least
two triangles and no vertex link admits a matching with an equal-size local
spoke cover, every nonempty triangle-support link `A` is a triangle-free graph
of minimum degree at least two.

We prove two structural obstructions inside the core:
1. No nonempty support link can be bipartite (via König's theorem derived from
   Hall's marriage theorem applied to a minimum vertex cover).
2. Every nonempty support link has at least nine vertices (eliminating all
   orders `1 ≤ |A| ≤ 8` by a maximum-matching and augmenting-path analysis).

This reduces the small-link branch (`|A| ≤ 10`) to the two non-bipartite
borderline cases `|A| = 9` (`H1`) and `|A| = 10` (`H2`).
-/

namespace OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R2_H1_R2_H1_R1

open Finset

section LinkObstructions

variable {V : Type*} [DecidableEq V]

private def IsLinkMatching (G : SimpleGraph V) (A : Finset V) (M : Finset (V × V)) : Prop :=
  (∀ e ∈ M, e.1 ∈ A ∧ e.2 ∈ A ∧ G.Adj e.1 e.2) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint ({e₁.1, e₁.2} : Finset V) {e₂.1, e₂.2})

private lemma isLinkMatching_empty (G : SimpleGraph V) (A : Finset V) :
    IsLinkMatching G A ∅ :=
  ⟨by simp, by simp⟩

private lemma link_triangle_free (G : SimpleGraph V) (hcf : G.CliqueFree 4) (v : V)
    {x y z : V} (hvx : G.Adj v x) (hvy : G.Adj v y) (hvz : G.Adj v z)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) : False := by
  have hcl : G.IsNClique 4 ({v, x, y, z} : Finset V) := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [mem_coe, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      all_goals first | exact absurd rfl hab | exact hvx | exact hvx.symm | exact hvy | exact hvy.symm | exact hvz | exact hvz.symm | exact hxy | exact hxy.symm | exact hyz | exact hyz.symm | exact hxz | exact hxz.symm
    · have hvx' : v ≠ x := hvx.ne
      have hvy' : v ≠ y := hvy.ne
      have hvz' : v ≠ z := hvz.ne
      have hxy' : x ≠ y := hxy.ne
      have hxz' : x ≠ z := hxz.ne
      have hyz' : y ≠ z := hyz.ne
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hyz']
      · simp [hxy', hxz']
      · simp [hvx', hvy', hvz']
  exact hcf {v, x, y, z} hcl

private lemma link_deg_ge_two (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (A : Finset V)
    (hA : ∀ w, w ∈ A ↔ G.Adj v w ∧ ∃ z, G.Adj v z ∧ G.Adj w z)
    (hsecond : ∀ x y, G.Adj x y → (∃ z, G.Adj x z ∧ G.Adj y z) →
      ∃ a b, a ≠ b ∧ G.Adj x a ∧ G.Adj y a ∧ G.Adj x b ∧ G.Adj y b)
    {x : V} (hx : x ∈ A) :
    2 ≤ (A.filter (G.Adj x)).card := by
  obtain ⟨hvx, htri⟩ := (hA x).mp hx
  obtain ⟨a, b, hab, hva, hxa, hvb, hxb⟩ := hsecond v x hvx htri
  have ha : a ∈ A.filter (G.Adj x) := by
    rw [mem_filter]
    exact ⟨(hA a).mpr ⟨hva, ⟨x, hvx, hxa.symm⟩⟩, hxa⟩
  have hb : b ∈ A.filter (G.Adj x) := by
    rw [mem_filter]
    exact ⟨(hA b).mpr ⟨hvb, ⟨x, hvx, hxb.symm⟩⟩, hxb⟩
  have hsub : ({a, b} : Finset V) ⊆ A.filter (G.Adj x) := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  calc 2 = ({a, b} : Finset V).card := (card_pair hab).symm
    _ ≤ (A.filter (G.Adj x)).card := card_le_card hsub

private lemma cert_of_matching_indep (G : SimpleGraph V) (v : V) (A : Finset V)
    (hA : ∀ w, w ∈ A ↔ G.Adj v w ∧ ∃ z, G.Adj v z ∧ G.Adj w z)
    (hno : ¬ ∃ (v : V) (M : Finset (V × V)) (C : Finset V), M.Nonempty ∧ C.card ≤ M.card ∧
      (∀ e ∈ M, G.Adj v e.1 ∧ G.Adj v e.2 ∧ G.Adj e.1 e.2) ∧
      (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint ({a.1, a.2} : Finset V) {b.1, b.2}) ∧
      (∀ a b, G.Adj v a → G.Adj v b → G.Adj a b →
        (∃ p ∈ M, a ∈ ({p.1, p.2} : Finset V) ∨ b ∈ ({p.1, p.2} : Finset V)) →
        a ∈ C ∨ b ∈ C ∨ s(a, b) ∈ M.image (fun p => s(p.1, p.2))))
    (M : Finset (V × V)) (hMne : M.Nonempty) (hM : IsLinkMatching G A M)
    (I : Finset V) (hIA : I ⊆ A) (hcard : A.card ≤ I.card + M.card)
    (hI : ∀ a ∈ I, ∀ b ∈ I, G.Adj a b → s(a, b) ∈ M.image (fun p => s(p.1, p.2))) :
    False := by
  refine hno ⟨v, M, A \ I, hMne, ?_, ?_, hM.2, ?_⟩
  · rw [card_sdiff_of_subset hIA]
    omega
  · intro e he
    obtain ⟨h1, h2, hadj⟩ := hM.1 e he
    exact ⟨((hA e.1).mp h1).1, ((hA e.2).mp h2).1, hadj⟩
  · intro a b hva hvb hab _
    have haA : a ∈ A := (hA a).mpr ⟨hva, ⟨b, hvb, hab⟩⟩
    have hbA : b ∈ A := (hA b).mpr ⟨hvb, ⟨a, hva, hab.symm⟩⟩
    by_cases haI : a ∈ I
    · by_cases hbI : b ∈ I
      · exact Or.inr (Or.inr (hI a haI b hbI hab))
      · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨hbA, hbI⟩))
    · exact Or.inl (mem_sdiff.mpr ⟨haA, haI⟩)

private lemma link_not_bipartite (G : SimpleGraph V) (v : V) (A : Finset V)
    (hAne : A.Nonempty)
    (hA : ∀ w, w ∈ A ↔ G.Adj v w ∧ ∃ z, G.Adj v z ∧ G.Adj w z)
    (hno : ¬ ∃ (v : V) (M : Finset (V × V)) (C : Finset V), M.Nonempty ∧ C.card ≤ M.card ∧
      (∀ e ∈ M, G.Adj v e.1 ∧ G.Adj v e.2 ∧ G.Adj e.1 e.2) ∧
      (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint ({a.1, a.2} : Finset V) {b.1, b.2}) ∧
      (∀ a b, G.Adj v a → G.Adj v b → G.Adj a b →
        (∃ p ∈ M, a ∈ ({p.1, p.2} : Finset V) ∨ b ∈ ({p.1, p.2} : Finset V)) →
        a ∈ C ∨ b ∈ C ∨ s(a, b) ∈ M.image (fun p => s(p.1, p.2)))) :
    ¬ (G.induce (A : Set V)).Colorable 2 := by
  classical
  rintro ⟨col⟩
  let L : Finset V := A.filter (fun x => ∃ hx : x ∈ A, col ⟨x, hx⟩ = 0)
  let R : Finset V := A \ L
  have hLR_disj : Disjoint L R := disjoint_sdiff
  have hLR_adj : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → (x ∈ L ∧ y ∈ R) ∨ (y ∈ L ∧ x ∈ R) := by
    intro x hx y hy hxy
    have hne : col ⟨x, hx⟩ ≠ col ⟨y, hy⟩ := col.valid hxy
    have hx01 : col ⟨x, hx⟩ = 0 ∨ col ⟨x, hx⟩ = 1 := by
      rcases col ⟨x, hx⟩ with ⟨val, hlt⟩
      interval_cases val <;> [left; right] <;> rfl
    have hy01 : col ⟨y, hy⟩ = 0 ∨ col ⟨y, hy⟩ = 1 := by
      rcases col ⟨y, hy⟩ with ⟨val, hlt⟩
      interval_cases val <;> [left; right] <;> rfl
    rcases hx01 with hx0 | hx1 <;> rcases hy01 with hy0 | hy1
    · exact absurd (hx0.trans hy0.symm) hne
    · left
      refine ⟨mem_filter.mpr ⟨hx, hx, hx0⟩, mem_sdiff.mpr ⟨hy, ?_⟩⟩
      intro hyL
      obtain ⟨_, _, hy0'⟩ := mem_filter.mp hyL
      exact absurd (hy0'.symm.trans hy1) (by decide)
    · right
      refine ⟨mem_filter.mpr ⟨hy, hy, hy0⟩, mem_sdiff.mpr ⟨hx, ?_⟩⟩
      intro hxL
      obtain ⟨_, _, hx0'⟩ := mem_filter.mp hxL
      exact absurd (hx0'.symm.trans hx1) (by decide)
    · exact absurd (hx1.trans hy1.symm) hne
  let Covers : Finset (Finset V) :=
    A.powerset.filter (fun C => ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → x ∈ C ∨ y ∈ C)
  have hA_cov : A ∈ Covers := by
    rw [mem_filter]
    exact ⟨mem_powerset.mpr Subset.rfl, fun x hx _ _ _ => Or.inl hx⟩
  obtain ⟨C, hCmem, hCmin⟩ := exists_min_image Covers Finset.card ⟨A, hA_cov⟩
  have hCA : C ⊆ A := mem_powerset.mp (mem_filter.mp hCmem).1
  have hCcov : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → x ∈ C ∨ y ∈ C := (mem_filter.mp hCmem).2
  let CL : Finset V := C ∩ L
  let CR : Finset V := C ∩ R
  let UL : Finset V := L \ C
  let UR : Finset V := R \ C
  have hall_L : ∀ s : Finset CL, s.card ≤ (s.biUnion (fun x => UR.filter (G.Adj x.1))).card := by
    intro s
    let S : Finset V := s.image Subtype.val
    let T : Finset V := s.biUnion (fun x => UR.filter (G.Adj x.1))
    let C' : Finset V := (C \ S) ∪ T
    have hSC : S ⊆ C := by
      intro x hx
      rcases mem_image.mp hx with ⟨⟨y, hy⟩, _, rfl⟩
      exact (mem_inter.mp hy).1
    have hTA : T ⊆ A := by
      intro y hy
      rcases mem_biUnion.mp hy with ⟨_, _, hy'⟩
      exact (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hy').1).1).1
    have hC'cov : C' ∈ Covers := by
      rw [mem_filter]
      refine ⟨mem_powerset.mpr (union_subset (sdiff_subset.trans hCA) hTA), ?_⟩
      intro x hx y hy hxy
      rcases hCcov x hx y hy hxy with hxC | hyC
      · by_cases hxS : x ∈ S
        · rcases mem_image.mp hxS with ⟨⟨x', hx'⟩, hx's, rfl⟩
          have hxL : x' ∈ L := (mem_inter.mp hx').2
          have hyR : y ∈ R := by
            rcases hLR_adj x' hx y hy hxy with ⟨_, hyR⟩ | ⟨hyL, hxR⟩
            · exact hyR
            · exact absurd hxL (mem_sdiff.mp hxR).2
          by_cases hyC : y ∈ C
          · have hyS : y ∉ S := by
              intro hyS
              rcases mem_image.mp hyS with ⟨⟨y', hy'⟩, _, rfl⟩
              exact (mem_sdiff.mp hyR).2 (mem_inter.mp hy').2
            exact Or.inr (mem_union_left T (mem_sdiff.mpr ⟨hyC, hyS⟩))
          · exact Or.inr (mem_union_right (C \ S)
              (mem_biUnion.mpr ⟨⟨x', hx'⟩, hx's, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyR, hyC⟩, hxy⟩⟩))
        · exact Or.inl (mem_union_left T (mem_sdiff.mpr ⟨hxC, hxS⟩))
      · by_cases hyS : y ∈ S
        · rcases mem_image.mp hyS with ⟨⟨y', hy'⟩, hy's, rfl⟩
          have hyL : y' ∈ L := (mem_inter.mp hy').2
          have hxR : x ∈ R := by
            rcases hLR_adj x hx y' hy hxy with ⟨hxL, hyR⟩ | ⟨_, hxR⟩
            · exact absurd hyL (mem_sdiff.mp hyR).2
            · exact hxR
          by_cases hxC : x ∈ C
          · have hxS : x ∉ S := by
              intro hxS
              rcases mem_image.mp hxS with ⟨⟨x', hx'⟩, _, rfl⟩
              exact (mem_sdiff.mp hxR).2 (mem_inter.mp hx').2
            exact Or.inl (mem_union_left T (mem_sdiff.mpr ⟨hxC, hxS⟩))
          · exact Or.inl (mem_union_right (C \ S)
              (mem_biUnion.mpr ⟨⟨y', hy'⟩, hy's,
                mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxR, hxC⟩, hxy.symm⟩⟩))
        · exact Or.inr (mem_union_left T (mem_sdiff.mpr ⟨hyC, hyS⟩))
    have hle : C.card ≤ C'.card := hCmin C' hC'cov
    have hC'le : C'.card ≤ (C \ S).card + T.card := card_union_le _ _
    have hScard : S.card = s.card := card_image_of_injective s Subtype.val_injective
    have hsdiff : (C \ S).card = C.card - S.card := card_sdiff_of_subset hSC
    have hSleC : S.card ≤ C.card := card_le_card hSC
    change s.card ≤ T.card
    omega
  have hall_R : ∀ s : Finset CR, s.card ≤ (s.biUnion (fun x => UL.filter (G.Adj x.1))).card := by
    intro s
    let S : Finset V := s.image Subtype.val
    let T : Finset V := s.biUnion (fun x => UL.filter (G.Adj x.1))
    let C' : Finset V := (C \ S) ∪ T
    have hSC : S ⊆ C := by
      intro x hx
      rcases mem_image.mp hx with ⟨⟨y, hy⟩, _, rfl⟩
      exact (mem_inter.mp hy).1
    have hTA : T ⊆ A := by
      intro y hy
      rcases mem_biUnion.mp hy with ⟨_, _, hy'⟩
      exact (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hy').1).1).1
    have hC'cov : C' ∈ Covers := by
      rw [mem_filter]
      refine ⟨mem_powerset.mpr (union_subset (sdiff_subset.trans hCA) hTA), ?_⟩
      intro x hx y hy hxy
      rcases hCcov x hx y hy hxy with hxC | hyC
      · by_cases hxS : x ∈ S
        · rcases mem_image.mp hxS with ⟨⟨x', hx'⟩, hx's, rfl⟩
          have hxR : x' ∈ R := (mem_inter.mp hx').2
          have hyL : y ∈ L := by
            rcases hLR_adj x' hx y hy hxy with ⟨hxL, _⟩ | ⟨hyL, _⟩
            · exact absurd hxL (mem_sdiff.mp hxR).2
            · exact hyL
          by_cases hyC : y ∈ C
          · have hyS : y ∉ S := by
              intro hyS
              rcases mem_image.mp hyS with ⟨⟨y', hy'⟩, _, rfl⟩
              exact (mem_sdiff.mp (mem_inter.mp hy').2).2 hyL
            exact Or.inr (mem_union_left T (mem_sdiff.mpr ⟨hyC, hyS⟩))
          · exact Or.inr (mem_union_right (C \ S)
              (mem_biUnion.mpr ⟨⟨x', hx'⟩, hx's, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyL, hyC⟩, hxy⟩⟩))
        · exact Or.inl (mem_union_left T (mem_sdiff.mpr ⟨hxC, hxS⟩))
      · by_cases hyS : y ∈ S
        · rcases mem_image.mp hyS with ⟨⟨y', hy'⟩, hy's, rfl⟩
          have hyR : y' ∈ R := (mem_inter.mp hy').2
          have hxL : x ∈ L := by
            rcases hLR_adj x hx y' hy hxy with ⟨hxL, _⟩ | ⟨hyL, _⟩
            · exact hxL
            · exact absurd hyL (mem_sdiff.mp hyR).2
          by_cases hxC : x ∈ C
          · have hxS : x ∉ S := by
              intro hxS
              rcases mem_image.mp hxS with ⟨⟨x', hx'⟩, _, rfl⟩
              exact (mem_sdiff.mp (mem_inter.mp hx').2).2 hxL
            exact Or.inl (mem_union_left T (mem_sdiff.mpr ⟨hxC, hxS⟩))
          · exact Or.inl (mem_union_right (C \ S)
              (mem_biUnion.mpr ⟨⟨y', hy'⟩, hy's,
                mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxL, hxC⟩, hxy.symm⟩⟩))
        · exact Or.inr (mem_union_left T (mem_sdiff.mpr ⟨hyC, hyS⟩))
    have hle : C.card ≤ C'.card := hCmin C' hC'cov
    have hC'le : C'.card ≤ (C \ S).card + T.card := card_union_le _ _
    have hScard : S.card = s.card := card_image_of_injective s Subtype.val_injective
    have hsdiff : (C \ S).card = C.card - S.card := card_sdiff_of_subset hSC
    have hSleC : S.card ≤ C.card := card_le_card hSC
    change s.card ≤ T.card
    omega
  obtain ⟨fL, hfL_inj, hfL_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (t := fun x : CL => UR.filter (G.Adj x.1))).mp hall_L
  obtain ⟨fR, hfR_inj, hfR_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (t := fun x : CR => UL.filter (G.Adj x.1))).mp hall_R
  let M1 : Finset (V × V) := Finset.univ.image (fun x : CL => (x.1, fL x))
  let M2 : Finset (V × V) := Finset.univ.image (fun x : CR => (x.1, fR x))
  let M : Finset (V × V) := M1 ∪ M2
  have hM1_card : M1.card = CL.card := by
    rw [card_image_of_injective]
    · simp
    · intro a b hab
      exact Subtype.ext (Prod.mk.inj hab).1
  have hM2_card : M2.card = CR.card := by
    rw [card_image_of_injective]
    · simp
    · intro a b hab
      exact Subtype.ext (Prod.mk.inj hab).1
  have hM12_disj : Disjoint M1 M2 := by
    rw [disjoint_left]
    intro p hp1 hp2
    rcases mem_image.mp hp1 with ⟨a, _, rfl⟩
    rcases mem_image.mp hp2 with ⟨b, _, heq⟩
    have h1 : b.1 = a.1 := (Prod.mk.inj heq).1
    have haL : a.1 ∈ L := (mem_inter.mp a.2).2
    have hbR : b.1 ∈ R := (mem_inter.mp b.2).2
    rw [h1] at hbR
    exact (mem_sdiff.mp hbR).2 haL
  have hC_split : C = CL ∪ CR := by
    ext x
    simp only [CL, CR, mem_union, mem_inter, R, mem_sdiff]
    constructor
    · intro hx
      by_cases hxL : x ∈ L
      · exact Or.inl ⟨hx, hxL⟩
      · exact Or.inr ⟨hx, hCA hx, hxL⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hCLCR_disj : Disjoint CL CR :=
    hLR_disj.mono inter_subset_right inter_subset_right
  have hM_card : M.card = C.card := by
    rw [card_union_of_disjoint hM12_disj, hM1_card, hM2_card, hC_split,
      card_union_of_disjoint hCLCR_disj]
  have hCne : C.Nonempty := by
    obtain ⟨w, hwA⟩ := hAne
    obtain ⟨hvw, z, hvz, hwz⟩ := (hA w).mp hwA
    have hzA : z ∈ A := (hA z).mpr ⟨hvz, w, hvw, hwz.symm⟩
    rcases hCcov w hwA z hzA hwz with hwC | hzC
    · exact ⟨w, hwC⟩
    · exact ⟨z, hzC⟩
  have hMne : M.Nonempty := by
    rw [← card_pos, hM_card, card_pos]
    exact hCne
  have hM_match : IsLinkMatching G A M := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases mem_union.mp he with he1 | he2
      · rcases mem_image.mp he1 with ⟨a, _, rfl⟩
        have hfa := mem_filter.mp (hfL_mem a)
        exact ⟨hCA (mem_inter.mp a.2).1, (mem_sdiff.mp (mem_sdiff.mp hfa.1).1).1, hfa.2⟩
      · rcases mem_image.mp he2 with ⟨b, _, rfl⟩
        have hfb := mem_filter.mp (hfR_mem b)
        exact ⟨hCA (mem_inter.mp b.2).1, (mem_filter.mp (mem_sdiff.mp hfb.1).1).1, hfb.2⟩
    · intro e₁ he₁ e₂ he₂ hne
      rw [disjoint_left]
      intro u hu1 hu2
      simp only [mem_insert, mem_singleton] at hu1 hu2
      rcases mem_union.mp he₁ with h1 | h1 <;> rcases mem_union.mp he₂ with h2 | h2
      · rcases mem_image.mp h1 with ⟨a, _, rfl⟩
        rcases mem_image.mp h2 with ⟨b, _, rfl⟩
        have hab : a ≠ b := fun h => hne (by rw [h])
        have haL : a.1 ∈ L := (mem_inter.mp a.2).2
        have hbL : b.1 ∈ L := (mem_inter.mp b.2).2
        have hfaR : fL a ∈ R := (mem_sdiff.mp (mem_filter.mp (hfL_mem a)).1).1
        have hfbR : fL b ∈ R := (mem_sdiff.mp (mem_filter.mp (hfL_mem b)).1).1
        dsimp only at hu1 hu2
        rcases hu1 with rfl | rfl <;> rcases hu2 with h | h
        · exact hab (Subtype.ext h)
        · exact (mem_sdiff.mp (h ▸ hfbR)).2 haL
        · exact (mem_sdiff.mp hfaR).2 (h ▸ hbL)
        · exact hab (hfL_inj h)
      · rcases mem_image.mp h1 with ⟨a, _, rfl⟩
        rcases mem_image.mp h2 with ⟨b, _, rfl⟩
        have haC : a.1 ∈ C := (mem_inter.mp a.2).1
        have haL : a.1 ∈ L := (mem_inter.mp a.2).2
        have hbC : b.1 ∈ C := (mem_inter.mp b.2).1
        have hbR : b.1 ∈ R := (mem_inter.mp b.2).2
        have hfa := mem_sdiff.mp (mem_filter.mp (hfL_mem a)).1
        have hfb := mem_sdiff.mp (mem_filter.mp (hfR_mem b)).1
        dsimp only at hu1 hu2
        rcases hu1 with rfl | rfl <;> rcases hu2 with h | h
        · exact (mem_sdiff.mp (h ▸ hbR)).2 haL
        · exact (h ▸ hfb.2) haC
        · exact hfa.2 (h ▸ hbC)
        · exact (mem_sdiff.mp hfa.1).2 (h ▸ hfb.1)
      · rcases mem_image.mp h1 with ⟨b, _, rfl⟩
        rcases mem_image.mp h2 with ⟨a, _, rfl⟩
        have haC : a.1 ∈ C := (mem_inter.mp a.2).1
        have haL : a.1 ∈ L := (mem_inter.mp a.2).2
        have hbC : b.1 ∈ C := (mem_inter.mp b.2).1
        have hbR : b.1 ∈ R := (mem_inter.mp b.2).2
        have hfa := mem_sdiff.mp (mem_filter.mp (hfL_mem a)).1
        have hfb := mem_sdiff.mp (mem_filter.mp (hfR_mem b)).1
        dsimp only at hu1 hu2
        rcases hu1 with rfl | rfl <;> rcases hu2 with h | h
        · exact (mem_sdiff.mp hbR).2 (h ▸ haL)
        · exact (h ▸ hfa.2) hbC
        · exact hfb.2 (h ▸ haC)
        · exact (mem_sdiff.mp (h ▸ hfa.1)).2 hfb.1
      · rcases mem_image.mp h1 with ⟨a, _, rfl⟩
        rcases mem_image.mp h2 with ⟨b, _, rfl⟩
        have hab : a ≠ b := fun h => hne (by rw [h])
        have haR : a.1 ∈ R := (mem_inter.mp a.2).2
        have hbR : b.1 ∈ R := (mem_inter.mp b.2).2
        have hfaL : fR a ∈ L := (mem_sdiff.mp (mem_filter.mp (hfR_mem a)).1).1
        have hfbL : fR b ∈ L := (mem_sdiff.mp (mem_filter.mp (hfR_mem b)).1).1
        dsimp only at hu1 hu2
        rcases hu1 with rfl | rfl <;> rcases hu2 with h | h
        · exact hab (Subtype.ext h)
        · exact (mem_sdiff.mp haR).2 (h ▸ hfbL)
        · exact (mem_sdiff.mp (h ▸ hbR)).2 hfaL
        · exact hab (hfR_inj h)
  refine hno ⟨v, M, C, hMne, by omega, ?_, hM_match.2, ?_⟩
  · intro e he
    obtain ⟨h1, h2, hadj⟩ := hM_match.1 e he
    exact ⟨((hA e.1).mp h1).1, ((hA e.2).mp h2).1, hadj⟩
  · intro a b hva hvb hab _
    have haA : a ∈ A := (hA a).mpr ⟨hva, b, hvb, hab⟩
    have hbA : b ∈ A := (hA b).mpr ⟨hvb, a, hva, hab.symm⟩
    rcases hCcov a haA b hbA hab with haC | hbC
    · exact Or.inl haC
    · exact Or.inr (Or.inl hbC)

private lemma link_card_ge_four (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (v : V) (A : Finset V) (hAne : A.Nonempty)
    (hA : ∀ w, w ∈ A ↔ G.Adj v w ∧ ∃ z, G.Adj v z ∧ G.Adj w z)
    (hsecond : ∀ x y, G.Adj x y → (∃ z, G.Adj x z ∧ G.Adj y z) →
      ∃ a b, a ≠ b ∧ G.Adj x a ∧ G.Adj y a ∧ G.Adj x b ∧ G.Adj y b) :
    4 ≤ A.card := by
  obtain ⟨x, hx⟩ := hAne
  have hdx : 2 ≤ (A.filter (G.Adj x)).card := link_deg_ge_two G v A hA hsecond hx
  obtain ⟨y, hyf, z, hzf, hyz⟩ := one_lt_card.mp (by omega : 1 < (A.filter (G.Adj x)).card)
  obtain ⟨hy, hxy⟩ := mem_filter.mp hyf
  obtain ⟨hz, hxz⟩ := mem_filter.mp hzf
  have hdy : 2 ≤ (A.filter (G.Adj y)).card := link_deg_ge_two G v A hA hsecond hy
  obtain ⟨w, hwf, hwx⟩ := exists_mem_ne (by omega : 1 < (A.filter (G.Adj y)).card) x
  obtain ⟨hw, hyw⟩ := mem_filter.mp hwf
  have hwz : w ≠ z := by
    rintro rfl
    exact link_triangle_free G hcf v ((hA x).mp hx).1 ((hA y).mp hy).1 ((hA w).mp hw).1
      hxy hyw hxz
  have hsub : ({x, y, z, w} : Finset V) ⊆ A := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({x, y, z, w} : Finset V).card = 4 := by
    have h1 : x ≠ y := hxy.ne
    have h2 : x ≠ z := hxz.ne
    have h3 : y ≠ w := hyw.ne
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hwz.symm]
    · simp [hyz, h3]
    · simp [h1, h2, hwx.symm]
  exact hcard4 ▸ card_le_card hsub

private lemma matching_verts_card (G : SimpleGraph V) (A : Finset V) (M : Finset (V × V))
    (hM : IsLinkMatching G A M) :
    (M.biUnion (fun e => ({e.1, e.2} : Finset V))).card = 2 * M.card := by
  rw [card_biUnion]
  · have hsum : ∑ e ∈ M, ({e.1, e.2} : Finset V).card = ∑ _e ∈ M, 2 := by
      refine sum_congr rfl fun e he => card_pair (hM.1 e he).2.2.ne
    rw [hsum, sum_const, smul_eq_mul, mul_comm]
  · intro e₁ he₁ e₂ he₂ hne
    exact hM.2 e₁ he₁ e₂ he₂ hne

private lemma matching_verts_sub (G : SimpleGraph V) (A : Finset V) (M : Finset (V × V))
    (hM : IsLinkMatching G A M) :
    M.biUnion (fun e => ({e.1, e.2} : Finset V)) ⊆ A := by
  intro u hu
  rcases mem_biUnion.mp hu with ⟨e, he, hue⟩
  simp only [mem_insert, mem_singleton] at hue
  rcases hue with rfl | rfl
  · exact (hM.1 e he).1
  · exact (hM.1 e he).2.1

private lemma isLinkMatching_pair (G : SimpleGraph V) (A : Finset V)
    {a₁ b₁ a₂ b₂ : V}
    (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ A) (he₁ : G.Adj a₁ b₁)
    (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ A) (he₂ : G.Adj a₂ b₂)
    (hdisj : Disjoint ({a₁, b₁} : Finset V) {a₂, b₂}) :
    IsLinkMatching G A ({(a₁, b₁), (a₂, b₂)} : Finset (V × V)) := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨ha₁, hb₁, he₁⟩
    · exact ⟨ha₂, hb₂, he₂⟩
  · intro e₁ he₁' e₂ he₂' hne
    simp only [mem_insert, mem_singleton] at he₁' he₂'
    rcases he₁' with rfl | rfl <;> rcases he₂' with rfl | rfl
    · exact absurd rfl hne
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hne

private lemma isLinkMatching_triple (G : SimpleGraph V) (A : Finset V)
    {a₁ b₁ a₂ b₂ a₃ b₃ : V}
    (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ A) (he₁ : G.Adj a₁ b₁)
    (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ A) (he₂ : G.Adj a₂ b₂)
    (ha₃ : a₃ ∈ A) (hb₃ : b₃ ∈ A) (he₃ : G.Adj a₃ b₃)
    (h12 : Disjoint ({a₁, b₁} : Finset V) {a₂, b₂})
    (h13 : Disjoint ({a₁, b₁} : Finset V) {a₃, b₃})
    (h23 : Disjoint ({a₂, b₂} : Finset V) {a₃, b₃}) :
    IsLinkMatching G A ({(a₁, b₁), (a₂, b₂), (a₃, b₃)} : Finset (V × V)) := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨ha₁, hb₁, he₁⟩
    · exact ⟨ha₂, hb₂, he₂⟩
    · exact ⟨ha₃, hb₃, he₃⟩
  · intro e₁ he₁' e₂ he₂' hne
    simp only [mem_insert, mem_singleton] at he₁' he₂'
    rcases he₁' with rfl | rfl | rfl <;> rcases he₂' with rfl | rfl | rfl
    all_goals first | exact absurd rfl hne | exact h12 | exact h12.symm | exact h13 | exact h13.symm | exact h23 | exact h23.symm

private lemma isLinkMatching_quad (G : SimpleGraph V) (A : Finset V)
    {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : V}
    (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ A) (he₁ : G.Adj a₁ b₁)
    (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ A) (he₂ : G.Adj a₂ b₂)
    (ha₃ : a₃ ∈ A) (hb₃ : b₃ ∈ A) (he₃ : G.Adj a₃ b₃)
    (ha₄ : a₄ ∈ A) (hb₄ : b₄ ∈ A) (he₄ : G.Adj a₄ b₄)
    (h12 : Disjoint ({a₁, b₁} : Finset V) {a₂, b₂})
    (h13 : Disjoint ({a₁, b₁} : Finset V) {a₃, b₃})
    (h14 : Disjoint ({a₁, b₁} : Finset V) {a₄, b₄})
    (h23 : Disjoint ({a₂, b₂} : Finset V) {a₃, b₃})
    (h24 : Disjoint ({a₂, b₂} : Finset V) {a₄, b₄})
    (h34 : Disjoint ({a₃, b₃} : Finset V) {a₄, b₄}) :
    IsLinkMatching G A ({(a₁, b₁), (a₂, b₂), (a₃, b₃), (a₄, b₄)} : Finset (V × V)) := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨ha₁, hb₁, he₁⟩
    · exact ⟨ha₂, hb₂, he₂⟩
    · exact ⟨ha₃, hb₃, he₃⟩
    · exact ⟨ha₄, hb₄, he₄⟩
  · intro e₁ he₁' e₂ he₂' hne
    simp only [mem_insert, mem_singleton] at he₁' he₂'
    rcases he₁' with rfl | rfl | rfl | rfl <;> rcases he₂' with rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl hne | exact h12 | exact h12.symm | exact h13 | exact h13.symm | exact h14 | exact h14.symm | exact h23 | exact h23.symm | exact h24 | exact h24.symm | exact h34 | exact h34.symm

private lemma card_pair_edges {a₁ b₁ a₂ b₂ : V}
    (h12 : Disjoint ({a₁, b₁} : Finset V) {a₂, b₂}) :
    ({(a₁, b₁), (a₂, b₂)} : Finset (V × V)).card = 2 := by
  refine card_pair ?_
  intro h
  have h1 : a₁ = a₂ := (Prod.mk.inj h).1
  exact disjoint_left.mp h12 (mem_insert_self a₁ _) (by simp [h1])

private lemma card_triple_edges {a₁ b₁ a₂ b₂ a₃ b₃ : V}
    (h12 : Disjoint ({a₁, b₁} : Finset V) {a₂, b₂})
    (h13 : Disjoint ({a₁, b₁} : Finset V) {a₃, b₃})
    (h23 : Disjoint ({a₂, b₂} : Finset V) {a₃, b₃}) :
    ({(a₁, b₁), (a₂, b₂), (a₃, b₃)} : Finset (V × V)).card = 3 := by
  rw [card_insert_of_notMem, card_pair_edges h23]
  simp only [mem_insert, mem_singleton, not_or]
  refine ⟨?_, ?_⟩
  · intro h
    exact disjoint_left.mp h12 (mem_insert_self a₁ _) (by simp [(Prod.mk.inj h).1])
  · intro h
    exact disjoint_left.mp h13 (mem_insert_self a₁ _) (by simp [(Prod.mk.inj h).1])

private lemma card_quad_edges {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : V}
    (h12 : Disjoint ({a₁, b₁} : Finset V) {a₂, b₂})
    (h13 : Disjoint ({a₁, b₁} : Finset V) {a₃, b₃})
    (h14 : Disjoint ({a₁, b₁} : Finset V) {a₄, b₄})
    (h23 : Disjoint ({a₂, b₂} : Finset V) {a₃, b₃})
    (h24 : Disjoint ({a₂, b₂} : Finset V) {a₄, b₄})
    (h34 : Disjoint ({a₃, b₃} : Finset V) {a₄, b₄}) :
    ({(a₁, b₁), (a₂, b₂), (a₃, b₃), (a₄, b₄)} : Finset (V × V)).card = 4 := by
  rw [card_insert_of_notMem, card_triple_edges h23 h24 h34]
  simp only [mem_insert, mem_singleton, not_or]
  refine ⟨?_, ?_, ?_⟩
  · intro h; exact disjoint_left.mp h12 (mem_insert_self a₁ _) (by simp [(Prod.mk.inj h).1])
  · intro h; exact disjoint_left.mp h13 (mem_insert_self a₁ _) (by simp [(Prod.mk.inj h).1])
  · intro h; exact disjoint_left.mp h14 (mem_insert_self a₁ _) (by simp [(Prod.mk.inj h).1])

private lemma disj_pair_iff {a b c d : V} :
    Disjoint ({a, b} : Finset V) {c, d} ↔ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  simp only [disjoint_left, mem_insert, mem_singleton]
  constructor
  · intro h
    exact ⟨fun hac => h (Or.inl rfl) (Or.inl hac), fun had => h (Or.inl rfl) (Or.inr had),
      fun hbc => h (Or.inr rfl) (Or.inl hbc), fun hbd => h (Or.inr rfl) (Or.inr hbd)⟩
  · rintro ⟨h1, h2, h3, h4⟩ u (rfl | rfl) (h | h) <;>
      first | exact h1 h | exact h2 h | exact h3 h | exact h4 h

set_option maxHeartbeats 800000 in
private lemma link_card_ge_nine (G : SimpleGraph V) (hcf : G.CliqueFree 4) (v : V) (A : Finset V)
    (hAne : A.Nonempty)
    (hA : ∀ w, w ∈ A ↔ G.Adj v w ∧ ∃ z, G.Adj v z ∧ G.Adj w z)
    (hno : ¬ ∃ (v : V) (M : Finset (V × V)) (C : Finset V), M.Nonempty ∧ C.card ≤ M.card ∧
      (∀ e ∈ M, G.Adj v e.1 ∧ G.Adj v e.2 ∧ G.Adj e.1 e.2) ∧
      (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint ({a.1, a.2} : Finset V) {b.1, b.2}) ∧
      (∀ a b, G.Adj v a → G.Adj v b → G.Adj a b →
        (∃ p ∈ M, a ∈ ({p.1, p.2} : Finset V) ∨ b ∈ ({p.1, p.2} : Finset V)) →
        a ∈ C ∨ b ∈ C ∨ s(a, b) ∈ M.image (fun p => s(p.1, p.2))))
    (hsecond : ∀ x y, G.Adj x y → (∃ z, G.Adj x z ∧ G.Adj y z) →
      ∃ a b, a ≠ b ∧ G.Adj x a ∧ G.Adj y a ∧ G.Adj x b ∧ G.Adj y b) :
    9 ≤ A.card := by
  classical
  by_contra hlt
  have hle8 : A.card ≤ 8 := by omega
  have hge4 : 4 ≤ A.card := link_card_ge_four G hcf v A hAne hA hsecond
  have htf : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, G.Adj x y → G.Adj y z → ¬ G.Adj x z := by
    intro x hx y hy z hz hxy hyz hxz
    exact link_triangle_free G hcf v ((hA x).mp hx).1 ((hA y).mp hy).1 ((hA z).mp hz).1
      hxy hyz hxz
  have hdeg2 : ∀ x ∈ A, 2 ≤ (A.filter (G.Adj x)).card :=
    fun x hx => link_deg_ge_two G v A hA hsecond hx
  -- Choose a maximum matching M in G[A]
  let Matchings : Finset (Finset (V × V)) :=
    (A ×ˢ A).powerset.filter (IsLinkMatching G A)
  have hempty : (∅ : Finset (V × V)) ∈ Matchings := by
    rw [mem_filter]
    exact ⟨mem_powerset.mpr (empty_subset _), isLinkMatching_empty G A⟩
  obtain ⟨M, hMmem, hMmax⟩ := exists_max_image Matchings Finset.card ⟨∅, hempty⟩
  have hM : IsLinkMatching G A M := (mem_filter.mp hMmem).2
  have hM_le : ∀ M', IsLinkMatching G A M' → M'.card ≤ M.card := by
    intro M' hM'
    apply hMmax M'
    rw [mem_filter]
    refine ⟨mem_powerset.mpr ?_, hM'⟩
    intro e he
    exact mem_product.mpr ⟨(hM'.1 e he).1, (hM'.1 e he).2.1⟩
  let VM : Finset V := M.biUnion (fun e => {e.1, e.2})
  let U : Finset V := A \ VM
  have hVMsub : VM ⊆ A := matching_verts_sub G A M hM
  have hVMcard : VM.card = 2 * M.card := matching_verts_card G A M hM
  have hUcard : U.card + 2 * M.card = A.card := by
    have h1 : U.card = A.card - VM.card := card_sdiff_of_subset hVMsub
    have h2 : VM.card ≤ A.card := card_le_card hVMsub
    omega
  -- Helper: no edge inside U
  have hUindep : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have hdisj : ∀ e ∈ M, Disjoint ({x, y} : Finset V) {e.1, e.2} := by
      intro e he
      rw [disjoint_left]
      intro u hu1 hu2
      have huVM : u ∈ VM := mem_biUnion.mpr ⟨e, he, hu2⟩
      simp only [mem_insert, mem_singleton] at hu1
      rcases hu1 with rfl | rfl
      · exact (mem_sdiff.mp hx).2 huVM
      · exact (mem_sdiff.mp hy).2 huVM
    have hM' : IsLinkMatching G A (insert (x, y) M) := by
      refine ⟨?_, ?_⟩
      · intro e he
        rcases mem_insert.mp he with rfl | heM
        · exact ⟨(mem_sdiff.mp hx).1, (mem_sdiff.mp hy).1, hxy⟩
        · exact hM.1 e heM
      · intro e₁ he₁ e₂ he₂ hne
        rcases mem_insert.mp he₁ with rfl | h1 <;> rcases mem_insert.mp he₂ with rfl | h2
        · exact absurd rfl hne
        · exact hdisj e₂ h2
        · exact (hdisj e₁ h1).symm
        · exact hM.2 e₁ h1 e₂ h2 hne
    have hnot : (x, y) ∉ M := by
      intro hmem
      exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨(x, y), hmem, by simp⟩)
    have hgt := hM_le (insert (x, y) M) hM'
    rw [card_insert_of_notMem hnot] at hgt
    omega
  -- Helper: any vertex in A has independent neighborhood, so degree < A.card - M.card if M.Nonempty
  have hdeg_lt : M.Nonempty → ∀ x ∈ A, (A.filter (G.Adj x)).card + M.card < A.card := by
    intro hMne x hx
    by_contra hge
    have hle : A.card ≤ (A.filter (G.Adj x)).card + M.card := by omega
    refine cert_of_matching_indep G v A hA hno M hMne hM (A.filter (G.Adj x)) (filter_subset _ _) hle ?_
    intro a ha b hb hab
    exact False.elim (htf x hx a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
      (mem_filter.mp ha).2 hab (mem_filter.mp hb).2)
  -- Helper: no vertex u in U can be adjacent to both endpoints of any e in M
  have hU_atmost1 : ∀ u ∈ U, ∀ e ∈ M, ¬ (G.Adj u e.1 ∧ G.Adj u e.2) := by
    intro u hu e he ⟨h1, h2⟩
    exact htf u (mem_sdiff.mp hu).1 e.1 (hM.1 e he).1 e.2 (hM.1 e he).2.1 h1 (hM.1 e he).2.2 h2
  -- Helper: M.card ≥ 2
  have hMge2 : 2 ≤ M.card := by
    by_contra hlt2
    have hMle1 : M.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hMle1 with h0 | h1
    · obtain ⟨x, hx⟩ := hAne
      have hdx := hdeg2 x hx
      obtain ⟨y, hyf⟩ := card_pos.mp (by omega : 0 < (A.filter (G.Adj x)).card)
      obtain ⟨hy, hxy⟩ := mem_filter.mp hyf
      have hM1 : IsLinkMatching G A {(x, y)} :=
        ⟨by simp [hx, hy, hxy], by simp⟩
      have := hM_le {(x, y)} hM1
      simp [h0] at this
    · obtain ⟨e, rfl⟩ := card_eq_one.mp h1
      have hUne : U.Nonempty := by
        rw [← card_pos]; omega
      obtain ⟨u, hu⟩ := hUne
      have hdu := hdeg2 u (mem_sdiff.mp hu).1
      have hsub : A.filter (G.Adj u) ⊆ {e.1, e.2} := by
        intro w hw
        obtain ⟨hwA, huw⟩ := mem_filter.mp hw
        have hwVM : w ∈ VM := by
          by_contra hnot
          exact hUindep u hu w (mem_sdiff.mpr ⟨hwA, hnot⟩) huw
        simpa [VM] using hwVM
      have hcard_le : (A.filter (G.Adj u)).card ≤ ({e.1, e.2} : Finset V).card := card_le_card hsub
      have hpair : ({e.1, e.2} : Finset V).card = 2 := card_pair (hM.1 e (mem_singleton_self e)).2.2.ne
      have heq : A.filter (G.Adj u) = {e.1, e.2} := eq_of_subset_of_card_le hsub (by omega)
      have he1f : e.1 ∈ A.filter (G.Adj u) := by rw [heq]; simp
      have he2f : e.2 ∈ A.filter (G.Adj u) := by rw [heq]; simp
      have h1' : G.Adj u e.1 := (mem_filter.mp he1f).2
      have h2' : G.Adj u e.2 := (mem_filter.mp he2f).2
      exact hU_atmost1 u hu e (mem_singleton_self e) ⟨h1', h2'⟩
  have hMne : M.Nonempty := card_pos.mp (by omega)
  -- Helper: augmenting path of length 3 impossible
  have hno_aug3 : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → ∀ e ∈ M, ¬ (G.Adj u₁ e.1 ∧ G.Adj u₂ e.2) := by
    intro u₁ hu₁ u₂ hu₂ hu12 e he ⟨h1, h2⟩
    let M' : Finset (V × V) := insert (u₁, e.1) (insert (u₂, e.2) (M.erase e))
    have hdisj_er : ∀ f ∈ M.erase e, Disjoint ({u₁, e.1} : Finset V) {f.1, f.2} ∧
        Disjoint ({u₂, e.2} : Finset V) {f.1, f.2} := by
      intro f hf
      have hfM : f ∈ M := mem_of_mem_erase hf
      have hfe : e ≠ f := (ne_of_mem_erase hf).symm
      have hef := hM.2 e he f hfM hfe
      constructor <;> rw [disjoint_left] <;> intro x hx1 hx2
      · simp only [mem_insert, mem_singleton] at hx1
        rcases hx1 with rfl | rfl
        · exact (mem_sdiff.mp hu₁).2 (mem_biUnion.mpr ⟨f, hfM, hx2⟩)
        · exact disjoint_left.mp hef (by simp) hx2
      · simp only [mem_insert, mem_singleton] at hx1
        rcases hx1 with rfl | rfl
        · exact (mem_sdiff.mp hu₂).2 (mem_biUnion.mpr ⟨f, hfM, hx2⟩)
        · exact disjoint_left.mp hef (by simp) hx2
    have hdisj12 : Disjoint ({u₁, e.1} : Finset V) {u₂, e.2} := by
      rw [disj_pair_iff]
      refine ⟨hu12, ?_, ?_, (hM.1 e he).2.2.ne⟩
      · intro h; exact (mem_sdiff.mp hu₁).2 (h ▸ mem_biUnion.mpr ⟨e, he, by simp⟩)
      · intro h; exact (mem_sdiff.mp hu₂).2 (h ▸ mem_biUnion.mpr ⟨e, he, by simp⟩)
    have hM' : IsLinkMatching G A M' := by
      refine ⟨?_, ?_⟩
      · intro f hf
        rcases mem_insert.mp hf with rfl | hf1
        · exact ⟨(mem_sdiff.mp hu₁).1, (hM.1 e he).1, h1⟩
        · rcases mem_insert.mp hf1 with rfl | hf2
          · exact ⟨(mem_sdiff.mp hu₂).1, (hM.1 e he).2.1, h2⟩
          · exact hM.1 f (mem_of_mem_erase hf2)
      · intro f₁ hf₁ f₂ hf₂ hne
        rcases mem_insert.mp hf₁ with rfl | hf₁'
        · rcases mem_insert.mp hf₂ with rfl | hf₂'
          · exact absurd rfl hne
          · rcases mem_insert.mp hf₂' with rfl | hf₂''
            · exact hdisj12
            · exact (hdisj_er f₂ hf₂'').1
        · rcases mem_insert.mp hf₁' with rfl | hf₁''
          · rcases mem_insert.mp hf₂ with rfl | hf₂'
            · exact hdisj12.symm
            · rcases mem_insert.mp hf₂' with rfl | hf₂''
              · exact absurd rfl hne
              · exact (hdisj_er f₂ hf₂'').2
          · rcases mem_insert.mp hf₂ with rfl | hf₂'
            · exact (hdisj_er f₁ hf₁'').1.symm
            · rcases mem_insert.mp hf₂' with rfl | hf₂''
              · exact (hdisj_er f₁ hf₁'').2.symm
              · exact hM.2 f₁ (mem_of_mem_erase hf₁'') f₂ (mem_of_mem_erase hf₂'') hne
    have hnot2 : (u₂, e.2) ∉ M.erase e := by
      intro hmem
      exact (mem_sdiff.mp hu₂).2 (mem_biUnion.mpr ⟨(u₂, e.2), mem_of_mem_erase hmem, by simp⟩)
    have hnot1 : (u₁, e.1) ∉ insert (u₂, e.2) (M.erase e) := by
      intro hmem
      rcases mem_insert.mp hmem with h | h
      · exact hu12 (Prod.mk.inj h).1
      · exact (mem_sdiff.mp hu₁).2 (mem_biUnion.mpr ⟨(u₁, e.1), mem_of_mem_erase h, by simp⟩)
    have hcard : M'.card = M.card + 1 := by
      dsimp only [M']
      rw [card_insert_of_notMem hnot1, card_insert_of_notMem hnot2, card_erase_of_mem he]
      omega
    have := hM_le M' hM'
    omega
  -- Now case split on (M.card, U.card) with 2 ≤ M.card and 2 * M.card + U.card = A.card ≤ 8
  have hMle4 : M.card ≤ 4 := by omega
  -- Helper: extract 2, 3, or 4 edges from M
  interval_cases hMc : M.card
  · -- Case M.card = 2 (A.card ∈ {4, 5, 6, 7, 8})
    rcases card_eq_two.mp hMc with ⟨e₁, e₂, he12, hMeq⟩
    have he1M : e₁ ∈ M := by rw [hMeq]; simp
    have he2M : e₂ ∈ M := by rw [hMeq]; simp
    have hd12 : Disjoint ({e₁.1, e₁.2} : Finset V) {e₂.1, e₂.2} := hM.2 e₁ he1M e₂ he2M he12
    rcases Nat.eq_zero_or_pos U.card with hU0 | hUpos
    · -- M.card = 2, U.card = 0 => A.card = 4
      obtain ⟨x, hx⟩ := hAne
      have := hdeg_lt hMne x hx
      have := hdeg2 x hx
      omega
    · -- U.Nonempty; every u ∈ U hits exactly one endpoint of e₁ and one of e₂
      have hU_hits : ∀ u ∈ U, (G.Adj u e₁.1 ∨ G.Adj u e₁.2) ∧ (G.Adj u e₂.1 ∨ G.Adj u e₂.2) := by
        intro u hu
        have hdu := hdeg2 u (mem_sdiff.mp hu).1
        have hsub : A.filter (G.Adj u) ⊆ {e₁.1, e₁.2, e₂.1, e₂.2} := by
          intro w hw
          obtain ⟨hwA, huw⟩ := mem_filter.mp hw
          have hwVM : w ∈ VM := by
            by_contra hnot
            exact hUindep u hu w (mem_sdiff.mpr ⟨hwA, hnot⟩) huw
          simp only [VM, hMeq, mem_biUnion, mem_insert, mem_singleton] at hwVM ⊢
          rcases hwVM with ⟨e, rfl | rfl, rfl | rfl⟩ <;> simp
        have h1 : G.Adj u e₁.1 ∨ G.Adj u e₁.2 := by
          by_contra hnone
          push Not at hnone
          have hsub2 : A.filter (G.Adj u) ⊆ {e₂.1, e₂.2} := by
            intro w hw
            have hmem := hsub hw
            have huw := (mem_filter.mp hw).2
            simp only [mem_insert, mem_singleton] at hmem ⊢
            rcases hmem with rfl | rfl | rfl | rfl
            · exact absurd huw hnone.1
            · exact absurd huw hnone.2
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hcard := card_le_card hsub2
          have hpair : ({e₂.1, e₂.2} : Finset V).card = 2 := card_pair (hM.1 e₂ he2M).2.2.ne
          have heq : A.filter (G.Adj u) = {e₂.1, e₂.2} := eq_of_subset_of_card_le hsub2 (by omega)
          have hf1 : e₂.1 ∈ A.filter (G.Adj u) := by rw [heq]; simp
          have hf2 : e₂.2 ∈ A.filter (G.Adj u) := by rw [heq]; simp
          exact hU_atmost1 u hu e₂ he2M ⟨(mem_filter.mp hf1).2, (mem_filter.mp hf2).2⟩
        have h2 : G.Adj u e₂.1 ∨ G.Adj u e₂.2 := by
          by_contra hnone
          push Not at hnone
          have hsub1 : A.filter (G.Adj u) ⊆ {e₁.1, e₁.2} := by
            intro w hw
            have hmem := hsub hw
            have huw := (mem_filter.mp hw).2
            simp only [mem_insert, mem_singleton] at hmem ⊢
            rcases hmem with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd huw hnone.1
            · exact absurd huw hnone.2
          have hcard := card_le_card hsub1
          have hpair : ({e₁.1, e₁.2} : Finset V).card = 2 := card_pair (hM.1 e₁ he1M).2.2.ne
          have heq : A.filter (G.Adj u) = {e₁.1, e₁.2} := eq_of_subset_of_card_le hsub1 (by omega)
          have hf1 : e₁.1 ∈ A.filter (G.Adj u) := by rw [heq]; simp
          have hf2 : e₁.2 ∈ A.filter (G.Adj u) := by rw [heq]; simp
          exact hU_atmost1 u hu e₁ he1M ⟨(mem_filter.mp hf1).2, (mem_filter.mp hf2).2⟩
        exact ⟨h1, h2⟩
      -- Orient e₁ = (a₁, b₁), e₂ = (a₂, b₂) using an element u₀ ∈ U
      obtain ⟨u₀, hu₀⟩ := card_pos.mp hUpos
      obtain ⟨h01, h02⟩ := hU_hits u₀ hu₀
      have horient : ∀ (a₁ b₁ a₂ b₂ : V),
          ({a₁, b₁} : Finset V) = {e₁.1, e₁.2} → ({a₂, b₂} : Finset V) = {e₂.1, e₂.2} →
          a₁ ∈ A → b₁ ∈ A → G.Adj a₁ b₁ → a₂ ∈ A → b₂ ∈ A → G.Adj a₂ b₂ →
          G.Adj u₀ a₁ → G.Adj u₀ a₂ → False := by
        intro a₁ b₁ a₂ b₂ hset1 hset2 ha₁ hb₁ hab₁ ha₂ hb₂ hab₂ hu0a1 hu0a2
        have hdisj_ab : Disjoint ({a₁, b₁} : Finset V) {a₂, b₂} := by
          rw [hset1, hset2]; exact hd12
        have h_u_not_ab : ∀ u ∈ U, u ∉ ({a₁, b₁} : Finset V) ∧ u ∉ ({a₂, b₂} : Finset V) := by
          intro u hu
          refine ⟨fun h => (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨e₁, he1M, hset1 ▸ h⟩),
                  fun h => (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨e₂, he2M, hset2 ▸ h⟩)⟩
        have hu0b1 : ¬ G.Adj u₀ b₁ := fun h => htf u₀ (mem_sdiff.mp hu₀).1 a₁ ha₁ b₁ hb₁ hu0a1 hab₁ h
        have hu0b2 : ¬ G.Adj u₀ b₂ := fun h => htf u₀ (mem_sdiff.mp hu₀).1 a₂ ha₂ b₂ hb₂ hu0a2 hab₂ h
        by_cases hU1 : U.card = 1
        · -- A.card = 5, U = {u₀}
          have hIsub : ({u₀, b₁, b₂} : Finset V) ⊆ A := by
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact (mem_sdiff.mp hu₀).1
            · exact hb₁
            · exact hb₂
          have hIcard : ({u₀, b₁, b₂} : Finset V).card = 3 := by
            have h1 : u₀ ≠ b₁ := fun h => (h_u_not_ab u₀ hu₀).1 (by simp [h])
            have h2 : u₀ ≠ b₂ := fun h => (h_u_not_ab u₀ hu₀).2 (by simp [h])
            have h3 : b₁ ≠ b₂ := (disj_pair_iff.mp hdisj_ab).2.2.2
            rw [card_insert_of_notMem, card_pair h3]
            simp [h1, h2]
          by_cases hb12 : G.Adj b₁ b₂
          · -- M' = {(u₀, a₁), (b₁, b₂)}, I = {u₀, b₁, b₂}
            have hdisj' : Disjoint ({u₀, a₁} : Finset V) {b₁, b₂} := by
              rw [disj_pair_iff]
              exact ⟨fun h => (h_u_not_ab u₀ hu₀).1 (by simp [h]),
                     fun h => (h_u_not_ab u₀ hu₀).2 (by simp [h]),
                     hab₁.ne, (disj_pair_iff.mp hdisj_ab).2.1⟩
            let M' : Finset (V × V) := {(u₀, a₁), (b₁, b₂)}
            have hM' : IsLinkMatching G A M' :=
              isLinkMatching_pair G A (mem_sdiff.mp hu₀).1 ha₁ hu0a1 hb₁ hb₂ hb12 hdisj'
            have hM'card : M'.card = 2 := card_pair_edges hdisj'
            refine cert_of_matching_indep G v A hA hno M' (card_pos.mp (by omega)) hM'
              {u₀, b₁, b₂} hIsub (by omega) ?_
            intro x hx y hy hxy
            simp only [mem_insert, mem_singleton] at hx hy
            rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at hxy ⊢
            all_goals first
              | exact absurd hxy (G.loopless.irrefl _)
              | exact absurd hxy hu0b1
              | exact absurd hxy.symm hu0b1
              | exact absurd hxy hu0b2
              | exact absurd hxy.symm hu0b2
              | (exact mem_image.mpr ⟨(b₁, b₂), by simp [M'], rfl⟩)
              | (exact mem_image.mpr ⟨(b₁, b₂), by simp [M'], Sym2.eq_swap⟩)
          · -- I = {u₀, b₁, b₂} is independent
            refine cert_of_matching_indep G v A hA hno M hMne hM {u₀, b₁, b₂} hIsub (by omega) ?_
            intro x hx y hy hxy
            simp only [mem_insert, mem_singleton] at hx hy
            rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at hxy ⊢
            all_goals first
              | exact absurd hxy (G.loopless.irrefl _)
              | exact absurd hxy hu0b1
              | exact absurd hxy.symm hu0b1
              | exact absurd hxy hu0b2
              | exact absurd hxy.symm hu0b2
              | exact absurd hxy hb12
              | exact absurd hxy.symm hb12
        · -- U.card ≥ 2: pick u₁ ≠ u₀ in U
          obtain ⟨u₁, hu₁, hu10⟩ := exists_mem_ne (by omega : 1 < U.card) u₀
          -- No u ∈ U can be adjacent to b₁ or b₂
          have hno_ub : ∀ u ∈ U, ¬ G.Adj u b₁ ∧ ¬ G.Adj u b₂ := by
            intro u hu
            constructor
            · intro hub1
              by_cases huu0 : u = u₀
              · exact hu0b1 (huu0 ▸ hub1)
              · rcases mem_insert.mp (hset1 ▸ (mem_insert_self a₁ {b₁})) with ha1e | ha1e
                · have hb1e : b₁ = e₁.2 := by
                    have hmem : b₁ ∈ ({e₁.1, e₁.2} : Finset V) := hset1 ▸ by simp
                    rcases mem_insert.mp hmem with h | h
                    · exact absurd (ha1e.trans h.symm) hab₁.ne
                    · exact mem_singleton.mp h
                  exact hno_aug3 u₀ hu₀ u hu (Ne.symm huu0) e₁ he1M
                    ⟨ha1e ▸ hu0a1, hb1e ▸ hub1⟩
                · have ha1e' : a₁ = e₁.2 := mem_singleton.mp ha1e
                  have hb1e : b₁ = e₁.1 := by
                    have hmem : b₁ ∈ ({e₁.1, e₁.2} : Finset V) := hset1 ▸ by simp
                    rcases mem_insert.mp hmem with h | h
                    · exact h
                    · exact absurd (ha1e'.trans (mem_singleton.mp h).symm) hab₁.ne
                  exact hno_aug3 u hu u₀ hu₀ huu0 e₁ he1M
                    ⟨hb1e ▸ hub1, ha1e' ▸ hu0a1⟩
            · intro hub2
              by_cases huu0 : u = u₀
              · exact hu0b2 (huu0 ▸ hub2)
              · rcases mem_insert.mp (hset2 ▸ (mem_insert_self a₂ {b₂})) with ha2e | ha2e
                · have hb2e : b₂ = e₂.2 := by
                    have hmem : b₂ ∈ ({e₂.1, e₂.2} : Finset V) := hset2 ▸ by simp
                    rcases mem_insert.mp hmem with h | h
                    · exact absurd (ha2e.trans h.symm) hab₂.ne
                    · exact mem_singleton.mp h
                  exact hno_aug3 u₀ hu₀ u hu (Ne.symm huu0) e₂ he2M
                    ⟨ha2e ▸ hu0a2, hb2e ▸ hub2⟩
                · have ha2e' : a₂ = e₂.2 := mem_singleton.mp ha2e
                  have hb2e : b₂ = e₂.1 := by
                    have hmem : b₂ ∈ ({e₂.1, e₂.2} : Finset V) := hset2 ▸ by simp
                    rcases mem_insert.mp hmem with h | h
                    · exact h
                    · exact absurd (ha2e'.trans (mem_singleton.mp h).symm) hab₂.ne
                  exact hno_aug3 u hu u₀ hu₀ huu0 e₂ he2M
                    ⟨hb2e ▸ hub2, ha2e' ▸ hu0a2⟩
          have hu1a2 : G.Adj u₁ a₂ := by
            have h2 := (hU_hits u₁ hu₁).2
            have ha2_or : e₂.1 = a₂ ∨ e₂.1 = b₂ := by
              have hmem : e₂.1 ∈ ({a₂, b₂} : Finset V) := hset2.symm ▸ by simp
              simpa using hmem
            have hb2_or : e₂.2 = a₂ ∨ e₂.2 = b₂ := by
              have hmem : e₂.2 ∈ ({a₂, b₂} : Finset V) := hset2.symm ▸ by simp
              simpa using hmem
            rcases h2 with h | h
            · rcases ha2_or with heq | heq
              · exact heq ▸ h
              · exact absurd (heq ▸ h) (hno_ub u₁ hu₁).2
            · rcases hb2_or with heq | heq
              · exact heq ▸ h
              · exact absurd (heq ▸ h) (hno_ub u₁ hu₁).2
          -- Also ¬ G.Adj b₁ b₂ (else augmenting path u₀ - a₁ - b₁ - b₂ - a₂ - u₁ gives matching of size 3!)
          have hb12 : ¬ G.Adj b₁ b₂ := by
            intro hadj
            have h12' : Disjoint ({u₀, a₁} : Finset V) {b₁, b₂} := by
              rw [disj_pair_iff]
              exact ⟨fun h => (h_u_not_ab u₀ hu₀).1 (by simp [h]),
                     fun h => (h_u_not_ab u₀ hu₀).2 (by simp [h]),
                     hab₁.ne, (disj_pair_iff.mp hdisj_ab).2.1⟩
            have h13' : Disjoint ({u₀, a₁} : Finset V) {a₂, u₁} := by
              rw [disj_pair_iff]
              exact ⟨fun h => (h_u_not_ab u₀ hu₀).2 (by simp [h]), hu10.symm,
                     (disj_pair_iff.mp hdisj_ab).1,
                     fun h => (h_u_not_ab u₁ hu₁).1 (by simp [h])⟩
            have h23' : Disjoint ({b₁, b₂} : Finset V) {a₂, u₁} := by
              rw [disj_pair_iff]
              exact ⟨(disj_pair_iff.mp hdisj_ab).2.2.1,
                     fun h => (h_u_not_ab u₁ hu₁).1 (by simp [h]),
                     hab₂.ne.symm, fun h => (h_u_not_ab u₁ hu₁).2 (by simp [h])⟩
            let M3 : Finset (V × V) := {(u₀, a₁), (b₁, b₂), (a₂, u₁)}
            have hM3 : IsLinkMatching G A M3 :=
              isLinkMatching_triple G A (mem_sdiff.mp hu₀).1 ha₁ hu0a1 hb₁ hb₂ hadj
                ha₂ (mem_sdiff.mp hu₁).1 hu1a2.symm h12' h13' h23'
            have hM3c : M3.card = 3 := card_triple_edges h12' h13' h23'
            have := hM_le M3 hM3
            omega
          -- I = insert b₁ (insert b₂ U) is an independent set of size U.card + 2 = A.card - 2
          let I : Finset V := insert b₁ (insert b₂ U)
          have hb2U : b₂ ∉ U := fun h => (h_u_not_ab b₂ h).2 (by simp)
          have hb1U : b₁ ∉ insert b₂ U := by
            intro h
            rcases mem_insert.mp h with h1 | h2
            · exact (disj_pair_iff.mp hdisj_ab).2.2.2 h1
            · exact (h_u_not_ab b₁ h2).1 (by simp)
          have hIcard : I.card = U.card + 2 := by
            dsimp only [I]
            rw [card_insert_of_notMem hb1U, card_insert_of_notMem hb2U]
          have hIsub : I ⊆ A := by
            intro x hx
            rcases mem_insert.mp hx with rfl | hx1
            · exact hb₁
            · rcases mem_insert.mp hx1 with rfl | hx2
              · exact hb₂
              · exact (mem_sdiff.mp hx2).1
          refine cert_of_matching_indep G v A hA hno M hMne hM I hIsub (by omega) ?_
          intro x hx y hy hxy
          rcases mem_insert.mp hx with rfl | hx1 <;> rcases mem_insert.mp hy with rfl | hy1
          · exact absurd hxy (G.loopless.irrefl _)
          · rcases mem_insert.mp hy1 with rfl | hy2
            · exact absurd hxy hb12
            · exact absurd hxy.symm (hno_ub y hy2).1
          · rcases mem_insert.mp hx1 with rfl | hx2
            · exact absurd hxy.symm hb12
            · exact absurd hxy (hno_ub x hx2).1
          · rcases mem_insert.mp hx1 with rfl | hx2 <;> rcases mem_insert.mp hy1 with rfl | hy2
            · exact absurd hxy (G.loopless.irrefl _)
            · exact absurd hxy.symm (hno_ub y hy2).2
            · exact absurd hxy (hno_ub x hx2).2
            · exact absurd hxy (hUindep x hx2 y hy2)
      rcases h01 with h1a | h1b <;> rcases h02 with h2a | h2b
      · exact horient e₁.1 e₁.2 e₂.1 e₂.2 rfl rfl (hM.1 e₁ he1M).1 (hM.1 e₁ he1M).2.1
          (hM.1 e₁ he1M).2.2 (hM.1 e₂ he2M).1 (hM.1 e₂ he2M).2.1 (hM.1 e₂ he2M).2.2 h1a h2a
      · exact horient e₁.1 e₁.2 e₂.2 e₂.1 rfl (pair_comm _ _) (hM.1 e₁ he1M).1 (hM.1 e₁ he1M).2.1
          (hM.1 e₁ he1M).2.2 (hM.1 e₂ he2M).2.1 (hM.1 e₂ he2M).1 (hM.1 e₂ he2M).2.2.symm h1a h2b
      · exact horient e₁.2 e₁.1 e₂.1 e₂.2 (pair_comm _ _) rfl (hM.1 e₁ he1M).2.1 (hM.1 e₁ he1M).1
          (hM.1 e₁ he1M).2.2.symm (hM.1 e₂ he2M).1 (hM.1 e₂ he2M).2.1 (hM.1 e₂ he2M).2.2 h1b h2a
      · exact horient e₁.2 e₁.1 e₂.2 e₂.1 (pair_comm _ _) (pair_comm _ _) (hM.1 e₁ he1M).2.1
          (hM.1 e₁ he1M).1 (hM.1 e₁ he1M).2.2.symm (hM.1 e₂ he2M).2.1 (hM.1 e₂ he2M).1
          (hM.1 e₂ he2M).2.2.symm h1b h2b
  · -- Case M.card = 3 (A.card ∈ {6, 7, 8}, U.card ∈ {0, 1, 2})
    have hUle2 : U.card ≤ 2 := by omega
    interval_cases hUc : U.card
    · -- M.card = 3, U.card = 0 => A.card = 6 (Ramsey R(3,3) = 6 gives indep set of size 3)
      obtain ⟨x, hx⟩ := hAne
      by_cases hdx : 3 ≤ (A.filter (G.Adj x)).card
      · have := hdeg_lt hMne x hx
        omega
      · let S : Finset V := (A.erase x) \ (A.filter (G.Adj x))
        have hSsub : S ⊆ A := (sdiff_subset.trans (erase_subset x A))
        have hScard : 3 ≤ S.card := by
          have hfx : A.filter (G.Adj x) ⊆ A.erase x := by
            intro y hy
            rw [mem_erase]
            exact ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
          have h1 : S.card = (A.erase x).card - (A.filter (G.Adj x)).card := card_sdiff_of_subset hfx
          have h2 := card_erase_of_mem hx
          have h3 : (A.filter (G.Adj x)).card ≤ (A.erase x).card := card_le_card hfx
          omega
        obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < S.card)
        have hna : ∀ u ∈ S, u ≠ x ∧ ¬ G.Adj x u := by
          intro u hu
          have h1 := mem_sdiff.mp hu
          exact ⟨(mem_erase.mp h1.1).1, fun hadj => h1.2 (mem_filter.mpr ⟨(mem_erase.mp h1.1).2, hadj⟩)⟩
        have hpair : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ¬ G.Adj p q := by
          by_cases h1 : G.Adj a b
          · by_cases h2 : G.Adj b c
            · exact ⟨a, ha, c, hc, hac, htf a (hSsub ha) b (hSsub hb) c (hSsub hc) h1 h2⟩
            · exact ⟨b, hb, c, hc, hbc, h2⟩
          · exact ⟨a, ha, b, hb, hab, h1⟩
        obtain ⟨p, hp, q, hq, hpq, hnpq⟩ := hpair
        have hIsub : ({x, p, q} : Finset V) ⊆ A := by
          intro u hu
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact hx
          · exact hSsub hp
          · exact hSsub hq
        have hIcard : ({x, p, q} : Finset V).card = 3 := by
          rw [card_insert_of_notMem, card_pair hpq]
          simp [(hna p hp).1.symm, (hna q hq).1.symm]
        refine cert_of_matching_indep G v A hA hno M hMne hM {x, p, q} hIsub (by omega) ?_
        intro u hu w hw huw
        simp only [mem_insert, mem_singleton] at hu hw
        rcases hu with hu | hu | hu <;> rcases hw with hw | hw | hw <;> rw [hu, hw] at huw ⊢
        all_goals first
          | exact absurd huw (G.loopless.irrefl _)
          | exact absurd huw (hna p hp).2
          | exact absurd huw.symm (hna p hp).2
          | exact absurd huw (hna q hq).2
          | exact absurd huw.symm (hna q hq).2
          | exact absurd huw hnpq
          | exact absurd huw.symm hnpq
    · -- M.card = 3, U.card = 1 => A.card = 7
      have hdeg_le3 : ∀ x ∈ A, (A.filter (G.Adj x)).card ≤ 3 := by
        intro x hx
        have := hdeg_lt hMne x hx
        omega
      rcases card_eq_three.mp hMc with ⟨e₁, e₂, e₃, he12, he13, he23, hMeq⟩
      obtain ⟨w, hUeq⟩ := card_eq_one.mp hUc
      have hwU : w ∈ U := hUeq ▸ mem_singleton_self w
      have hwA : w ∈ A := (mem_sdiff.mp hwU).1
      have he1M : e₁ ∈ M := by rw [hMeq]; simp
      have he2M : e₂ ∈ M := by rw [hMeq]; simp
      have he3M : e₃ ∈ M := by rw [hMeq]; simp
      have hd12 : Disjoint ({e₁.1, e₁.2} : Finset V) {e₂.1, e₂.2} := hM.2 e₁ he1M e₂ he2M he12
      have hd13 : Disjoint ({e₁.1, e₁.2} : Finset V) {e₃.1, e₃.2} := hM.2 e₁ he1M e₃ he3M he13
      have hd23 : Disjoint ({e₂.1, e₂.2} : Finset V) {e₃.1, e₃.2} := hM.2 e₂ he2M e₃ he3M he23
      -- w hits at least two of the three edges of M
      have hw_hits : (G.Adj w e₁.1 ∨ G.Adj w e₁.2) ∧ (G.Adj w e₂.1 ∨ G.Adj w e₂.2) ∨
          (G.Adj w e₁.1 ∨ G.Adj w e₁.2) ∧ (G.Adj w e₃.1 ∨ G.Adj w e₃.2) ∨
          (G.Adj w e₂.1 ∨ G.Adj w e₂.2) ∧ (G.Adj w e₃.1 ∨ G.Adj w e₃.2) := by
        by_contra hbad
        have hdw := hdeg2 w hwA
        -- At most one edge of M is hit by w, and w hits at most one vertex of each edge
        have hsub : ∀ x ∈ A.filter (G.Adj w),
            x = e₁.1 ∨ x = e₁.2 ∨ x = e₂.1 ∨ x = e₂.2 ∨ x = e₃.1 ∨ x = e₃.2 := by
          intro x hx
          have hxA := (mem_filter.mp hx).1
          have hwx := (mem_filter.mp hx).2
          have hxVM : x ∈ VM := by
            by_contra hnot
            exact hUindep w hwU x (mem_sdiff.mpr ⟨hxA, hnot⟩) hwx
          simp only [VM, hMeq, mem_biUnion, mem_insert, mem_singleton] at hxVM ⊢
          rcases hxVM with ⟨e, rfl | rfl | rfl, rfl | rfl⟩ <;> simp
        obtain ⟨x, hxf, y, hyf, hxy⟩ := one_lt_card.mp (by omega : 1 < (A.filter (G.Adj w)).card)
        have hwx := (mem_filter.mp hxf).2
        have hwy := (mem_filter.mp hyf).2
        rcases hsub x hxf with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hsub y hyf with h | h | h | h | h | h
        all_goals subst_vars
        all_goals first
          | exact absurd rfl hxy
          | exact hU_atmost1 w hwU e₁ he1M ⟨hwx, hwy⟩
          | exact hU_atmost1 w hwU e₁ he1M ⟨hwy, hwx⟩
          | exact hU_atmost1 w hwU e₂ he2M ⟨hwx, hwy⟩
          | exact hU_atmost1 w hwU e₂ he2M ⟨hwy, hwx⟩
          | exact hU_atmost1 w hwU e₃ he3M ⟨hwx, hwy⟩
          | exact hU_atmost1 w hwU e₃ he3M ⟨hwy, hwx⟩
          | exact hbad (Or.inl ⟨Or.inl hwx, Or.inl hwy⟩)
          | exact hbad (Or.inl ⟨Or.inl hwx, Or.inr hwy⟩)
          | exact hbad (Or.inl ⟨Or.inr hwx, Or.inl hwy⟩)
          | exact hbad (Or.inl ⟨Or.inr hwx, Or.inr hwy⟩)
          | exact hbad (Or.inl ⟨Or.inl hwy, Or.inl hwx⟩)
          | exact hbad (Or.inl ⟨Or.inl hwy, Or.inr hwx⟩)
          | exact hbad (Or.inl ⟨Or.inr hwy, Or.inl hwx⟩)
          | exact hbad (Or.inl ⟨Or.inr hwy, Or.inr hwx⟩)
          | exact hbad (Or.inr (Or.inl ⟨Or.inl hwx, Or.inl hwy⟩))
          | exact hbad (Or.inr (Or.inl ⟨Or.inl hwx, Or.inr hwy⟩))
          | exact hbad (Or.inr (Or.inl ⟨Or.inr hwx, Or.inl hwy⟩))
          | exact hbad (Or.inr (Or.inl ⟨Or.inr hwx, Or.inr hwy⟩))
          | exact hbad (Or.inr (Or.inl ⟨Or.inl hwy, Or.inl hwx⟩))
          | exact hbad (Or.inr (Or.inl ⟨Or.inl hwy, Or.inr hwx⟩))
          | exact hbad (Or.inr (Or.inl ⟨Or.inr hwy, Or.inl hwx⟩))
          | exact hbad (Or.inr (Or.inl ⟨Or.inr hwy, Or.inr hwx⟩))
          | exact hbad (Or.inr (Or.inr ⟨Or.inl hwx, Or.inl hwy⟩))
          | exact hbad (Or.inr (Or.inr ⟨Or.inl hwx, Or.inr hwy⟩))
          | exact hbad (Or.inr (Or.inr ⟨Or.inr hwx, Or.inl hwy⟩))
          | exact hbad (Or.inr (Or.inr ⟨Or.inr hwx, Or.inr hwy⟩))
          | exact hbad (Or.inr (Or.inr ⟨Or.inl hwy, Or.inl hwx⟩))
          | exact hbad (Or.inr (Or.inr ⟨Or.inl hwy, Or.inr hwx⟩))
          | exact hbad (Or.inr (Or.inr ⟨Or.inr hwy, Or.inl hwx⟩))
          | exact hbad (Or.inr (Or.inr ⟨Or.inr hwy, Or.inr hwx⟩))
      -- Unified symmetric handler for 3 oriented edges (a₁,b₁), (a₂,b₂), (a₃,b₃) with w ~ a₁, w ~ a₂
      have hsolve7 : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : V),
          a₁ ∈ A → b₁ ∈ A → G.Adj a₁ b₁ →
          a₂ ∈ A → b₂ ∈ A → G.Adj a₂ b₂ →
          a₃ ∈ A → b₃ ∈ A → G.Adj a₃ b₃ →
          Disjoint ({a₁, b₁} : Finset V) {a₂, b₂} →
          Disjoint ({a₁, b₁} : Finset V) {a₃, b₃} →
          Disjoint ({a₂, b₂} : Finset V) {a₃, b₃} →
          w ∉ ({a₁, b₁} : Finset V) → w ∉ ({a₂, b₂} : Finset V) → w ∉ ({a₃, b₃} : Finset V) →
          G.Adj w a₁ → G.Adj w a₂ → False := by
        intro a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hb₁ hab₁ ha₂ hb₂ hab₂ ha₃ hb₃ hab₃
          h12 h13 h23 hw1 hw2 hw3 hwa1 hwa2
        have hwb1 : ¬ G.Adj w b₁ := fun h => htf w hwA a₁ ha₁ b₁ hb₁ hwa1 hab₁ h
        have hwb2 : ¬ G.Adj w b₂ := fun h => htf w hwA a₂ ha₂ b₂ hb₂ hwa2 hab₂ h
        have ha1a2 : ¬ G.Adj a₁ a₂ := fun h => htf w hwA a₁ ha₁ a₂ ha₂ hwa1 h hwa2
        have hM3 : IsLinkMatching G A {(a₁, b₁), (a₂, b₂), (a₃, b₃)} :=
          isLinkMatching_triple G A ha₁ hb₁ hab₁ ha₂ hb₂ hab₂ ha₃ hb₃ hab₃ h12 h13 h23
        have hM3c : ({(a₁, b₁), (a₂, b₂), (a₃, b₃)} : Finset (V × V)).card = 3 :=
          card_triple_edges h12 h13 h23
        -- Sub-helper: solve when w ~ a₁, a₂, a₃
        have hcase3 : G.Adj w a₃ → False := by
          intro hwa3
          have hwb3 : ¬ G.Adj w b₃ := fun h => htf w hwA a₃ ha₃ b₃ hb₃ hwa3 hab₃ h
          have ha1a3 : ¬ G.Adj a₁ a₃ := fun h => htf w hwA a₁ ha₁ a₃ ha₃ hwa1 h hwa3
          have ha2a3 : ¬ G.Adj a₂ a₃ := fun h => htf w hwA a₂ ha₂ a₃ ha₃ hwa2 h hwa3
          -- Sub-helper for path b_x - b_y - b_z
          have hpath : ∀ (x₁ y₁ x₂ y₂ x₃ y₃ : V),
              x₁ ∈ A → y₁ ∈ A → G.Adj x₁ y₁ →
              x₂ ∈ A → y₂ ∈ A → G.Adj x₂ y₂ →
              x₃ ∈ A → y₃ ∈ A → G.Adj x₃ y₃ →
              Disjoint ({x₁, y₁} : Finset V) {x₂, y₂} →
              Disjoint ({x₁, y₁} : Finset V) {x₃, y₃} →
              Disjoint ({x₂, y₂} : Finset V) {x₃, y₃} →
              w ∉ ({x₁, y₁} : Finset V) → w ∉ ({x₂, y₂} : Finset V) → w ∉ ({x₃, y₃} : Finset V) →
              G.Adj w x₁ → G.Adj w x₂ → G.Adj w x₃ →
              G.Adj y₁ y₂ → G.Adj y₂ y₃ → False := by
            intro x₁ y₁ x₂ y₂ x₃ y₃ hx₁ hy₁ hxy₁ hx₂ hy₂ hxy₂ hx₃ hy₃ hxy₃
              d12 d13 d23 w1 w2 w3 wx1 wx2 wx3 hy12 hy23
            -- y₂ already has 3 neighbors x₂, y₁, y₃ in A, so y₂ is not adjacent to x₁ or x₃!
            have hny2 : ({x₂, y₁, y₃} : Finset V) ⊆ A.filter (G.Adj y₂) := by
              intro u hu
              simp only [mem_insert, mem_singleton] at hu
              rcases hu with rfl | rfl | rfl
              · exact mem_filter.mpr ⟨hx₂, hxy₂.symm⟩
              · exact mem_filter.mpr ⟨hy₁, hy12.symm⟩
              · exact mem_filter.mpr ⟨hy₃, hy23⟩
            have hc3 : ({x₂, y₁, y₃} : Finset V).card = 3 := by
              rw [card_insert_of_notMem, card_pair (disj_pair_iff.mp d13).2.2.2]
              simp [(disj_pair_iff.mp d12).2.2.1.symm, (disj_pair_iff.mp d23).2.1]
            have heq_ny2 : A.filter (G.Adj y₂) = {x₂, y₁, y₃} :=
              (eq_of_subset_of_card_le hny2 (by have := hdeg_le3 y₂ hy₂; omega)).symm
            have hy2x1 : ¬ G.Adj y₂ x₁ := by
              intro h
              have hmem : x₁ ∈ ({x₂, y₁, y₃} : Finset V) := heq_ny2 ▸ mem_filter.mpr ⟨hx₁, h⟩
              simp only [mem_insert, mem_singleton] at hmem
              rcases hmem with h1 | h2 | h3
              · exact (disj_pair_iff.mp d12).1 h1
              · exact hxy₁.ne h2
              · exact (disj_pair_iff.mp d13).2.1 h3
            have hy2x3 : ¬ G.Adj y₂ x₃ := by
              intro h
              have hmem : x₃ ∈ ({x₂, y₁, y₃} : Finset V) := heq_ny2 ▸ mem_filter.mpr ⟨hx₃, h⟩
              simp only [mem_insert, mem_singleton] at hmem
              rcases hmem with h1 | h2 | h3
              · exact (disj_pair_iff.mp d23).1 h1.symm
              · exact (disj_pair_iff.mp d13).2.2.1 h2.symm
              · exact hxy₃.ne h3
            have hIsub : ({x₁, x₂, x₃, y₂} : Finset V) ⊆ A := by
              intro u hu
              simp only [mem_insert, mem_singleton] at hu
              rcases hu with rfl | rfl | rfl | rfl <;> assumption
            have hIcard : ({x₁, x₂, x₃, y₂} : Finset V).card = 4 := by
              rw [card_insert_of_notMem, card_insert_of_notMem, card_pair (disj_pair_iff.mp d23).2.2.1.symm]
              · simp [(disj_pair_iff.mp d23).1, hxy₂.ne]
              · simp [(disj_pair_iff.mp d12).1, (disj_pair_iff.mp d13).1, (disj_pair_iff.mp d12).2.1]
            let M0 : Finset (V × V) := {(x₁, y₁), (x₂, y₂), (x₃, y₃)}
            have hM0 := isLinkMatching_triple G A hx₁ hy₁ hxy₁ hx₂ hy₂ hxy₂ hx₃ hy₃ hxy₃ d12 d13 d23
            have hM0c : M0.card = 3 := card_triple_edges d12 d13 d23
            refine cert_of_matching_indep G v A hA hno M0 (card_pos.mp (by omega)) hM0
              {x₁, x₂, x₃, y₂} hIsub (by omega) ?_
            intro p hp q hq hpq
            have h12' : ¬ G.Adj x₁ x₂ := fun h => htf w hwA x₁ hx₁ x₂ hx₂ wx1 h wx2
            have h13' : ¬ G.Adj x₁ x₃ := fun h => htf w hwA x₁ hx₁ x₃ hx₃ wx1 h wx3
            have h23' : ¬ G.Adj x₂ x₃ := fun h => htf w hwA x₂ hx₂ x₃ hx₃ wx2 h wx3
            simp only [mem_insert, mem_singleton] at hp hq
            rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq <;> rw [hp, hq] at hpq ⊢
            all_goals first
              | exact absurd hpq (G.loopless.irrefl _)
              | exact absurd hpq h12' | exact absurd hpq.symm h12'
              | exact absurd hpq h13' | exact absurd hpq.symm h13'
              | exact absurd hpq h23' | exact absurd hpq.symm h23'
              | exact absurd hpq hy2x1 | exact absurd hpq.symm hy2x1
              | exact absurd hpq hy2x3 | exact absurd hpq.symm hy2x3
              | exact mem_image.mpr ⟨(x₂, y₂), by simp [M0], rfl⟩
              | exact mem_image.mpr ⟨(x₂, y₂), by simp [M0], Sym2.eq_swap⟩
          -- Sub-helper for isolated edge y₁ ~ y₂ with y₃ non-adj to both y₁, y₂
          have hisol : ∀ (x₁ y₁ x₂ y₂ x₃ y₃ : V),
              x₁ ∈ A → y₁ ∈ A → G.Adj x₁ y₁ →
              x₂ ∈ A → y₂ ∈ A → G.Adj x₂ y₂ →
              x₃ ∈ A → y₃ ∈ A → G.Adj x₃ y₃ →
              Disjoint ({x₁, y₁} : Finset V) {x₂, y₂} →
              Disjoint ({x₁, y₁} : Finset V) {x₃, y₃} →
              Disjoint ({x₂, y₂} : Finset V) {x₃, y₃} →
              w ∉ ({x₁, y₁} : Finset V) → w ∉ ({x₂, y₂} : Finset V) → w ∉ ({x₃, y₃} : Finset V) →
              G.Adj w x₁ → ¬ G.Adj w y₁ → ¬ G.Adj w y₂ → ¬ G.Adj w y₃ →
              G.Adj y₁ y₂ → ¬ G.Adj y₁ y₃ → ¬ G.Adj y₂ y₃ → False := by
            intro x₁ y₁ x₂ y₂ x₃ y₃ hx₁ hy₁ hxy₁ hx₂ hy₂ hxy₂ hx₃ hy₃ hxy₃
              d12 d13 d23 w1 w2 w3 wx1 nwy1 nwy2 nwy3 hy12 ny13 ny23
            have hIsub : ({w, y₁, y₂, y₃} : Finset V) ⊆ A := by
              intro u hu
              simp only [mem_insert, mem_singleton] at hu
              rcases hu with rfl | rfl | rfl | rfl <;> assumption
            have hIcard : ({w, y₁, y₂, y₃} : Finset V).card = 4 := by
              rw [card_insert_of_notMem, card_insert_of_notMem, card_pair (disj_pair_iff.mp d23).2.2.2]
              · simp [(disj_pair_iff.mp d12).2.2.2, (disj_pair_iff.mp d13).2.2.2]
              · simp only [mem_insert, mem_singleton, not_or]
                exact ⟨fun h => w1 (by simp [h]), fun h => w2 (by simp [h]), fun h => w3 (by simp [h])⟩
            have e12 : Disjoint ({y₁, y₂} : Finset V) {w, x₁} := by
              rw [disj_pair_iff]
              exact ⟨fun h => w1 (by simp [h]), hxy₁.ne.symm,
                     fun h => w2 (by simp [h]), (disj_pair_iff.mp d12).2.1.symm⟩
            have e13 : Disjoint ({y₁, y₂} : Finset V) {x₃, y₃} := by
              rw [disj_pair_iff]
              exact ⟨(disj_pair_iff.mp d13).2.2.1, (disj_pair_iff.mp d13).2.2.2,
                     (disj_pair_iff.mp d23).2.2.1, (disj_pair_iff.mp d23).2.2.2⟩
            have e23 : Disjoint ({w, x₁} : Finset V) {x₃, y₃} := by
              rw [disj_pair_iff]
              exact ⟨fun h => w3 (by simp [h]), fun h => w3 (by simp [h]),
                     (disj_pair_iff.mp d13).1, (disj_pair_iff.mp d13).2.1⟩
            let M' : Finset (V × V) := {(y₁, y₂), (w, x₁), (x₃, y₃)}
            have hM' := isLinkMatching_triple G A hy₁ hy₂ hy12 hwA hx₁ wx1 hx₃ hy₃ hxy₃ e12 e13 e23
            have hM'c : M'.card = 3 := card_triple_edges e12 e13 e23
            refine cert_of_matching_indep G v A hA hno M' (card_pos.mp (by omega)) hM'
              {w, y₁, y₂, y₃} hIsub (by omega) ?_
            intro p hp q hq hpq
            simp only [mem_insert, mem_singleton] at hp hq
            rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq <;> rw [hp, hq] at hpq ⊢
            all_goals first
              | exact absurd hpq (G.loopless.irrefl _)
              | exact absurd hpq nwy1 | exact absurd hpq.symm nwy1
              | exact absurd hpq nwy2 | exact absurd hpq.symm nwy2
              | exact absurd hpq nwy3 | exact absurd hpq.symm nwy3
              | exact absurd hpq ny13 | exact absurd hpq.symm ny13
              | exact absurd hpq ny23 | exact absurd hpq.symm ny23
              | exact mem_image.mpr ⟨(y₁, y₂), by simp [M'], rfl⟩
              | exact mem_image.mpr ⟨(y₁, y₂), by simp [M'], Sym2.eq_swap⟩
          by_cases hb12 : G.Adj b₁ b₂
          · by_cases hb23 : G.Adj b₂ b₃
            · exact hpath a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hb₁ hab₁ ha₂ hb₂ hab₂ ha₃ hb₃ hab₃
                h12 h13 h23 hw1 hw2 hw3 hwa1 hwa2 hwa3 hb12 hb23
            · by_cases hb13 : G.Adj b₁ b₃
              · exact hpath a₂ b₂ a₁ b₁ a₃ b₃ ha₂ hb₂ hab₂ ha₁ hb₁ hab₁ ha₃ hb₃ hab₃
                  h12.symm h23 h13 hw2 hw1 hw3 hwa2 hwa1 hwa3 hb12.symm hb13
              · exact hisol a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hb₁ hab₁ ha₂ hb₂ hab₂ ha₃ hb₃ hab₃
                  h12 h13 h23 hw1 hw2 hw3 hwa1 hwb1 hwb2 hwb3 hb12 hb13 hb23
          · by_cases hb23 : G.Adj b₂ b₃
            · by_cases hb13 : G.Adj b₁ b₃
              · exact hpath a₁ b₁ a₃ b₃ a₂ b₂ ha₁ hb₁ hab₁ ha₃ hb₃ hab₃ ha₂ hb₂ hab₂
                  h13 h12 h23.symm hw1 hw3 hw2 hwa1 hwa3 hwa2 hb13 hb23.symm
              · exact hisol a₂ b₂ a₃ b₃ a₁ b₁ ha₂ hb₂ hab₂ ha₃ hb₃ hab₃ ha₁ hb₁ hab₁
                  h23 h12.symm h13.symm hw2 hw3 hw1 hwa2 hwb2 hwb3 hwb1 hb23 (fun h => hb12 h.symm)
                  (fun h => hb13 h.symm)
            · by_cases hb13 : G.Adj b₁ b₃
              · exact hisol a₁ b₁ a₃ b₃ a₂ b₂ ha₁ hb₁ hab₁ ha₃ hb₃ hab₃ ha₂ hb₂ hab₂
                  h13 h12 h23.symm hw1 hw3 hw2 hwa1 hwb1 hwb3 hwb2 hb13 hb12 (fun h => hb23 h.symm)
              · -- {w, b₁, b₂, b₃} is independent!
                have hIsub : ({w, b₁, b₂, b₃} : Finset V) ⊆ A := by
                  intro u hu
                  simp only [mem_insert, mem_singleton] at hu
                  rcases hu with rfl | rfl | rfl | rfl <;> assumption
                have hIcard : ({w, b₁, b₂, b₃} : Finset V).card = 4 := by
                  rw [card_insert_of_notMem, card_insert_of_notMem, card_pair (disj_pair_iff.mp h23).2.2.2]
                  · simp [(disj_pair_iff.mp h12).2.2.2, (disj_pair_iff.mp h13).2.2.2]
                  · simp only [mem_insert, mem_singleton, not_or]
                    exact ⟨fun h => hw1 (by simp [h]), fun h => hw2 (by simp [h]), fun h => hw3 (by simp [h])⟩
                refine cert_of_matching_indep G v A hA hno {(a₁, b₁), (a₂, b₂), (a₃, b₃)}
                  (card_pos.mp (by omega)) hM3 {w, b₁, b₂, b₃} hIsub (by omega) ?_
                intro p hp q hq hpq
                simp only [mem_insert, mem_singleton] at hp hq
                rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq <;> rw [hp, hq] at hpq ⊢
                all_goals first
                  | exact absurd hpq (G.loopless.irrefl _)
                  | exact absurd hpq hwb1 | exact absurd hpq.symm hwb1
                  | exact absurd hpq hwb2 | exact absurd hpq.symm hwb2
                  | exact absurd hpq hwb3 | exact absurd hpq.symm hwb3
                  | exact absurd hpq hb12 | exact absurd hpq.symm hb12
                  | exact absurd hpq hb13 | exact absurd hpq.symm hb13
                  | exact absurd hpq hb23 | exact absurd hpq.symm hb23
        by_cases hwa3 : G.Adj w a₃
        · exact hcase3 hwa3
        · by_cases hwb3 : G.Adj w b₃
          · -- Swap a₃ and b₃
            have h13' : Disjoint ({a₁, b₁} : Finset V) {b₃, a₃} := (pair_comm a₃ b₃) ▸ h13
            have h23' : Disjoint ({a₂, b₂} : Finset V) {b₃, a₃} := (pair_comm a₃ b₃) ▸ h23
            have hw3' : w ∉ ({b₃, a₃} : Finset V) := (pair_comm a₃ b₃) ▸ hw3
            have hM3' := isLinkMatching_triple G A ha₁ hb₁ hab₁ ha₂ hb₂ hab₂ hb₃ ha₃ hab₃.symm h12 h13' h23'
            have hM3'c : ({(a₁, b₁), (a₂, b₂), (b₃, a₃)} : Finset (V × V)).card = 3 := card_triple_edges h12 h13' h23'
            -- Reuse the same logic via a clean helper or direct call? We already have hcase3!
            -- Wait: hcase3 used fixed a₃, b₃. So just handle deg(w)=2 directly below when ¬G.Adj w a₃ ∧ ¬G.Adj w b₃,
            -- and for G.Adj w b₃ just do the 1-line check by factoring out hcase3 above? Even simpler:
            -- Wait, hcase3 is inside hsolve7! Instead we can handle G.Adj w b₃ symmetrically below by making hcase3 take (x₃, y₃)!
            have hwa3' : G.Adj w b₃ := hwb3
            have hwa3_no : ¬ G.Adj w a₃ := hwa3
            -- Directly run the degree-3 check with (a₃, b₃) swapped to (b₃, a₃):
            have hpath3 : ∀ (x₁ y₁ x₂ y₂ x₃ y₃ : V),
                x₁ ∈ A → y₁ ∈ A → G.Adj x₁ y₁ →
                x₂ ∈ A → y₂ ∈ A → G.Adj x₂ y₂ →
                x₃ ∈ A → y₃ ∈ A → G.Adj x₃ y₃ →
                Disjoint ({x₁, y₁} : Finset V) {x₂, y₂} →
                Disjoint ({x₁, y₁} : Finset V) {x₃, y₃} →
                Disjoint ({x₂, y₂} : Finset V) {x₃, y₃} →
                G.Adj w x₁ → G.Adj w x₂ → G.Adj w x₃ →
                G.Adj y₁ y₂ → G.Adj y₂ y₃ → False := by
              intro x₁ y₁ x₂ y₂ x₃ y₃ hx₁ hy₁ hxy₁ hx₂ hy₂ hxy₂ hx₃ hy₃ hxy₃
                d12 d13 d23 wx1 wx2 wx3 hy12 hy23
              have hny2 : ({x₂, y₁, y₃} : Finset V) ⊆ A.filter (G.Adj y₂) := by
                intro u hu
                simp only [mem_insert, mem_singleton] at hu
                rcases hu with rfl | rfl | rfl
                · exact mem_filter.mpr ⟨hx₂, hxy₂.symm⟩
                · exact mem_filter.mpr ⟨hy₁, hy12.symm⟩
                · exact mem_filter.mpr ⟨hy₃, hy23⟩
              have hc3 : ({x₂, y₁, y₃} : Finset V).card = 3 := by
                rw [card_insert_of_notMem, card_pair (disj_pair_iff.mp d13).2.2.2]
                simp [(disj_pair_iff.mp d12).2.2.1.symm, (disj_pair_iff.mp d23).2.1]
              have heq_ny2 : A.filter (G.Adj y₂) = {x₂, y₁, y₃} :=
                (eq_of_subset_of_card_le hny2 (by have := hdeg_le3 y₂ hy₂; omega)).symm
              have hy2x1 : ¬ G.Adj y₂ x₁ := by
                intro h
                have hmem : x₁ ∈ ({x₂, y₁, y₃} : Finset V) := heq_ny2 ▸ mem_filter.mpr ⟨hx₁, h⟩
                simp only [mem_insert, mem_singleton] at hmem
                rcases hmem with h1 | h2 | h3
                · exact (disj_pair_iff.mp d12).1 h1
                · exact hxy₁.ne h2
                · exact (disj_pair_iff.mp d13).2.1 h3
              have hy2x3 : ¬ G.Adj y₂ x₃ := by
                intro h
                have hmem : x₃ ∈ ({x₂, y₁, y₃} : Finset V) := heq_ny2 ▸ mem_filter.mpr ⟨hx₃, h⟩
                simp only [mem_insert, mem_singleton] at hmem
                rcases hmem with h1 | h2 | h3
                · exact (disj_pair_iff.mp d23).1 h1.symm
                · exact (disj_pair_iff.mp d13).2.2.1 h2.symm
                · exact hxy₃.ne h3
              have hIsub : ({x₁, x₂, x₃, y₂} : Finset V) ⊆ A := by
                intro u hu
                simp only [mem_insert, mem_singleton] at hu
                rcases hu with rfl | rfl | rfl | rfl <;> assumption
              have hIcard : ({x₁, x₂, x₃, y₂} : Finset V).card = 4 := by
                rw [card_insert_of_notMem, card_insert_of_notMem, card_pair (disj_pair_iff.mp d23).2.2.1.symm]
                · simp [(disj_pair_iff.mp d23).1, hxy₂.ne]
                · simp [(disj_pair_iff.mp d12).1, (disj_pair_iff.mp d13).1, (disj_pair_iff.mp d12).2.1]
              let M0 : Finset (V × V) := {(x₁, y₁), (x₂, y₂), (x₃, y₃)}
              have hM0 := isLinkMatching_triple G A hx₁ hy₁ hxy₁ hx₂ hy₂ hxy₂ hx₃ hy₃ hxy₃ d12 d13 d23
              have hM0c : M0.card = 3 := card_triple_edges d12 d13 d23
              refine cert_of_matching_indep G v A hA hno M0 (card_pos.mp (by omega)) hM0
                {x₁, x₂, x₃, y₂} hIsub (by omega) ?_
              intro p hp q hq hpq
              have h12' : ¬ G.Adj x₁ x₂ := fun h => htf w hwA x₁ hx₁ x₂ hx₂ wx1 h wx2
              have h13' : ¬ G.Adj x₁ x₃ := fun h => htf w hwA x₁ hx₁ x₃ hx₃ wx1 h wx3
              have h23' : ¬ G.Adj x₂ x₃ := fun h => htf w hwA x₂ hx₂ x₃ hx₃ wx2 h wx3
              simp only [mem_insert, mem_singleton] at hp hq
              rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq <;> rw [hp, hq] at hpq ⊢
              all_goals first
                | exact absurd hpq (G.loopless.irrefl _)
                | exact absurd hpq h12' | exact absurd hpq.symm h12'
                | exact absurd hpq h13' | exact absurd hpq.symm h13'
                | exact absurd hpq h23' | exact absurd hpq.symm h23'
                | exact absurd hpq hy2x1 | exact absurd hpq.symm hy2x1
                | exact absurd hpq hy2x3 | exact absurd hpq.symm hy2x3
                | exact mem_image.mpr ⟨(x₂, y₂), by simp [M0], rfl⟩
                | exact mem_image.mpr ⟨(x₂, y₂), by simp [M0], Sym2.eq_swap⟩
            have hisol3 : ∀ (x₁ y₁ x₂ y₂ x₃ y₃ : V),
                x₁ ∈ A → y₁ ∈ A → G.Adj x₁ y₁ →
                x₂ ∈ A → y₂ ∈ A → G.Adj x₂ y₂ →
                x₃ ∈ A → y₃ ∈ A → G.Adj x₃ y₃ →
                Disjoint ({x₁, y₁} : Finset V) {x₂, y₂} →
                Disjoint ({x₁, y₁} : Finset V) {x₃, y₃} →
                Disjoint ({x₂, y₂} : Finset V) {x₃, y₃} →
                w ∉ ({x₁, y₁} : Finset V) → w ∉ ({x₂, y₂} : Finset V) → w ∉ ({x₃, y₃} : Finset V) →
                G.Adj w x₁ → ¬ G.Adj w y₁ → ¬ G.Adj w y₂ → ¬ G.Adj w y₃ →
                G.Adj y₁ y₂ → ¬ G.Adj y₁ y₃ → ¬ G.Adj y₂ y₃ → False := by
              intro x₁ y₁ x₂ y₂ x₃ y₃ hx₁ hy₁ hxy₁ hx₂ hy₂ hxy₂ hx₃ hy₃ hxy₃
                d12 d13 d23 w1 w2 w3 wx1 nwy1 nwy2 nwy3 hy12 ny13 ny23
              have hIsub : ({w, y₁, y₂, y₃} : Finset V) ⊆ A := by
                intro u hu
                simp only [mem_insert, mem_singleton] at hu
                rcases hu with rfl | rfl | rfl | rfl <;> assumption
              have hIcard : ({w, y₁, y₂, y₃} : Finset V).card = 4 := by
                rw [card_insert_of_notMem, card_insert_of_notMem, card_pair (disj_pair_iff.mp d23).2.2.2]
                · simp [(disj_pair_iff.mp d12).2.2.2, (disj_pair_iff.mp d13).2.2.2]
                · simp only [mem_insert, mem_singleton, not_or]
                  exact ⟨fun h => w1 (by simp [h]), fun h => w2 (by simp [h]), fun h => w3 (by simp [h])⟩
              have e12 : Disjoint ({y₁, y₂} : Finset V) {w, x₁} := by
                rw [disj_pair_iff]
                exact ⟨fun h => w1 (by simp [h]), hxy₁.ne.symm,
                       fun h => w2 (by simp [h]), (disj_pair_iff.mp d12).2.1.symm⟩
              have e13 : Disjoint ({y₁, y₂} : Finset V) {x₃, y₃} := by
                rw [disj_pair_iff]
                exact ⟨(disj_pair_iff.mp d13).2.2.1, (disj_pair_iff.mp d13).2.2.2,
                       (disj_pair_iff.mp d23).2.2.1, (disj_pair_iff.mp d23).2.2.2⟩
              have e23 : Disjoint ({w, x₁} : Finset V) {x₃, y₃} := by
                rw [disj_pair_iff]
                exact ⟨fun h => w3 (by simp [h]), fun h => w3 (by simp [h]),
                       (disj_pair_iff.mp d13).1, (disj_pair_iff.mp d13).2.1⟩
              let M' : Finset (V × V) := {(y₁, y₂), (w, x₁), (x₃, y₃)}
              have hM' := isLinkMatching_triple G A hy₁ hy₂ hy12 hwA hx₁ wx1 hx₃ hy₃ hxy₃ e12 e13 e23
              have hM'c : M'.card = 3 := card_triple_edges e12 e13 e23
              refine cert_of_matching_indep G v A hA hno M' (card_pos.mp (by omega)) hM'
                {w, y₁, y₂, y₃} hIsub (by omega) ?_
              intro p hp q hq hpq
              simp only [mem_insert, mem_singleton] at hp hq
              rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq <;> rw [hp, hq] at hpq ⊢
              all_goals first
                | exact absurd hpq (G.loopless.irrefl _)
                | exact absurd hpq nwy1 | exact absurd hpq.symm nwy1
                | exact absurd hpq nwy2 | exact absurd hpq.symm nwy2
                | exact absurd hpq nwy3 | exact absurd hpq.symm nwy3
                | exact absurd hpq ny13 | exact absurd hpq.symm ny13
                | exact absurd hpq ny23 | exact absurd hpq.symm ny23
                | exact mem_image.mpr ⟨(y₁, y₂), by simp [M'], rfl⟩
                | exact mem_image.mpr ⟨(y₁, y₂), by simp [M'], Sym2.eq_swap⟩
            by_cases hb12 : G.Adj b₁ b₂
            · by_cases hb2a3 : G.Adj b₂ a₃
              · exact hpath3 a₁ b₁ a₂ b₂ b₃ a₃ ha₁ hb₁ hab₁ ha₂ hb₂ hab₂ hb₃ ha₃ hab₃.symm
                  h12 h13' h23' hwa1 hwa2 hwa3' hb12 hb2a3
              · by_cases hb1a3 : G.Adj b₁ a₃
                · exact hpath3 a₂ b₂ a₁ b₁ b₃ a₃ ha₂ hb₂ hab₂ ha₁ hb₁ hab₁ hb₃ ha₃ hab₃.symm
                    h12.symm h23' h13' hwa2 hwa1 hwa3' hb12.symm hb1a3
                · exact hisol3 a₁ b₁ a₂ b₂ b₃ a₃ ha₁ hb₁ hab₁ ha₂ hb₂ hab₂ hb₃ ha₃ hab₃.symm
                    h12 h13' h23' hw1 hw2 hw3' hwa1 hwb1 hwb2 hwa3_no hb12 hb1a3 hb2a3
            · by_cases hb2a3 : G.Adj b₂ a₃
              · by_cases hb1a3 : G.Adj b₁ a₃
                · exact hpath3 a₁ b₁ b₃ a₃ a₂ b₂ ha₁ hb₁ hab₁ hb₃ ha₃ hab₃.symm ha₂ hb₂ hab₂
                    h13' h12 h23'.symm hwa1 hwa3' hwa2 hb1a3 hb2a3.symm
                · exact hisol3 a₂ b₂ b₃ a₃ a₁ b₁ ha₂ hb₂ hab₂ hb₃ ha₃ hab₃.symm ha₁ hb₁ hab₁
                    h23' h12.symm h13'.symm hw2 hw3' hw1 hwa2 hwb2 hwa3_no hwb1 hb2a3
                    (fun h => hb12 h.symm) (fun h => hb1a3 h.symm)
              · by_cases hb1a3 : G.Adj b₁ a₃
                · exact hisol3 a₁ b₁ b₃ a₃ a₂ b₂ ha₁ hb₁ hab₁ hb₃ ha₃ hab₃.symm ha₂ hb₂ hab₂
                    h13' h12 h23'.symm hw1 hw3' hw2 hwa1 hwb1 hwa3_no hwb2 hb1a3 hb12
                    (fun h => hb2a3 h.symm)
                · have hIsub : ({w, b₁, b₂, a₃} : Finset V) ⊆ A := by
                    intro u hu
                    simp only [mem_insert, mem_singleton] at hu
                    rcases hu with rfl | rfl | rfl | rfl <;> assumption
                  have hIcard : ({w, b₁, b₂, a₃} : Finset V).card = 4 := by
                    rw [card_insert_of_notMem, card_insert_of_notMem,
                      card_pair (disj_pair_iff.mp h23').2.2.2]
                    · simp [(disj_pair_iff.mp h12).2.2.2, (disj_pair_iff.mp h13').2.2.2]
                    · simp only [mem_insert, mem_singleton, not_or]
                      exact ⟨fun h => hw1 (by simp [h]), fun h => hw2 (by simp [h]), fun h => hw3' (by simp [h])⟩
                  refine cert_of_matching_indep G v A hA hno {(a₁, b₁), (a₂, b₂), (b₃, a₃)}
                    (card_pos.mp (by omega)) hM3' {w, b₁, b₂, a₃} hIsub (by omega) ?_
                  intro p hp q hq hpq
                  simp only [mem_insert, mem_singleton] at hp hq
                  rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq <;> rw [hp, hq] at hpq ⊢
                  all_goals first
                    | exact absurd hpq (G.loopless.irrefl _)
                    | exact absurd hpq hwb1 | exact absurd hpq.symm hwb1
                    | exact absurd hpq hwb2 | exact absurd hpq.symm hwb2
                    | exact absurd hpq hwa3_no | exact absurd hpq.symm hwa3_no
                    | exact absurd hpq hb12 | exact absurd hpq.symm hb12
                    | exact absurd hpq hb1a3 | exact absurd hpq.symm hb1a3
                    | exact absurd hpq hb2a3 | exact absurd hpq.symm hb2a3
          · -- Subcase 7B: ¬ G.Adj w a₃ ∧ ¬ G.Adj w b₃!
            -- Helper when a₃ (or b₃) has no edge to {b₁, b₂}
            have hfree_end : ∀ (z₃ o₃ : V), z₃ ∈ A → o₃ ∈ A → G.Adj z₃ o₃ →
                Disjoint ({a₁, b₁} : Finset V) {z₃, o₃} →
                Disjoint ({a₂, b₂} : Finset V) {z₃, o₃} →
                w ∉ ({z₃, o₃} : Finset V) →
                ¬ G.Adj w z₃ → ¬ G.Adj b₁ z₃ → ¬ G.Adj b₂ z₃ → False := by
              intro z₃ o₃ hz₃ ho₃ hzo d13 d23 hwz hnwz hnb1z hnb2z
              have hIsub : ({w, b₁, b₂, z₃} : Finset V) ⊆ A := by
                intro u hu
                simp only [mem_insert, mem_singleton] at hu
                rcases hu with rfl | rfl | rfl | rfl <;> assumption
              have hIcard : ({w, b₁, b₂, z₃} : Finset V).card = 4 := by
                rw [card_insert_of_notMem, card_insert_of_notMem,
                  card_pair (disj_pair_iff.mp d23).2.2.1]
                · simp [(disj_pair_iff.mp h12).2.2.2, (disj_pair_iff.mp d13).2.2.1]
                · simp only [mem_insert, mem_singleton, not_or]
                  exact ⟨fun h => hw1 (by simp [h]), fun h => hw2 (by simp [h]), fun h => hwz (by simp [h])⟩
              by_cases hb12 : G.Adj b₁ b₂
              · have e12 : Disjoint ({b₁, b₂} : Finset V) {w, a₁} := by
                  rw [disj_pair_iff]
                  exact ⟨fun h => hw1 (by simp [h]), hab₁.ne.symm,
                         fun h => hw2 (by simp [h]), (disj_pair_iff.mp h12).2.1.symm⟩
                have e13 : Disjoint ({b₁, b₂} : Finset V) {z₃, o₃} := by
                  rw [disj_pair_iff]
                  exact ⟨(disj_pair_iff.mp d13).2.2.1, (disj_pair_iff.mp d13).2.2.2,
                         (disj_pair_iff.mp d23).2.2.1, (disj_pair_iff.mp d23).2.2.2⟩
                have e23 : Disjoint ({w, a₁} : Finset V) {z₃, o₃} := by
                  rw [disj_pair_iff]
                  exact ⟨fun h => hwz (by simp [h]), fun h => hwz (by simp [h]),
                         (disj_pair_iff.mp d13).1, (disj_pair_iff.mp d13).2.1⟩
                let M' : Finset (V × V) := {(b₁, b₂), (w, a₁), (z₃, o₃)}
                have hM' := isLinkMatching_triple G A hb₁ hb₂ hb12 hwA ha₁ hwa1 hz₃ ho₃ hzo e12 e13 e23
                have hM'c : M'.card = 3 := card_triple_edges e12 e13 e23
                refine cert_of_matching_indep G v A hA hno M' (card_pos.mp (by omega)) hM'
                  {w, b₁, b₂, z₃} hIsub (by omega) ?_
                intro p hp q hq hpq
                simp only [mem_insert, mem_singleton] at hp hq
                rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq <;> rw [hp, hq] at hpq ⊢
                all_goals first
                  | exact absurd hpq (G.loopless.irrefl _)
                  | exact absurd hpq hwb1 | exact absurd hpq.symm hwb1
                  | exact absurd hpq hwb2 | exact absurd hpq.symm hwb2
                  | exact absurd hpq hnwz | exact absurd hpq.symm hnwz
                  | exact absurd hpq hnb1z | exact absurd hpq.symm hnb1z
                  | exact absurd hpq hnb2z | exact absurd hpq.symm hnb2z
                  | exact mem_image.mpr ⟨(b₁, b₂), by simp [M'], rfl⟩
                  | exact mem_image.mpr ⟨(b₁, b₂), by simp [M'], Sym2.eq_swap⟩
              · let M0 : Finset (V × V) := {(a₁, b₁), (a₂, b₂), (z₃, o₃)}
                have hM0 := isLinkMatching_triple G A ha₁ hb₁ hab₁ ha₂ hb₂ hab₂ hz₃ ho₃ hzo h12 d13 d23
                have hM0c : M0.card = 3 := card_triple_edges h12 d13 d23
                refine cert_of_matching_indep G v A hA hno M0 (card_pos.mp (by omega)) hM0
                  {w, b₁, b₂, z₃} hIsub (by omega) ?_
                intro p hp q hq hpq
                simp only [mem_insert, mem_singleton] at hp hq
                rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq <;> rw [hp, hq] at hpq ⊢
                all_goals first
                  | exact absurd hpq (G.loopless.irrefl _)
                  | exact absurd hpq hwb1 | exact absurd hpq.symm hwb1
                  | exact absurd hpq hwb2 | exact absurd hpq.symm hwb2
                  | exact absurd hpq hnwz | exact absurd hpq.symm hnwz
                  | exact absurd hpq hb12 | exact absurd hpq.symm hb12
                  | exact absurd hpq hnb1z | exact absurd hpq.symm hnb1z
                  | exact absurd hpq hnb2z | exact absurd hpq.symm hnb2z
            -- Helper when b₁ ~ z₃ and b₂ ~ o₃ (with z₃ ~ o₃)
            have hcross : ∀ (z₃ o₃ : V), z₃ ∈ A → o₃ ∈ A → G.Adj z₃ o₃ →
                Disjoint ({a₁, b₁} : Finset V) {z₃, o₃} →
                Disjoint ({a₂, b₂} : Finset V) {z₃, o₃} →
                w ∉ ({z₃, o₃} : Finset V) →
                ¬ G.Adj w z₃ → ¬ G.Adj w o₃ →
                G.Adj b₁ z₃ → G.Adj b₂ o₃ → False := by
              intro z₃ o₃ hz₃ ho₃ hzo d13 d23 hwz hnwz hnwo hb1z hb2o
              have hnb1o : ¬ G.Adj b₁ o₃ := fun h => htf b₁ hb₁ z₃ hz₃ o₃ ho₃ hb1z hzo h
              have hnb2z : ¬ G.Adj b₂ z₃ := fun h => htf b₂ hb₂ o₃ ho₃ z₃ hz₃ hb2o hzo.symm h
              by_cases hb12 : G.Adj b₁ b₂
              · -- deg(b₁) ≤ 3 and N(b₁) ⊇ {a₁, b₂, z₃} => ¬ G.Adj b₁ a₂; also ¬ G.Adj a₂ o₃ (b₂ common nbr)!
                have hnb1 : ({a₁, b₂, z₃} : Finset V) ⊆ A.filter (G.Adj b₁) := by
                  intro u hu
                  simp only [mem_insert, mem_singleton] at hu
                  rcases hu with rfl | rfl | rfl
                  · exact mem_filter.mpr ⟨ha₁, hab₁.symm⟩
                  · exact mem_filter.mpr ⟨hb₂, hb12⟩
                  · exact mem_filter.mpr ⟨hz₃, hb1z⟩
                have hc3 : ({a₁, b₂, z₃} : Finset V).card = 3 := by
                  rw [card_insert_of_notMem, card_pair (disj_pair_iff.mp d23).2.2.1]
                  simp [(disj_pair_iff.mp h12).2.1, (disj_pair_iff.mp d13).1]
                have heq_nb1 : A.filter (G.Adj b₁) = {a₁, b₂, z₃} :=
                  (eq_of_subset_of_card_le hnb1 (by have := hdeg_le3 b₁ hb₁; omega)).symm
                have hb1a2 : ¬ G.Adj b₁ a₂ := by
                  intro h
                  have hmem : a₂ ∈ ({a₁, b₂, z₃} : Finset V) := heq_nb1 ▸ mem_filter.mpr ⟨ha₂, h⟩
                  simp only [mem_insert, mem_singleton] at hmem
                  rcases hmem with h1 | h2 | h3
                  · exact (disj_pair_iff.mp h12).1 h1.symm
                  · exact hab₂.ne h2
                  · exact (disj_pair_iff.mp d23).1 h3
                have ha2o : ¬ G.Adj a₂ o₃ := fun h => htf b₂ hb₂ a₂ ha₂ o₃ ho₃ hab₂.symm h hb2o
                -- I = {w, a₂, b₁, o₃} with M' = {(w, a₂), (a₁, b₁), (z₃, o₃)}!
                have hIsub : ({w, a₂, b₁, o₃} : Finset V) ⊆ A := by
                  intro u hu
                  simp only [mem_insert, mem_singleton] at hu
                  rcases hu with rfl | rfl | rfl | rfl <;> assumption
                have hIcard : ({w, a₂, b₁, o₃} : Finset V).card = 4 := by
                  rw [card_insert_of_notMem, card_insert_of_notMem,
                    card_pair (disj_pair_iff.mp d13).2.2.2]
                  · simp [(disj_pair_iff.mp h12).2.2.1.symm, (disj_pair_iff.mp d23).2.1]
                  · simp only [mem_insert, mem_singleton, not_or]
                    exact ⟨fun h => hw2 (by simp [h]), fun h => hw1 (by simp [h]), fun h => hwz (by simp [h])⟩
                have e12 : Disjoint ({w, a₂} : Finset V) {a₁, b₁} := by
                  rw [disj_pair_iff]
                  exact ⟨fun h => hw1 (by simp [h]), fun h => hw1 (by simp [h]),
                         (disj_pair_iff.mp h12).1.symm, (disj_pair_iff.mp h12).2.2.1.symm⟩
                have e13 : Disjoint ({w, a₂} : Finset V) {z₃, o₃} := by
                  rw [disj_pair_iff]
                  exact ⟨fun h => hwz (by simp [h]), fun h => hwz (by simp [h]),
                         (disj_pair_iff.mp d23).1, (disj_pair_iff.mp d23).2.1⟩
                let M' : Finset (V × V) := {(w, a₂), (a₁, b₁), (z₃, o₃)}
                have hM' := isLinkMatching_triple G A hwA ha₂ hwa2 ha₁ hb₁ hab₁ hz₃ ho₃ hzo e12 e13 d13
                have hM'c : M'.card = 3 := card_triple_edges e12 e13 d13
                refine cert_of_matching_indep G v A hA hno M' (card_pos.mp (by omega)) hM'
                  {w, a₂, b₁, o₃} hIsub (by omega) ?_
                intro p hp q hq hpq
                simp only [mem_insert, mem_singleton] at hp hq
                rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq <;> rw [hp, hq] at hpq ⊢
                all_goals first
                  | exact absurd hpq (G.loopless.irrefl _)
                  | exact absurd hpq hwb1 | exact absurd hpq.symm hwb1
                  | exact absurd hpq hnwo | exact absurd hpq.symm hnwo
                  | exact absurd hpq hb1a2 | exact absurd hpq.symm hb1a2
                  | exact absurd hpq ha2o | exact absurd hpq.symm ha2o
                  | exact absurd hpq hnb1o | exact absurd hpq.symm hnb1o
                  | exact mem_image.mpr ⟨(w, a₂), by simp [M'], rfl⟩
                  | exact mem_image.mpr ⟨(w, a₂), by simp [M'], Sym2.eq_swap⟩
              · -- ¬ G.Adj b₁ b₂: I = {w, b₁, b₂, z₃} with M' = {(b₁, z₃), (w, a₁), (b₂, o₃)}!
                have hIsub : ({w, b₁, b₂, z₃} : Finset V) ⊆ A := by
                  intro u hu
                  simp only [mem_insert, mem_singleton] at hu
                  rcases hu with rfl | rfl | rfl | rfl <;> assumption
                have hIcard : ({w, b₁, b₂, z₃} : Finset V).card = 4 := by
                  rw [card_insert_of_notMem, card_insert_of_notMem,
                    card_pair (disj_pair_iff.mp d23).2.2.1]
                  · simp [(disj_pair_iff.mp h12).2.2.2, (disj_pair_iff.mp d13).2.2.1]
                  · simp only [mem_insert, mem_singleton, not_or]
                    exact ⟨fun h => hw1 (by simp [h]), fun h => hw2 (by simp [h]), fun h => hwz (by simp [h])⟩
                have e12 : Disjoint ({b₁, z₃} : Finset V) {w, a₁} := by
                  rw [disj_pair_iff]
                  exact ⟨fun h => hw1 (by simp [h]), hab₁.ne.symm,
                         fun h => hwz (by simp [h]), (disj_pair_iff.mp d13).1.symm⟩
                have e13 : Disjoint ({b₁, z₃} : Finset V) {b₂, o₃} := by
                  rw [disj_pair_iff]
                  exact ⟨(disj_pair_iff.mp h12).2.2.2, (disj_pair_iff.mp d13).2.2.2,
                         (disj_pair_iff.mp d23).2.2.1.symm, hzo.ne⟩
                have e23 : Disjoint ({w, a₁} : Finset V) {b₂, o₃} := by
                  rw [disj_pair_iff]
                  exact ⟨fun h => hw2 (by simp [h]), fun h => hwz (by simp [h]),
                         (disj_pair_iff.mp h12).2.1, (disj_pair_iff.mp d13).2.1⟩
                let M' : Finset (V × V) := {(b₁, z₃), (w, a₁), (b₂, o₃)}
                have hM' := isLinkMatching_triple G A hb₁ hz₃ hb1z hwA ha₁ hwa1 hb₂ ho₃ hb2o e12 e13 e23
                have hM'c : M'.card = 3 := card_triple_edges e12 e13 e23
                refine cert_of_matching_indep G v A hA hno M' (card_pos.mp (by omega)) hM'
                  {w, b₁, b₂, z₃} hIsub (by omega) ?_
                intro p hp q hq hpq
                simp only [mem_insert, mem_singleton] at hp hq
                rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq <;> rw [hp, hq] at hpq ⊢
                all_goals first
                  | exact absurd hpq (G.loopless.irrefl _)
                  | exact absurd hpq hwb1 | exact absurd hpq.symm hwb1
                  | exact absurd hpq hwb2 | exact absurd hpq.symm hwb2
                  | exact absurd hpq hnwz | exact absurd hpq.symm hnwz
                  | exact absurd hpq hb12 | exact absurd hpq.symm hb12
                  | exact absurd hpq hnb2z | exact absurd hpq.symm hnb2z
                  | exact mem_image.mpr ⟨(b₁, z₃), by simp [M'], rfl⟩
                  | exact mem_image.mpr ⟨(b₁, z₃), by simp [M'], Sym2.eq_swap⟩
            by_cases ha3b1 : G.Adj b₁ a₃
            · by_cases hb3b2 : G.Adj b₂ b₃
              · exact hcross a₃ b₃ ha₃ hb₃ hab₃ h13 h23 hw3 hwa3 hwb3 ha3b1 hb3b2
              · have hb3b1 : ¬ G.Adj b₁ b₃ := fun h => htf b₁ hb₁ a₃ ha₃ b₃ hb₃ ha3b1 hab₃ h
                exact hfree_end b₃ a₃ hb₃ ha₃ hab₃.symm ((pair_comm a₃ b₃) ▸ h13)
                  ((pair_comm a₃ b₃) ▸ h23) ((pair_comm a₃ b₃) ▸ hw3) hwb3 hb3b1 hb3b2
            · by_cases ha3b2 : G.Adj b₂ a₃
              · by_cases hb3b1 : G.Adj b₁ b₃
                · exact hcross b₃ a₃ hb₃ ha₃ hab₃.symm ((pair_comm a₃ b₃) ▸ h13)
                    ((pair_comm a₃ b₃) ▸ h23) ((pair_comm a₃ b₃) ▸ hw3) hwb3 hwa3 hb3b1 ha3b2
                · have hb3b2 : ¬ G.Adj b₂ b₃ := fun h => htf b₂ hb₂ a₃ ha₃ b₃ hb₃ ha3b2 hab₃ h
                  exact hfree_end b₃ a₃ hb₃ ha₃ hab₃.symm ((pair_comm a₃ b₃) ▸ h13)
                    ((pair_comm a₃ b₃) ▸ h23) ((pair_comm a₃ b₃) ▸ hw3) hwb3 hb3b1 hb3b2
              · exact hfree_end a₃ b₃ ha₃ hb₃ hab₃ h13 h23 hw3 hwa3 ha3b1 ha3b2
      have hwnot : ∀ e ∈ M, w ∉ ({e.1, e.2} : Finset V) := fun e he h =>
        (mem_sdiff.mp hwU).2 (mem_biUnion.mpr ⟨e, he, h⟩)
      rcases hw_hits with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
      · rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
        · exact hsolve7 e₁.1 e₁.2 e₂.1 e₂.2 e₃.1 e₃.2 (hM.1 e₁ he1M).1 (hM.1 e₁ he1M).2.1
            (hM.1 e₁ he1M).2.2 (hM.1 e₂ he2M).1 (hM.1 e₂ he2M).2.1 (hM.1 e₂ he2M).2.2
            (hM.1 e₃ he3M).1 (hM.1 e₃ he3M).2.1 (hM.1 e₃ he3M).2.2 hd12 hd13 hd23
            (hwnot e₁ he1M) (hwnot e₂ he2M) (hwnot e₃ he3M) h1a h2a
        · exact hsolve7 e₁.1 e₁.2 e₂.2 e₂.1 e₃.1 e₃.2 (hM.1 e₁ he1M).1 (hM.1 e₁ he1M).2.1
            (hM.1 e₁ he1M).2.2 (hM.1 e₂ he2M).2.1 (hM.1 e₂ he2M).1 (hM.1 e₂ he2M).2.2.symm
            (hM.1 e₃ he3M).1 (hM.1 e₃ he3M).2.1 (hM.1 e₃ he3M).2.2 (by rw [pair_comm e₂.2 e₂.1]; exact hd12)
            hd13 (by rw [pair_comm e₂.2 e₂.1]; exact hd23) (hwnot e₁ he1M) (by rw [pair_comm e₂.2 e₂.1]; exact hwnot e₂ he2M)
            (hwnot e₃ he3M) h1a h2b
        · exact hsolve7 e₁.2 e₁.1 e₂.1 e₂.2 e₃.1 e₃.2 (hM.1 e₁ he1M).2.1 (hM.1 e₁ he1M).1
            (hM.1 e₁ he1M).2.2.symm (hM.1 e₂ he2M).1 (hM.1 e₂ he2M).2.1 (hM.1 e₂ he2M).2.2
            (hM.1 e₃ he3M).1 (hM.1 e₃ he3M).2.1 (hM.1 e₃ he3M).2.2 (by rw [pair_comm e₁.2 e₁.1]; exact hd12)
            (by rw [pair_comm e₁.2 e₁.1]; exact hd13) hd23 (by rw [pair_comm e₁.2 e₁.1]; exact hwnot e₁ he1M) (hwnot e₂ he2M)
            (hwnot e₃ he3M) h1b h2a
        · exact hsolve7 e₁.2 e₁.1 e₂.2 e₂.1 e₃.1 e₃.2 (hM.1 e₁ he1M).2.1 (hM.1 e₁ he1M).1
            (hM.1 e₁ he1M).2.2.symm (hM.1 e₂ he2M).2.1 (hM.1 e₂ he2M).1 (hM.1 e₂ he2M).2.2.symm
            (hM.1 e₃ he3M).1 (hM.1 e₃ he3M).2.1 (hM.1 e₃ he3M).2.2
            (by rw [pair_comm e₁.2 e₁.1, pair_comm e₂.2 e₂.1]; exact hd12) (by rw [pair_comm e₁.2 e₁.1]; exact hd13)
            (by rw [pair_comm e₂.2 e₂.1]; exact hd23) (by rw [pair_comm e₁.2 e₁.1]; exact hwnot e₁ he1M)
            (by rw [pair_comm e₂.2 e₂.1]; exact hwnot e₂ he2M) (hwnot e₃ he3M) h1b h2b
      · rcases h1 with h1a | h1b <;> rcases h3 with h3a | h3b
        · exact hsolve7 e₁.1 e₁.2 e₃.1 e₃.2 e₂.1 e₂.2 (hM.1 e₁ he1M).1 (hM.1 e₁ he1M).2.1
            (hM.1 e₁ he1M).2.2 (hM.1 e₃ he3M).1 (hM.1 e₃ he3M).2.1 (hM.1 e₃ he3M).2.2
            (hM.1 e₂ he2M).1 (hM.1 e₂ he2M).2.1 (hM.1 e₂ he2M).2.2 hd13 hd12 hd23.symm
            (hwnot e₁ he1M) (hwnot e₃ he3M) (hwnot e₂ he2M) h1a h3a
        · exact hsolve7 e₁.1 e₁.2 e₃.2 e₃.1 e₂.1 e₂.2 (hM.1 e₁ he1M).1 (hM.1 e₁ he1M).2.1
            (hM.1 e₁ he1M).2.2 (hM.1 e₃ he3M).2.1 (hM.1 e₃ he3M).1 (hM.1 e₃ he3M).2.2.symm
            (hM.1 e₂ he2M).1 (hM.1 e₂ he2M).2.1 (hM.1 e₂ he2M).2.2 (by rw [pair_comm e₃.2 e₃.1]; exact hd13)
            hd12 (by rw [pair_comm e₃.2 e₃.1]; exact hd23.symm) (hwnot e₁ he1M) (by rw [pair_comm e₃.2 e₃.1]; exact hwnot e₃ he3M)
            (hwnot e₂ he2M) h1a h3b
        · exact hsolve7 e₁.2 e₁.1 e₃.1 e₃.2 e₂.1 e₂.2 (hM.1 e₁ he1M).2.1 (hM.1 e₁ he1M).1
            (hM.1 e₁ he1M).2.2.symm (hM.1 e₃ he3M).1 (hM.1 e₃ he3M).2.1 (hM.1 e₃ he3M).2.2
            (hM.1 e₂ he2M).1 (hM.1 e₂ he2M).2.1 (hM.1 e₂ he2M).2.2 (by rw [pair_comm e₁.2 e₁.1]; exact hd13)
            (by rw [pair_comm e₁.2 e₁.1]; exact hd12) hd23.symm (by rw [pair_comm e₁.2 e₁.1]; exact hwnot e₁ he1M) (hwnot e₃ he3M)
            (hwnot e₂ he2M) h1b h3a
        · exact hsolve7 e₁.2 e₁.1 e₃.2 e₃.1 e₂.1 e₂.2 (hM.1 e₁ he1M).2.1 (hM.1 e₁ he1M).1
            (hM.1 e₁ he1M).2.2.symm (hM.1 e₃ he3M).2.1 (hM.1 e₃ he3M).1 (hM.1 e₃ he3M).2.2.symm
            (hM.1 e₂ he2M).1 (hM.1 e₂ he2M).2.1 (hM.1 e₂ he2M).2.2
            (by rw [pair_comm e₁.2 e₁.1, pair_comm e₃.2 e₃.1]; exact hd13) (by rw [pair_comm e₁.2 e₁.1]; exact hd12)
            (by rw [pair_comm e₃.2 e₃.1]; exact hd23.symm) (by rw [pair_comm e₁.2 e₁.1]; exact hwnot e₁ he1M)
            (by rw [pair_comm e₃.2 e₃.1]; exact hwnot e₃ he3M) (hwnot e₂ he2M) h1b h3b
      · rcases h2 with h2a | h2b <;> rcases h3 with h3a | h3b
        · exact hsolve7 e₂.1 e₂.2 e₃.1 e₃.2 e₁.1 e₁.2 (hM.1 e₂ he2M).1 (hM.1 e₂ he2M).2.1
            (hM.1 e₂ he2M).2.2 (hM.1 e₃ he3M).1 (hM.1 e₃ he3M).2.1 (hM.1 e₃ he3M).2.2
            (hM.1 e₁ he1M).1 (hM.1 e₁ he1M).2.1 (hM.1 e₁ he1M).2.2 hd23 hd12.symm hd13.symm
            (hwnot e₂ he2M) (hwnot e₃ he3M) (hwnot e₁ he1M) h2a h3a
        · exact hsolve7 e₂.1 e₂.2 e₃.2 e₃.1 e₁.1 e₁.2 (hM.1 e₂ he2M).1 (hM.1 e₂ he2M).2.1
            (hM.1 e₂ he2M).2.2 (hM.1 e₃ he3M).2.1 (hM.1 e₃ he3M).1 (hM.1 e₃ he3M).2.2.symm
            (hM.1 e₁ he1M).1 (hM.1 e₁ he1M).2.1 (hM.1 e₁ he1M).2.2 (by rw [pair_comm e₃.2 e₃.1]; exact hd23)
            hd12.symm (by rw [pair_comm e₃.2 e₃.1]; exact hd13.symm) (hwnot e₂ he2M)
            (by rw [pair_comm e₃.2 e₃.1]; exact hwnot e₃ he3M) (hwnot e₁ he1M) h2a h3b
        · exact hsolve7 e₂.2 e₂.1 e₃.1 e₃.2 e₁.1 e₁.2 (hM.1 e₂ he2M).2.1 (hM.1 e₂ he2M).1
            (hM.1 e₂ he2M).2.2.symm (hM.1 e₃ he3M).1 (hM.1 e₃ he3M).2.1 (hM.1 e₃ he3M).2.2
            (hM.1 e₁ he1M).1 (hM.1 e₁ he1M).2.1 (hM.1 e₁ he1M).2.2 (by rw [pair_comm e₂.2 e₂.1]; exact hd23)
            (by rw [pair_comm e₂.2 e₂.1]; exact hd12.symm) hd13.symm (by rw [pair_comm e₂.2 e₂.1]; exact hwnot e₂ he2M)
            (hwnot e₃ he3M) (hwnot e₁ he1M) h2b h3a
        · exact hsolve7 e₂.2 e₂.1 e₃.2 e₃.1 e₁.1 e₁.2 (hM.1 e₂ he2M).2.1 (hM.1 e₂ he2M).1
            (hM.1 e₂ he2M).2.2.symm (hM.1 e₃ he3M).2.1 (hM.1 e₃ he3M).1 (hM.1 e₃ he3M).2.2.symm
            (hM.1 e₁ he1M).1 (hM.1 e₁ he1M).2.1 (hM.1 e₁ he1M).2.2
            (by rw [pair_comm e₂.2 e₂.1, pair_comm e₃.2 e₃.1]; exact hd23) (by rw [pair_comm e₂.2 e₂.1]; exact hd12.symm)
            (by rw [pair_comm e₃.2 e₃.1]; exact hd13.symm) (by rw [pair_comm e₂.2 e₂.1]; exact hwnot e₂ he2M)
            (by rw [pair_comm e₃.2 e₃.1]; exact hwnot e₃ he3M) (hwnot e₁ he1M) h2b h3b
    · -- M.card = 3, U.card = 2 => A.card = 8
      rcases card_eq_three.mp hMc with ⟨e₁, e₂, e₃, he12, he13, he23, hMeq⟩
      rcases card_eq_two.mp hUc with ⟨u₁, u₂, hu12, hUeq⟩
      have hu₁ : u₁ ∈ U := by rw [hUeq]; simp
      have hu₂ : u₂ ∈ U := by rw [hUeq]; simp
      have he1M : e₁ ∈ M := by rw [hMeq]; simp
      have he2M : e₂ ∈ M := by rw [hMeq]; simp
      have he3M : e₃ ∈ M := by rw [hMeq]; simp
      have hd12 : Disjoint ({e₁.1, e₁.2} : Finset V) {e₂.1, e₂.2} := hM.2 e₁ he1M e₂ he2M he12
      have hd13 : Disjoint ({e₁.1, e₁.2} : Finset V) {e₃.1, e₃.2} := hM.2 e₁ he1M e₃ he3M he13
      have hd23 : Disjoint ({e₂.1, e₂.2} : Finset V) {e₃.1, e₃.2} := hM.2 e₂ he2M e₃ he3M he23
      -- Orient each edge e ∈ M so that its second vertex b has NO neighbor in U
      have horient_e : ∀ e ∈ M, ∃ a b : V, ({a, b} : Finset V) = {e.1, e.2} ∧
          a ∈ A ∧ b ∈ A ∧ G.Adj a b ∧ ¬ G.Adj u₁ b ∧ ¬ G.Adj u₂ b := by
        intro e he
        by_cases h1 : G.Adj u₁ e.1 ∨ G.Adj u₂ e.1
        · refine ⟨e.1, e.2, rfl, (hM.1 e he).1, (hM.1 e he).2.1, (hM.1 e he).2.2, ?_, ?_⟩
          · intro hu12'
            rcases h1 with ha | ha
            · exact hU_atmost1 u₁ hu₁ e he ⟨ha, hu12'⟩
            · exact hno_aug3 u₂ hu₂ u₁ hu₁ hu12.symm e he ⟨ha, hu12'⟩
          · intro hu22'
            rcases h1 with ha | ha
            · exact hno_aug3 u₁ hu₁ u₂ hu₂ hu12 e he ⟨ha, hu22'⟩
            · exact hU_atmost1 u₂ hu₂ e he ⟨ha, hu22'⟩
        · push Not at h1
          exact ⟨e.2, e.1, pair_comm _ _, (hM.1 e he).2.1, (hM.1 e he).1, (hM.1 e he).2.2.symm,
            h1.1, h1.2⟩
      obtain ⟨a₁, b₁, hs1, ha₁, hb₁, hab₁, hu1b1, hu2b1⟩ := horient_e e₁ he1M
      obtain ⟨a₂, b₂, hs2, ha₂, hb₂, hab₂, hu1b2, hu2b2⟩ := horient_e e₂ he2M
      obtain ⟨a₃, b₃, hs3, ha₃, hb₃, hab₃, hu1b3, hu2b3⟩ := horient_e e₃ he3M
      have d12 : Disjoint ({a₁, b₁} : Finset V) {a₂, b₂} := by rw [hs1, hs2]; exact hd12
      have d13 : Disjoint ({a₁, b₁} : Finset V) {a₃, b₃} := by rw [hs1, hs3]; exact hd13
      have d23 : Disjoint ({a₂, b₂} : Finset V) {a₃, b₃} := by rw [hs2, hs3]; exact hd23
      have hu_not : ∀ u ∈ U, u ∉ ({a₁, b₁} : Finset V) ∧ u ∉ ({a₂, b₂} : Finset V) ∧
          u ∉ ({a₃, b₃} : Finset V) := by
        intro u hu
        exact ⟨fun h => (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨e₁, he1M, hs1 ▸ h⟩),
               fun h => (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨e₂, he2M, hs2 ▸ h⟩),
               fun h => (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨e₃, he3M, hs3 ▸ h⟩)⟩
      -- Every neighbor of u₁ or u₂ in A lies in {a₁, a₂, a₃}
      have hu_nbrs : ∀ u ∈ U, A.filter (G.Adj u) ⊆ {a₁, a₂, a₃} := by
        intro u hu x hx
        have hxA := (mem_filter.mp hx).1
        have hux := (mem_filter.mp hx).2
        have hxVM : x ∈ VM := by
          by_contra hnot
          exact hUindep u hu x (mem_sdiff.mpr ⟨hxA, hnot⟩) hux
        have hx_in : x ∈ ({a₁, b₁} : Finset V) ∨ x ∈ ({a₂, b₂} : Finset V) ∨
            x ∈ ({a₃, b₃} : Finset V) := by
          rw [hs1, hs2, hs3]
          simp only [VM, hMeq, mem_biUnion, mem_insert, mem_singleton] at hxVM ⊢
          rcases hxVM with ⟨e, rfl | rfl | rfl, rfl | rfl⟩ <;> simp
        have hu12_eq : u = u₁ ∨ u = u₂ := by simpa [hUeq] using hu
        simp only [mem_insert, mem_singleton] at hx_in ⊢
        rcases hx_in with (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
        · exact Or.inl rfl
        · rcases hu12_eq with rfl | rfl
          · exact absurd hux hu1b1
          · exact absurd hux hu2b1
        · exact Or.inr (Or.inl rfl)
        · rcases hu12_eq with rfl | rfl
          · exact absurd hux hu1b2
          · exact absurd hux hu2b2
        · exact Or.inr (Or.inr rfl)
        · rcases hu12_eq with rfl | rfl
          · exact absurd hux hu1b3
          · exact absurd hux hu2b3
      -- Both u₁ and u₂ have ≥ 2 neighbors in {a₁, a₂, a₃}
      have hu_two : ∀ u ∈ U, (G.Adj u a₁ ∧ G.Adj u a₂) ∨ (G.Adj u a₁ ∧ G.Adj u a₃) ∨
          (G.Adj u a₂ ∧ G.Adj u a₃) := by
        intro u hu
        have hdu := hdeg2 u (mem_sdiff.mp hu).1
        obtain ⟨x, hxf, y, hyf, hxy⟩ := one_lt_card.mp (by omega : 1 < (A.filter (G.Adj u)).card)
        have hxs := hu_nbrs u hu hxf
        have hys := hu_nbrs u hu hyf
        have hux := (mem_filter.mp hxf).2
        have huy := (mem_filter.mp hyf).2
        simp only [mem_insert, mem_singleton] at hxs hys
        rcases hxs with rfl | rfl | rfl <;> rcases hys with h | h | h
        all_goals subst_vars
        all_goals first
          | exact absurd rfl hxy
          | exact Or.inl ⟨hux, huy⟩ | exact Or.inl ⟨huy, hux⟩
          | exact Or.inr (Or.inl ⟨hux, huy⟩) | exact Or.inr (Or.inl ⟨huy, hux⟩)
          | exact Or.inr (Or.inr ⟨hux, huy⟩) | exact Or.inr (Or.inr ⟨huy, hux⟩)
      -- Helper: if u ~ a_i, u' ~ a_j with u ≠ u', then ¬ G.Adj b_i b_j (augmenting path of length 5 -> matching size 4)
      have hno_bb : ∀ (x₁ y₁ x₂ y₂ x₃ y₃ : V),
          x₁ ∈ A → y₁ ∈ A → G.Adj x₁ y₁ →
          x₂ ∈ A → y₂ ∈ A → G.Adj x₂ y₂ →
          x₃ ∈ A → y₃ ∈ A → G.Adj x₃ y₃ →
          Disjoint ({x₁, y₁} : Finset V) {x₂, y₂} →
          Disjoint ({x₁, y₁} : Finset V) {x₃, y₃} →
          Disjoint ({x₂, y₂} : Finset V) {x₃, y₃} →
          u₁ ∉ ({x₁, y₁} : Finset V) → u₁ ∉ ({x₂, y₂} : Finset V) → u₁ ∉ ({x₃, y₃} : Finset V) →
          u₂ ∉ ({x₁, y₁} : Finset V) → u₂ ∉ ({x₂, y₂} : Finset V) → u₂ ∉ ({x₃, y₃} : Finset V) →
          G.Adj u₁ x₁ → G.Adj u₂ x₂ → ¬ G.Adj y₁ y₂ := by
        intro x₁ y₁ x₂ y₂ x₃ y₃ hx₁ hy₁ hxy₁ hx₂ hy₂ hxy₂ hx₃ hy₃ hxy₃
          e12 e13 e23 h1a h1b h1c h2a h2b h2c hu1x1 hu2x2 hy12
        have g12 : Disjoint ({u₁, x₁} : Finset V) {y₁, y₂} := by
          rw [disj_pair_iff]
          exact ⟨fun h => h1a (by simp [h]), fun h => h1b (by simp [h]),
                 hxy₁.ne, (disj_pair_iff.mp e12).2.1⟩
        have g13 : Disjoint ({u₁, x₁} : Finset V) {x₂, u₂} := by
          rw [disj_pair_iff]
          exact ⟨fun h => h1b (by simp [h]), hu12,
                 (disj_pair_iff.mp e12).1, fun h => h2a (by simp [h])⟩
        have g14 : Disjoint ({u₁, x₁} : Finset V) {x₃, y₃} := by
          rw [disj_pair_iff]
          exact ⟨fun h => h1c (by simp [h]), fun h => h1c (by simp [h]),
                 (disj_pair_iff.mp e13).1, (disj_pair_iff.mp e13).2.1⟩
        have g23 : Disjoint ({y₁, y₂} : Finset V) {x₂, u₂} := by
          rw [disj_pair_iff]
          exact ⟨(disj_pair_iff.mp e12).2.2.1, fun h => h2a (by simp [h]),
                 hxy₂.ne.symm, fun h => h2b (by simp [h])⟩
        have g24 : Disjoint ({y₁, y₂} : Finset V) {x₃, y₃} := by
          rw [disj_pair_iff]
          exact ⟨(disj_pair_iff.mp e13).2.2.1, (disj_pair_iff.mp e13).2.2.2,
                 (disj_pair_iff.mp e23).2.2.1, (disj_pair_iff.mp e23).2.2.2⟩
        have g34 : Disjoint ({x₂, u₂} : Finset V) {x₃, y₃} := by
          rw [disj_pair_iff]
          exact ⟨(disj_pair_iff.mp e23).1, (disj_pair_iff.mp e23).2.1,
                 fun h => h2c (by simp [h]), fun h => h2c (by simp [h])⟩
        let M4 : Finset (V × V) := {(u₁, x₁), (y₁, y₂), (x₂, u₂), (x₃, y₃)}
        have hM4 := isLinkMatching_quad G A (mem_sdiff.mp hu₁).1 hx₁ hu1x1 hy₁ hy₂ hy12
          hx₂ (mem_sdiff.mp hu₂).1 hu2x2.symm hx₃ hy₃ hxy₃ g12 g13 g14 g23 g24 g34
        have hM4c : M4.card = 4 := card_quad_edges g12 g13 g14 g23 g24 g34
        have := hM_le M4 hM4
        omega
      -- Helper: if u₁, u₂ both hit a_i and a_j, then we can build an independent set of size 5!
      have hsame2 : ∀ (x₁ y₁ x₂ y₂ x₃ y₃ : V),
          x₁ ∈ A → y₁ ∈ A → G.Adj x₁ y₁ →
          x₂ ∈ A → y₂ ∈ A → G.Adj x₂ y₂ →
          x₃ ∈ A → y₃ ∈ A → G.Adj x₃ y₃ →
          Disjoint ({x₁, y₁} : Finset V) {x₂, y₂} →
          Disjoint ({x₁, y₁} : Finset V) {x₃, y₃} →
          Disjoint ({x₂, y₂} : Finset V) {x₃, y₃} →
          u₁ ∉ ({x₁, y₁} : Finset V) → u₁ ∉ ({x₂, y₂} : Finset V) → u₁ ∉ ({x₃, y₃} : Finset V) →
          u₂ ∉ ({x₁, y₁} : Finset V) → u₂ ∉ ({x₂, y₂} : Finset V) → u₂ ∉ ({x₃, y₃} : Finset V) →
          ¬ G.Adj u₁ y₁ → ¬ G.Adj u₂ y₁ → ¬ G.Adj u₁ y₂ → ¬ G.Adj u₂ y₂ →
          ¬ G.Adj u₁ y₃ → ¬ G.Adj u₂ y₃ →
          G.Adj u₁ x₁ → G.Adj u₁ x₂ → G.Adj u₂ x₁ → G.Adj u₂ x₂ → False := by
        intro x₁ y₁ x₂ y₂ x₃ y₃ hx₁ hy₁ hxy₁ hx₂ hy₂ hxy₂ hx₃ hy₃ hxy₃
          e12 e13 e23 h1a h1b h1c h2a h2b h2c
          n1y1 n2y1 n1y2 n2y2 n1y3 n2y3 h11 h12' h21 h22'
        have hy12 : ¬ G.Adj y₁ y₂ :=
          hno_bb x₁ y₁ x₂ y₂ x₃ y₃ hx₁ hy₁ hxy₁ hx₂ hy₂ hxy₂ hx₃ hy₃ hxy₃
            e12 e13 e23 h1a h1b h1c h2a h2b h2c h11 h22'
        -- Helper to finish when z ∈ {x₃, y₃} has no edges to {u₁, u₂, y₁, y₂}
        have hfin5 : ∀ z : V, z ∈ ({x₃, y₃} : Finset V) → z ∈ A →
            ¬ G.Adj u₁ z → ¬ G.Adj u₂ z → ¬ G.Adj y₁ z → ¬ G.Adj y₂ z → False := by
          intro z hz hzA n1z n2z ny1z ny2z
          have hIsub : ({u₁, u₂, y₁, y₂, z} : Finset V) ⊆ A := by
            intro p hp
            simp only [mem_insert, mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl
            · exact (mem_sdiff.mp hu₁).1
            · exact (mem_sdiff.mp hu₂).1
            · exact hy₁
            · exact hy₂
            · exact hzA
          have hIcard : ({u₁, u₂, y₁, y₂, z} : Finset V).card = 5 := by
            have hy1z : y₁ ≠ z := fun h => disjoint_left.mp e13 (by simp) (h ▸ hz)
            have hy2z : y₂ ≠ z := fun h => disjoint_left.mp e23 (by simp) (h ▸ hz)
            have hu1z : u₁ ≠ z := fun h => h1c (h ▸ hz)
            have hu2z : u₂ ≠ z := fun h => h2c (h ▸ hz)
            rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_pair hy2z]
            · simp [(disj_pair_iff.mp e12).2.2.2, hy1z]
            · simp only [mem_insert, mem_singleton, not_or]
              exact ⟨fun h => h2a (by simp [h]), fun h => h2b (by simp [h]), hu2z⟩
            · simp only [mem_insert, mem_singleton, not_or]
              exact ⟨hu12, fun h => h1a (by simp [h]), fun h => h1b (by simp [h]), hu1z⟩
          refine cert_of_matching_indep G v A hA hno M hMne hM {u₁, u₂, y₁, y₂, z} hIsub (by omega) ?_
          intro p hp q hq hpq
          simp only [mem_insert, mem_singleton] at hp hq
          rcases hp with hp | hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq | hq <;> rw [hp, hq] at hpq ⊢
          all_goals first
            | exact absurd hpq (G.loopless.irrefl _)
            | exact absurd hpq (hUindep u₁ hu₁ u₂ hu₂) | exact absurd hpq.symm (hUindep u₁ hu₁ u₂ hu₂)
            | exact absurd hpq n1y1 | exact absurd hpq.symm n1y1
            | exact absurd hpq n2y1 | exact absurd hpq.symm n2y1
            | exact absurd hpq n1y2 | exact absurd hpq.symm n1y2
            | exact absurd hpq n2y2 | exact absurd hpq.symm n2y2
            | exact absurd hpq n1z | exact absurd hpq.symm n1z
            | exact absurd hpq n2z | exact absurd hpq.symm n2z
            | exact absurd hpq hy12 | exact absurd hpq.symm hy12
            | exact absurd hpq ny1z | exact absurd hpq.symm ny1z
            | exact absurd hpq ny2z | exact absurd hpq.symm ny2z
        -- Check whether u₁ or u₂ hits x₃
        by_cases h13x : G.Adj u₁ x₃
        · have hy13 : ¬ G.Adj y₁ y₃ := fun h =>
            hno_bb x₃ y₃ x₁ y₁ x₂ y₂ hx₃ hy₃ hxy₃ hx₁ hy₁ hxy₁ hx₂ hy₂ hxy₂
              e13.symm e23.symm e12 h1c h1a h1b h2c h2a h2b h13x h21 h.symm
          have hy23 : ¬ G.Adj y₂ y₃ := fun h =>
            hno_bb x₃ y₃ x₂ y₂ x₁ y₁ hx₃ hy₃ hxy₃ hx₂ hy₂ hxy₂ hx₁ hy₁ hxy₁
              e23.symm e13.symm e12.symm h1c h1b h1a h2c h2b h2a h13x h22' h.symm
          exact hfin5 y₃ (by simp) hy₃ n1y3 n2y3 hy13 hy23
        · by_cases h23x : G.Adj u₂ x₃
          · have hy13 : ¬ G.Adj y₁ y₃ :=
              hno_bb x₁ y₁ x₃ y₃ x₂ y₂ hx₁ hy₁ hxy₁ hx₃ hy₃ hxy₃ hx₂ hy₂ hxy₂
                e13 e12 e23.symm h1a h1c h1b h2a h2c h2b h11 h23x
            have hy23 : ¬ G.Adj y₂ y₃ :=
              hno_bb x₂ y₂ x₃ y₃ x₁ y₁ hx₂ hy₂ hxy₂ hx₃ hy₃ hxy₃ hx₁ hy₁ hxy₁
                e23 e12.symm e13.symm h1b h1c h1a h2b h2c h2a h12' h23x
            exact hfin5 y₃ (by simp) hy₃ n1y3 n2y3 hy13 hy23
          · -- Neither u₁ nor u₂ hits x₃ or y₃!
            -- Augmenting path of length 7 forbids (y₁ ~ z₃ ∧ y₂ ~ o₃) for (z₃, o₃) = (x₃, y₃) or (y₃, x₃)
            have hno_aug7 : ∀ (z₃ o₃ : V), ({z₃, o₃} : Finset V) = {x₃, y₃} →
                z₃ ∈ A → o₃ ∈ A → G.Adj z₃ o₃ → ¬ (G.Adj y₁ z₃ ∧ G.Adj y₂ o₃) := by
              intro z₃ o₃ hsz hz₃ ho₃ hzo ⟨hy1z, hy2o⟩
              have f13 : Disjoint ({x₁, y₁} : Finset V) {z₃, o₃} := hsz.symm ▸ e13
              have f23 : Disjoint ({x₂, y₂} : Finset V) {z₃, o₃} := hsz.symm ▸ e23
              have g12 : Disjoint ({u₁, x₁} : Finset V) {y₁, z₃} := by
                rw [disj_pair_iff]
                exact ⟨fun h => h1a (by simp [h]), fun h => h1c (hsz ▸ by simp [h]),
                       hxy₁.ne, (disj_pair_iff.mp f13).1⟩
              have g13 : Disjoint ({u₁, x₁} : Finset V) {o₃, y₂} := by
                rw [disj_pair_iff]
                exact ⟨fun h => h1c (hsz ▸ by simp [h]), fun h => h1b (by simp [h]),
                       (disj_pair_iff.mp f13).2.1, (disj_pair_iff.mp e12).2.1⟩
              have g14 : Disjoint ({u₁, x₁} : Finset V) {x₂, u₂} := by
                rw [disj_pair_iff]
                exact ⟨fun h => h1b (by simp [h]), hu12,
                       (disj_pair_iff.mp e12).1, fun h => h2a (by simp [h])⟩
              have g23 : Disjoint ({y₁, z₃} : Finset V) {o₃, y₂} := by
                rw [disj_pair_iff]
                exact ⟨(disj_pair_iff.mp f13).2.2.2, (disj_pair_iff.mp e12).2.2.2,
                       hzo.ne, (disj_pair_iff.mp f23).2.2.1.symm⟩
              have g24 : Disjoint ({y₁, z₃} : Finset V) {x₂, u₂} := by
                rw [disj_pair_iff]
                exact ⟨(disj_pair_iff.mp e12).2.2.1, fun h => h2a (by simp [h]),
                       (disj_pair_iff.mp f23).1.symm, fun h => h2c (hsz ▸ by simp [h])⟩
              have g34 : Disjoint ({o₃, y₂} : Finset V) {x₂, u₂} := by
                rw [disj_pair_iff]
                exact ⟨(disj_pair_iff.mp f23).2.1.symm, fun h => h2c (hsz ▸ by simp [h]),
                       hxy₂.ne.symm, fun h => h2b (by simp [h])⟩
              let M4 : Finset (V × V) := {(u₁, x₁), (y₁, z₃), (o₃, y₂), (x₂, u₂)}
              have hM4 := isLinkMatching_quad G A (mem_sdiff.mp hu₁).1 hx₁ h11 hy₁ hz₃ hy1z
                ho₃ hy₂ hy2o.symm hx₂ (mem_sdiff.mp hu₂).1 h22'.symm g12 g13 g14 g23 g24 g34
              have hM4c : M4.card = 4 := card_quad_edges g12 g13 g14 g23 g24 g34
              have := hM_le M4 hM4
              omega
            by_cases hy1x3 : G.Adj y₁ x₃
            · have hy1y3 : ¬ G.Adj y₁ y₃ := fun h => htf y₁ hy₁ x₃ hx₃ y₃ hy₃ hy1x3 hxy₃ h
              have hy2y3 : ¬ G.Adj y₂ y₃ := fun h =>
                hno_aug7 x₃ y₃ rfl hx₃ hy₃ hxy₃ ⟨hy1x3, h⟩
              exact hfin5 y₃ (by simp) hy₃ n1y3 n2y3 hy1y3 hy2y3
            · by_cases hy2x3 : G.Adj y₂ x₃
              · have hy2y3 : ¬ G.Adj y₂ y₃ := fun h => htf y₂ hy₂ x₃ hx₃ y₃ hy₃ hy2x3 hxy₃ h
                have hy1y3 : ¬ G.Adj y₁ y₃ := fun h =>
                  hno_aug7 y₃ x₃ (pair_comm _ _) hy₃ hx₃ hxy₃.symm ⟨h, hy2x3⟩
                exact hfin5 y₃ (by simp) hy₃ n1y3 n2y3 hy1y3 hy2y3
              · exact hfin5 x₃ (by simp) hx₃ h13x h23x hy1x3 hy2x3
      -- Helper when u₁ and u₂ cover all 3 of {a₁, a₂, a₃} with distinct pairs
      have hall3 : ∀ (x₁ y₁ x₂ y₂ x₃ y₃ : V),
          x₁ ∈ A → y₁ ∈ A → G.Adj x₁ y₁ →
          x₂ ∈ A → y₂ ∈ A → G.Adj x₂ y₂ →
          x₃ ∈ A → y₃ ∈ A → G.Adj x₃ y₃ →
          Disjoint ({x₁, y₁} : Finset V) {x₂, y₂} →
          Disjoint ({x₁, y₁} : Finset V) {x₃, y₃} →
          Disjoint ({x₂, y₂} : Finset V) {x₃, y₃} →
          u₁ ∉ ({x₁, y₁} : Finset V) → u₁ ∉ ({x₂, y₂} : Finset V) → u₁ ∉ ({x₃, y₃} : Finset V) →
          u₂ ∉ ({x₁, y₁} : Finset V) → u₂ ∉ ({x₂, y₂} : Finset V) → u₂ ∉ ({x₃, y₃} : Finset V) →
          ¬ G.Adj u₁ y₁ → ¬ G.Adj u₂ y₁ → ¬ G.Adj u₁ y₂ → ¬ G.Adj u₂ y₂ →
          ¬ G.Adj u₁ y₃ → ¬ G.Adj u₂ y₃ →
          G.Adj u₁ x₁ → G.Adj u₁ x₂ → G.Adj u₂ x₁ → G.Adj u₂ x₃ → False := by
        intro x₁ y₁ x₂ y₂ x₃ y₃ hx₁ hy₁ hxy₁ hx₂ hy₂ hxy₂ hx₃ hy₃ hxy₃
          e12 e13 e23 h1a h1b h1c h2a h2b h2c
          n1y1 n2y1 n1y2 n2y2 n1y3 n2y3 h11 h12' h21 h23'
        have hy12 : ¬ G.Adj y₁ y₂ := fun h =>
          hno_bb x₂ y₂ x₁ y₁ x₃ y₃ hx₂ hy₂ hxy₂ hx₁ hy₁ hxy₁ hx₃ hy₃ hxy₃
            e12.symm e23 e13 h1b h1a h1c h2b h2a h2c h12' h21 h.symm
        have hy13 : ¬ G.Adj y₁ y₃ :=
          hno_bb x₁ y₁ x₃ y₃ x₂ y₂ hx₁ hy₁ hxy₁ hx₃ hy₃ hxy₃ hx₂ hy₂ hxy₂
            e13 e12 e23.symm h1a h1c h1b h2a h2c h2b h11 h23'
        have hy23 : ¬ G.Adj y₂ y₃ :=
          hno_bb x₂ y₂ x₃ y₃ x₁ y₁ hx₂ hy₂ hxy₂ hx₃ hy₃ hxy₃ hx₁ hy₁ hxy₁
            e23 e12.symm e13.symm h1b h1c h1a h2b h2c h2a h12' h23'
        have hIsub : ({u₁, u₂, y₁, y₂, y₃} : Finset V) ⊆ A := by
          intro p hp
          simp only [mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · exact (mem_sdiff.mp hu₁).1
          · exact (mem_sdiff.mp hu₂).1
          · exact hy₁
          · exact hy₂
          · exact hy₃
        have hIcard : ({u₁, u₂, y₁, y₂, y₃} : Finset V).card = 5 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
            card_pair (disj_pair_iff.mp e23).2.2.2]
          · simp [(disj_pair_iff.mp e12).2.2.2, (disj_pair_iff.mp e13).2.2.2]
          · simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => h2a (by simp [h]), fun h => h2b (by simp [h]), fun h => h2c (by simp [h])⟩
          · simp only [mem_insert, mem_singleton, not_or]
            exact ⟨hu12, fun h => h1a (by simp [h]), fun h => h1b (by simp [h]), fun h => h1c (by simp [h])⟩
        refine cert_of_matching_indep G v A hA hno M hMne hM {u₁, u₂, y₁, y₂, y₃} hIsub (by omega) ?_
        intro p hp q hq hpq
        simp only [mem_insert, mem_singleton] at hp hq
        rcases hp with hp | hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq | hq <;> rw [hp, hq] at hpq ⊢
        all_goals first
          | exact absurd hpq (G.loopless.irrefl _)
          | exact absurd hpq (hUindep u₁ hu₁ u₂ hu₂) | exact absurd hpq.symm (hUindep u₁ hu₁ u₂ hu₂)
          | exact absurd hpq n1y1 | exact absurd hpq.symm n1y1
          | exact absurd hpq n2y1 | exact absurd hpq.symm n2y1
          | exact absurd hpq n1y2 | exact absurd hpq.symm n1y2
          | exact absurd hpq n2y2 | exact absurd hpq.symm n2y2
          | exact absurd hpq n1y3 | exact absurd hpq.symm n1y3
          | exact absurd hpq n2y3 | exact absurd hpq.symm n2y3
          | exact absurd hpq hy12 | exact absurd hpq.symm hy12
          | exact absurd hpq hy13 | exact absurd hpq.symm hy13
          | exact absurd hpq hy23 | exact absurd hpq.symm hy23
      obtain ⟨h1a, h1b, h1c⟩ := hu_not u₁ hu₁
      obtain ⟨h2a, h2b, h2c⟩ := hu_not u₂ hu₂
      rcases hu_two u₁ hu₁ with ⟨p1, p2⟩ | ⟨p1, p3⟩ | ⟨p2, p3⟩ <;>
      rcases hu_two u₂ hu₂ with ⟨q1, q2⟩ | ⟨q1, q3⟩ | ⟨q2, q3⟩
      · exact hsame2 a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hb₁ hab₁ ha₂ hb₂ hab₂ ha₃ hb₃ hab₃
          d12 d13 d23 h1a h1b h1c h2a h2b h2c hu1b1 hu2b1 hu1b2 hu2b2 hu1b3 hu2b3 p1 p2 q1 q2
      · exact hall3 a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hb₁ hab₁ ha₂ hb₂ hab₂ ha₃ hb₃ hab₃
          d12 d13 d23 h1a h1b h1c h2a h2b h2c hu1b1 hu2b1 hu1b2 hu2b2 hu1b3 hu2b3 p1 p2 q1 q3
      · exact hall3 a₂ b₂ a₁ b₁ a₃ b₃ ha₂ hb₂ hab₂ ha₁ hb₁ hab₁ ha₃ hb₃ hab₃
          d12.symm d23 d13 h1b h1a h1c h2b h2a h2c hu1b2 hu2b2 hu1b1 hu2b1 hu1b3 hu2b3 p2 p1 q2 q3
      · exact hall3 a₁ b₁ a₃ b₃ a₂ b₂ ha₁ hb₁ hab₁ ha₃ hb₃ hab₃ ha₂ hb₂ hab₂
          d13 d12 d23.symm h1a h1c h1b h2a h2c h2b hu1b1 hu2b1 hu1b3 hu2b3 hu1b2 hu2b2 p1 p3 q1 q2
      · exact hsame2 a₁ b₁ a₃ b₃ a₂ b₂ ha₁ hb₁ hab₁ ha₃ hb₃ hab₃ ha₂ hb₂ hab₂
          d13 d12 d23.symm h1a h1c h1b h2a h2c h2b hu1b1 hu2b1 hu1b3 hu2b3 hu1b2 hu2b2 p1 p3 q1 q3
      · exact hall3 a₃ b₃ a₁ b₁ a₂ b₂ ha₃ hb₃ hab₃ ha₁ hb₁ hab₁ ha₂ hb₂ hab₂
          d13.symm d23.symm d12 h1c h1a h1b h2c h2a h2b hu1b3 hu2b3 hu1b1 hu2b1 hu1b2 hu2b2 p3 p1 q3 q2
      · exact hall3 a₂ b₂ a₃ b₃ a₁ b₁ ha₂ hb₂ hab₂ ha₃ hb₃ hab₃ ha₁ hb₁ hab₁
          d23 d12.symm d13.symm h1b h1c h1a h2b h2c h2a hu1b2 hu2b2 hu1b3 hu2b3 hu1b1 hu2b1 p2 p3 q2 q1
      · exact hall3 a₃ b₃ a₂ b₂ a₁ b₁ ha₃ hb₃ hab₃ ha₂ hb₂ hab₂ ha₁ hb₁ hab₁
          d23.symm d13.symm d12.symm h1c h1b h1a h2c h2b h2a hu1b3 hu2b3 hu1b2 hu2b2 hu1b1 hu2b1 p3 p2 q3 q1
      · exact hsame2 a₂ b₂ a₃ b₃ a₁ b₁ ha₂ hb₂ hab₂ ha₃ hb₃ hab₃ ha₁ hb₁ hab₁
          d23 d12.symm d13.symm h1b h1c h1a h2b h2c h2a hu1b2 hu2b2 hu1b3 hu2b3 hu1b1 hu2b1 p2 p3 q2 q3
  · -- Case M.card = 4, U.card = 0 => A.card = 8
    have hA8 : A.card = 8 := by omega
    have hdeg_le3 : ∀ x ∈ A, (A.filter (G.Adj x)).card ≤ 3 := by
      intro x hx
      have := hdeg_lt hMne x hx
      omega
    have hMne_copy := hMne
    obtain ⟨e₁, he1M⟩ := hMne_copy
    set x := e₁.1
    set y := e₁.2
    have hxA : x ∈ A := (hM.1 e₁ he1M).1
    have hyA : y ∈ A := (hM.1 e₁ he1M).2.1
    have hxy : G.Adj x y := (hM.1 e₁ he1M).2.2
    let Nx : Finset V := A.filter (G.Adj x)
    let Ny : Finset V := A.filter (G.Adj y)
    have hNxNy : Disjoint Nx Ny := by
      rw [disjoint_left]
      intro z hzx hzy
      exact htf x hxA y hyA z (mem_filter.mp hzx).1 hxy (mem_filter.mp hzy).2 (mem_filter.mp hzx).2
    let R : Finset V := A \ (Nx ∪ Ny)
    have hRsub : R ⊆ A := sdiff_subset
    have hRcard : 2 ≤ R.card := by
      have hun : Nx ∪ Ny ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
      have h1 : R.card = A.card - (Nx ∪ Ny).card := card_sdiff_of_subset hun
      have h2 := card_union_of_disjoint hNxNy
      have h3 : Nx.card ≤ 3 := hdeg_le3 x hxA
      have h4 : Ny.card ≤ 3 := hdeg_le3 y hyA
      omega
    have hR_nonadj : ∀ u ∈ R, u ≠ x ∧ u ≠ y ∧ ¬ G.Adj x u ∧ ¬ G.Adj y u := by
      intro u hu
      have h1 := mem_sdiff.mp hu
      have hnu : u ∉ Nx ∧ u ∉ Ny := by simpa using h1.2
      have hnxu : ¬ G.Adj x u := fun h => hnu.1 (mem_filter.mpr ⟨h1.1, h⟩)
      have hnyu : ¬ G.Adj y u := fun h => hnu.2 (mem_filter.mpr ⟨h1.1, h⟩)
      exact ⟨fun h => hnyu (h ▸ hxy.symm), fun h => hnxu (h ▸ hxy), hnxu, hnyu⟩
    by_cases hRindep : ∃ u ∈ R, ∃ w ∈ R, u ≠ w ∧ ¬ G.Adj u w
    · obtain ⟨u, hu, w, hw, huw, hnuw⟩ := hRindep
      have hIsub : ({x, y, u, w} : Finset V) ⊆ A := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact hxA
        · exact hyA
        · exact hRsub hu
        · exact hRsub hw
      have hIcard : ({x, y, u, w} : Finset V).card = 4 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_pair huw]
        · simp [(hR_nonadj u hu).2.1.symm, (hR_nonadj w hw).2.1.symm]
        · simp [hxy.ne, (hR_nonadj u hu).1.symm, (hR_nonadj w hw).1.symm]
      refine cert_of_matching_indep G v A hA hno M hMne hM {x, y, u, w} hIsub (by omega) ?_
      intro p hp q hq hpq
      simp only [mem_insert, mem_singleton] at hp hq
      rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq <;> rw [hp, hq] at hpq ⊢
      all_goals first
        | exact absurd hpq (G.loopless.irrefl _)
        | exact absurd hpq (hR_nonadj u hu).2.2.1 | exact absurd hpq.symm (hR_nonadj u hu).2.2.1
        | exact absurd hpq (hR_nonadj u hu).2.2.2 | exact absurd hpq.symm (hR_nonadj u hu).2.2.2
        | exact absurd hpq (hR_nonadj w hw).2.2.1 | exact absurd hpq.symm (hR_nonadj w hw).2.2.1
        | exact absurd hpq (hR_nonadj w hw).2.2.2 | exact absurd hpq.symm (hR_nonadj w hw).2.2.2
        | exact absurd hpq hnuw | exact absurd hpq.symm hnuw
        | exact mem_image.mpr ⟨e₁, he1M, rfl⟩
        | exact mem_image.mpr ⟨e₁, he1M, Sym2.eq_swap⟩
    · -- Every two distinct vertices in R are adjacent, so R.card = 2 (triangle-free!)
      push Not at hRindep
      have hRle2 : R.card ≤ 2 := by
        by_contra hgt
        obtain ⟨u, hu, w, hw, z, hz, huw, huz, hwz⟩ := Finset.two_lt_card.mp (by omega : 2 < R.card)
        exact htf u (hRsub hu) w (hRsub hw) z (hRsub hz) (hRindep u hu w hw huw)
          (hRindep w hw z hz hwz) (hRindep u hu z hz huz)
      have hR2 : R.card = 2 := by omega
      rcases card_eq_two.mp hR2 with ⟨u, w, huw, hReq⟩
      have huR : u ∈ R := by rw [hReq]; simp
      have hwR : w ∈ R := by rw [hReq]; simp
      have hadj_uw : G.Adj u w := hRindep u huR w hwR huw
      by_cases huwM : s(u, w) ∈ M.image (fun p => s(p.1, p.2))
      · have hIsub : ({x, y, u, w} : Finset V) ⊆ A := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact hxA
          · exact hyA
          · exact hRsub huR
          · exact hRsub hwR
        have hIcard : ({x, y, u, w} : Finset V).card = 4 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_pair huw]
          · simp [(hR_nonadj u huR).2.1.symm, (hR_nonadj w hwR).2.1.symm]
          · simp [hxy.ne, (hR_nonadj u huR).1.symm, (hR_nonadj w hwR).1.symm]
        refine cert_of_matching_indep G v A hA hno M hMne hM {x, y, u, w} hIsub (by omega) ?_
        intro p hp q hq hpq
        simp only [mem_insert, mem_singleton] at hp hq
        rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq <;> rw [hp, hq] at hpq ⊢
        all_goals first
          | exact absurd hpq (G.loopless.irrefl _)
          | exact absurd hpq (hR_nonadj u huR).2.2.1 | exact absurd hpq.symm (hR_nonadj u huR).2.2.1
          | exact absurd hpq (hR_nonadj u huR).2.2.2 | exact absurd hpq.symm (hR_nonadj u huR).2.2.2
          | exact absurd hpq (hR_nonadj w hwR).2.2.1 | exact absurd hpq.symm (hR_nonadj w hwR).2.2.1
          | exact absurd hpq (hR_nonadj w hwR).2.2.2 | exact absurd hpq.symm (hR_nonadj w hwR).2.2.2
          | exact mem_image.mpr ⟨e₁, he1M, rfl⟩
          | exact mem_image.mpr ⟨e₁, he1M, Sym2.eq_swap⟩
          | exact huwM
          | exact Sym2.eq_swap ▸ huwM
      · -- Also Nx.card = 3 and Ny.card = 3, so Nx \ {y} = {a, b} and Ny \ {x} = {c, d}
        have hNx3 : Nx.card = 3 := by
          have hun : Nx ∪ Ny ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
          have h1 : R.card = A.card - (Nx ∪ Ny).card := card_sdiff_of_subset hun
          have h2 := card_union_of_disjoint hNxNy
          have h3 : Nx.card ≤ 3 := hdeg_le3 x hxA
          have h4 : Ny.card ≤ 3 := hdeg_le3 y hyA
          omega
        have hNy3 : Ny.card = 3 := by
          have hun : Nx ∪ Ny ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
          have h1 : R.card = A.card - (Nx ∪ Ny).card := card_sdiff_of_subset hun
          have h2 := card_union_of_disjoint hNxNy
          have h3 : Nx.card ≤ 3 := hdeg_le3 x hxA
          have h4 : Ny.card ≤ 3 := hdeg_le3 y hyA
          omega
        have hyNx : y ∈ Nx := mem_filter.mpr ⟨hyA, hxy⟩
        have hxNy : x ∈ Ny := mem_filter.mpr ⟨hxA, hxy.symm⟩
        have hNx2 : (Nx.erase y).card = 2 := by rw [card_erase_of_mem hyNx, hNx3]
        have hNy2 : (Ny.erase x).card = 2 := by rw [card_erase_of_mem hxNy, hNy3]
        rcases card_eq_two.mp hNx2 with ⟨a, b, hab, hNxeq⟩
        rcases card_eq_two.mp hNy2 with ⟨c, d, hcd, hNyeq⟩
        have haNx : a ∈ Nx := mem_of_mem_erase (by rw [hNxeq]; simp : a ∈ Nx.erase y)
        have hbNx : b ∈ Nx := mem_of_mem_erase (by rw [hNxeq]; simp : b ∈ Nx.erase y)
        have hcNy : c ∈ Ny := mem_of_mem_erase (by rw [hNyeq]; simp : c ∈ Ny.erase x)
        have hdNy : d ∈ Ny := mem_of_mem_erase (by rw [hNyeq]; simp : d ∈ Ny.erase x)
        have haA : a ∈ A := (mem_filter.mp haNx).1
        have hbA : b ∈ A := (mem_filter.mp hbNx).1
        have hcA : c ∈ A := (mem_filter.mp hcNy).1
        have hdA : d ∈ A := (mem_filter.mp hdNy).1
        have hxa : G.Adj x a := (mem_filter.mp haNx).2
        have hxb : G.Adj x b := (mem_filter.mp hbNx).2
        have hyc : G.Adj y c := (mem_filter.mp hcNy).2
        have hyd : G.Adj y d := (mem_filter.mp hdNy).2
        -- Since M is a perfect matching (VM = A), u and w are matched in M to two vertices in {a, b, c, d}
        have hVM_eq : VM = A := eq_of_subset_of_card_le hVMsub (by omega)
        have hpartner : ∀ z ∈ A, ∃ z' ∈ A, G.Adj z z' ∧ s(z, z') ∈ M.image (fun p => s(p.1, p.2)) := by
          intro z hz
          have hzVM : z ∈ VM := hVM_eq ▸ hz
          rcases mem_biUnion.mp hzVM with ⟨e, he, hze⟩
          simp only [mem_insert, mem_singleton] at hze
          rcases hze with rfl | rfl
          · exact ⟨e.2, (hM.1 e he).2.1, (hM.1 e he).2.2, mem_image.mpr ⟨e, he, rfl⟩⟩
          · exact ⟨e.1, (hM.1 e he).1, (hM.1 e he).2.2.symm, mem_image.mpr ⟨e, he, Sym2.eq_swap⟩⟩
        obtain ⟨u', hu'A, huu', huu'M⟩ := hpartner u (hRsub huR)
        obtain ⟨w', hw'A, hww', hww'M⟩ := hpartner w (hRsub hwR)
        -- u' and w' cannot be x, y, u, w, and must be distinct!
        have hu'ne : u' ≠ x ∧ u' ≠ y ∧ u' ≠ u ∧ u' ≠ w := by
          refine ⟨fun h => (hR_nonadj u huR).2.2.1 (h ▸ huu'.symm),
                  fun h => (hR_nonadj u huR).2.2.2 (h ▸ huu'.symm), huu'.ne.symm,
                  fun h => huwM (h ▸ huu'M)⟩
        have hw'ne : w' ≠ x ∧ w' ≠ y ∧ w' ≠ u ∧ w' ≠ w := by
          refine ⟨fun h => (hR_nonadj w hwR).2.2.1 (h ▸ hww'.symm),
                  fun h => (hR_nonadj w hwR).2.2.2 (h ▸ hww'.symm),
                  fun h => huwM (by rw [Sym2.eq_swap]; exact h ▸ hww'M), hww'.ne.symm⟩
        have hu'w' : u' ≠ w' := by
          intro heq
          rcases mem_image.mp huu'M with ⟨e, heM, hee⟩
          rcases mem_image.mp hww'M with ⟨f, hfM, hff⟩
          by_cases hef : e = f
          · subst hef
            have hsym : s(u, u') = s(w, u') := hee.symm.trans (heq ▸ hff)
            rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact huw h1
            · exact hu'ne.2.2.2 h2
          · have hdisj := hM.2 e heM f hfM hef
            have hu'e : u' ∈ ({e.1, e.2} : Finset V) := by
              have hmem : u' ∈ s(e.1, e.2) := hee ▸ by simp
              simpa using hmem
            have hu'f : u' ∈ ({f.1, f.2} : Finset V) := by
              have hmem : u' ∈ s(f.1, f.2) := (heq ▸ hff) ▸ by simp
              simpa using hmem
            exact disjoint_left.mp hdisj hu'e hu'f
        -- Every vertex in A \ {x, y, u, w} is in {a, b, c, d}
        have hmem_abcd : ∀ z ∈ A, z ≠ x → z ≠ y → z ≠ u → z ≠ w → z ∈ ({a, b} : Finset V) ∨ z ∈ ({c, d} : Finset V) := by
          intro z hz hzx hzy hzu hzw
          by_cases hznx : z ∈ Nx
          · left
            rw [← hNxeq]
            exact mem_erase.mpr ⟨hzy, hznx⟩
          · by_cases hzny : z ∈ Ny
            · right
              rw [← hNyeq]
              exact mem_erase.mpr ⟨hzx, hzny⟩
            · have hzR : z ∈ R := mem_sdiff.mpr ⟨hz, by simp [hznx, hzny]⟩
              rw [hReq] at hzR
              simp only [mem_insert, mem_singleton] at hzR
              rcases hzR with rfl | rfl
              · exact absurd rfl hzu
              · exact absurd rfl hzw
        -- Also the remaining two vertices of {a, b, c, d} are matched in M, so they must be adjacent!
        -- Therefore u' and w' cannot BOTH be in {a, b} (else c ~ d, contradicting Ny independent!)
        -- and cannot BOTH be in {c, d} (else a ~ b, contradicting Nx independent!)
        have hab_no : ¬ G.Adj a b := fun h => htf x hxA a haA b hbA hxa h hxb
        have hcd_no : ¬ G.Adj c d := fun h => htf y hyA c hcA d hdA hyc h hyd
        have hboth_ab : ¬ (u' ∈ ({a, b} : Finset V) ∧ w' ∈ ({a, b} : Finset V)) := by
          rintro ⟨hu'ab, hw'ab⟩
          obtain ⟨c', hc'A, hcc', hcc'M⟩ := hpartner c hcA
          -- c' cannot be x, y (matched together), u, w (matched to u', w' in {a,b}), nor a, b (matched to u, w), nor c!
          have hc'ne_xy : c' ≠ x ∧ c' ≠ y := by
            rcases mem_image.mp hcc'M with ⟨e, heM, hee⟩
            by_cases hee1 : e = e₁
            · subst hee1
              have hc_mem : c ∈ s(x, y) := hee ▸ by simp
              simp only [Sym2.mem_iff] at hc_mem
              rcases hc_mem with hcx | hcy
              · exact False.elim ((mem_erase.mp (by rw [hNyeq]; simp : c ∈ Ny.erase x)).1 hcx)
              · exact False.elim (G.loopless.irrefl _ (hcy ▸ hyc))
            · have hdisj := hM.2 e heM e₁ he1M hee1
              have hc'e : c' ∈ ({e.1, e.2} : Finset V) := by
                have hmem : c' ∈ s(e.1, e.2) := hee ▸ by simp
                simpa using hmem
              exact ⟨fun h => disjoint_left.mp hdisj hc'e (by simp [h, x]),
                     fun h => disjoint_left.mp hdisj hc'e (by simp [h, y])⟩
          have hc'ne_ab : c' ∉ ({a, b} : Finset V) := by
            intro hc'ab
            -- {u', w'} = {a, b}
            have heq_ab : ({u', w'} : Finset V) = {a, b} := by
              refine eq_of_subset_of_card_le ?_ (by rw [card_pair hab, card_pair hu'w'])
              intro z hz
              simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            rw [← heq_ab] at hc'ab
            rcases mem_image.mp hcc'M with ⟨e, heM, hee⟩
            simp only [mem_insert, mem_singleton] at hc'ab
            rcases hc'ab with hc'eq | hc'eq
            · rw [hc'eq] at hee
              rcases mem_image.mp huu'M with ⟨f, hfM, hff⟩
              by_cases hef : e = f
              · subst hef
                have hsym : s(c, u') = s(u, u') := hee.symm.trans hff
                rcases Sym2.eq_iff.mp hsym with ⟨hcu, _⟩ | ⟨hcu', _⟩
                · exact (hR_nonadj u huR).2.2.2 (hcu ▸ hyc)
                · exact disjoint_left.mp hNxNy (hcu' ▸ (mem_of_mem_erase (by rw [hNxeq]; exact hu'ab : u' ∈ Nx.erase y))) hcNy
              · exact disjoint_left.mp (hM.2 e heM f hfM hef)
                  (by have hm : u' ∈ s(e.1, e.2) := by rw [hee]; simp
                      simpa using hm)
                  (by have hm : u' ∈ s(f.1, f.2) := by rw [hff]; simp
                      simpa using hm)
            · rw [hc'eq] at hee
              rcases mem_image.mp hww'M with ⟨f, hfM, hff⟩
              by_cases hef : e = f
              · subst hef
                have hsym : s(c, w') = s(w, w') := hee.symm.trans hff
                rcases Sym2.eq_iff.mp hsym with ⟨hcw, _⟩ | ⟨hcw', _⟩
                · exact (hR_nonadj w hwR).2.2.2 (hcw ▸ hyc)
                · exact disjoint_left.mp hNxNy (hcw' ▸ (mem_of_mem_erase (by rw [hNxeq]; exact hw'ab : w' ∈ Nx.erase y))) hcNy
              · exact disjoint_left.mp (hM.2 e heM f hfM hef)
                  (by have hm : w' ∈ s(e.1, e.2) := by rw [hee]; simp
                      simpa using hm)
                  (by have hm : w' ∈ s(f.1, f.2) := by rw [hff]; simp
                      simpa using hm)
          have hc'ne_uw : c' ≠ u ∧ c' ≠ w := by
            rcases mem_image.mp hcc'M with ⟨e, heM, hee⟩
            constructor
            · intro hc'u
              rw [hc'u] at hee
              rcases mem_image.mp huu'M with ⟨f, hfM, hff⟩
              by_cases hef : e = f
              · subst hef
                have hsym : s(c, u) = s(u, u') := hee.symm.trans hff
                rcases Sym2.eq_iff.mp hsym with ⟨hcu, _⟩ | ⟨hcu', _⟩
                · exact (hR_nonadj u huR).2.2.2 (hcu ▸ hyc)
                · exact disjoint_left.mp hNxNy (hcu' ▸ (mem_of_mem_erase (by rw [hNxeq]; exact hu'ab : u' ∈ Nx.erase y))) hcNy
              · exact disjoint_left.mp (hM.2 e heM f hfM hef)
                  (by have hm : u ∈ s(e.1, e.2) := by rw [hee]; simp
                      simpa using hm)
                  (by have hm : u ∈ s(f.1, f.2) := by rw [hff]; simp
                      simpa using hm)
            · intro hc'w
              rw [hc'w] at hee
              rcases mem_image.mp hww'M with ⟨f, hfM, hff⟩
              by_cases hef : e = f
              · subst hef
                have hsym : s(c, w) = s(w, w') := hee.symm.trans hff
                rcases Sym2.eq_iff.mp hsym with ⟨hcw, _⟩ | ⟨hcw', _⟩
                · exact (hR_nonadj w hwR).2.2.2 (hcw ▸ hyc)
                · exact disjoint_left.mp hNxNy (hcw' ▸ (mem_of_mem_erase (by rw [hNxeq]; exact hw'ab : w' ∈ Nx.erase y))) hcNy
              · exact disjoint_left.mp (hM.2 e heM f hfM hef)
                  (by have hm : w ∈ s(e.1, e.2) := by rw [hee]; simp
                      simpa using hm)
                  (by have hm : w ∈ s(f.1, f.2) := by rw [hff]; simp
                      simpa using hm)
          rcases hmem_abcd c' hc'A hc'ne_xy.1 hc'ne_xy.2 hc'ne_uw.1 hc'ne_uw.2 with h1 | h2
          · exact hc'ne_ab h1
          · simp only [mem_insert, mem_singleton] at h2
            rcases h2 with rfl | rfl
            · exact hcc'.ne rfl
            · exact hcd_no hcc'
        have hboth_cd : ¬ (u' ∈ ({c, d} : Finset V) ∧ w' ∈ ({c, d} : Finset V)) := by
          rintro ⟨hu'cd, hw'cd⟩
          obtain ⟨a', ha'A, haa', haa'M⟩ := hpartner a haA
          have ha'ne_xy : a' ≠ x ∧ a' ≠ y := by
            rcases mem_image.mp haa'M with ⟨e, heM, hee⟩
            by_cases hee1 : e = e₁
            · subst hee1
              have ha_mem : a ∈ s(x, y) := hee ▸ by simp
              simp only [Sym2.mem_iff] at ha_mem
              rcases ha_mem with hax | hay
              · exact False.elim (G.loopless.irrefl _ (hax ▸ hxa))
              · exact False.elim ((mem_erase.mp (by rw [hNxeq]; simp : a ∈ Nx.erase y)).1 hay)
            · have hdisj := hM.2 e heM e₁ he1M hee1
              have ha'e : a' ∈ ({e.1, e.2} : Finset V) := by
                have hmem : a' ∈ s(e.1, e.2) := hee ▸ by simp
                simpa using hmem
              exact ⟨fun h => disjoint_left.mp hdisj ha'e (by simp [h, x]),
                     fun h => disjoint_left.mp hdisj ha'e (by simp [h, y])⟩
          have ha'ne_cd : a' ∉ ({c, d} : Finset V) := by
            intro ha'cd
            have heq_cd : ({u', w'} : Finset V) = {c, d} := by
              refine eq_of_subset_of_card_le ?_ (by rw [card_pair hcd, card_pair hu'w'])
              intro z hz
              simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            rw [← heq_cd] at ha'cd
            rcases mem_image.mp haa'M with ⟨e, heM, hee⟩
            simp only [mem_insert, mem_singleton] at ha'cd
            rcases ha'cd with ha'eq | ha'eq
            · rw [ha'eq] at hee
              rcases mem_image.mp huu'M with ⟨f, hfM, hff⟩
              by_cases hef : e = f
              · subst hef
                have hsym : s(a, u') = s(u, u') := hee.symm.trans hff
                rcases Sym2.eq_iff.mp hsym with ⟨hau, _⟩ | ⟨hau', _⟩
                · exact (hR_nonadj u huR).2.2.1 (hau ▸ hxa)
                · exact disjoint_left.mp hNxNy haNx (hau' ▸ (mem_of_mem_erase (by rw [hNyeq]; exact hu'cd : u' ∈ Ny.erase x)))
              · exact disjoint_left.mp (hM.2 e heM f hfM hef)
                  (by have hm : u' ∈ s(e.1, e.2) := by rw [hee]; simp
                      simpa using hm)
                  (by have hm : u' ∈ s(f.1, f.2) := by rw [hff]; simp
                      simpa using hm)
            · rw [ha'eq] at hee
              rcases mem_image.mp hww'M with ⟨f, hfM, hff⟩
              by_cases hef : e = f
              · subst hef
                have hsym : s(a, w') = s(w, w') := hee.symm.trans hff
                rcases Sym2.eq_iff.mp hsym with ⟨haw, _⟩ | ⟨haw', _⟩
                · exact (hR_nonadj w hwR).2.2.1 (haw ▸ hxa)
                · exact disjoint_left.mp hNxNy haNx (haw' ▸ (mem_of_mem_erase (by rw [hNyeq]; exact hw'cd : w' ∈ Ny.erase x)))
              · exact disjoint_left.mp (hM.2 e heM f hfM hef)
                  (by have hm : w' ∈ s(e.1, e.2) := by rw [hee]; simp
                      simpa using hm)
                  (by have hm : w' ∈ s(f.1, f.2) := by rw [hff]; simp
                      simpa using hm)
          have ha'ne_uw : a' ≠ u ∧ a' ≠ w := by
            rcases mem_image.mp haa'M with ⟨e, heM, hee⟩
            constructor
            · intro ha'u
              rw [ha'u] at hee
              rcases mem_image.mp huu'M with ⟨f, hfM, hff⟩
              by_cases hef : e = f
              · subst hef
                have hsym : s(a, u) = s(u, u') := hee.symm.trans hff
                rcases Sym2.eq_iff.mp hsym with ⟨hau, _⟩ | ⟨hau', _⟩
                · exact (hR_nonadj u huR).2.2.1 (hau ▸ hxa)
                · exact disjoint_left.mp hNxNy haNx (hau' ▸ (mem_of_mem_erase (by rw [hNyeq]; exact hu'cd : u' ∈ Ny.erase x)))
              · exact disjoint_left.mp (hM.2 e heM f hfM hef)
                  (by have hm : u ∈ s(e.1, e.2) := by rw [hee]; simp
                      simpa using hm)
                  (by have hm : u ∈ s(f.1, f.2) := by rw [hff]; simp
                      simpa using hm)
            · intro ha'w
              rw [ha'w] at hee
              rcases mem_image.mp hww'M with ⟨f, hfM, hff⟩
              by_cases hef : e = f
              · subst hef
                have hsym : s(a, w) = s(w, w') := hee.symm.trans hff
                rcases Sym2.eq_iff.mp hsym with ⟨haw, _⟩ | ⟨haw', _⟩
                · exact (hR_nonadj w hwR).2.2.1 (haw ▸ hxa)
                · exact disjoint_left.mp hNxNy haNx (haw' ▸ (mem_of_mem_erase (by rw [hNyeq]; exact hw'cd : w' ∈ Ny.erase x)))
              · exact disjoint_left.mp (hM.2 e heM f hfM hef)
                  (by have hm : w ∈ s(e.1, e.2) := by rw [hee]; simp
                      simpa using hm)
                  (by have hm : w ∈ s(f.1, f.2) := by rw [hff]; simp
                      simpa using hm)
          rcases hmem_abcd a' ha'A ha'ne_xy.1 ha'ne_xy.2 ha'ne_uw.1 ha'ne_uw.2 with h1 | h2
          · simp only [mem_insert, mem_singleton] at h1
            rcases h1 with rfl | rfl
            · exact haa'.ne rfl
            · exact hab_no haa'
          · exact ha'ne_cd h2
        -- Final 5-line finisher given a₁ ∈ {a,b}, b₁ other, c₁ ∈ {c,d}, d₁ other, u₁ ∈ {u,w}, w₁ other,
        -- with u₁ ~ a₁ and w₁ ~ c₁!
        have hfin8 : ∀ (a₁ b₁ c₁ d₁ u₁ w₁ : V),
            a₁ ∈ Nx.erase y → b₁ ∈ Nx.erase y → a₁ ≠ b₁ →
            c₁ ∈ Ny.erase x → d₁ ∈ Ny.erase x → c₁ ≠ d₁ →
            u₁ ∈ R → w₁ ∈ R → u₁ ≠ w₁ →
            G.Adj u₁ w₁ → G.Adj a₁ u₁ → G.Adj c₁ w₁ → False := by
          intro a₁ b₁ c₁ d₁ u₁ w₁ ha₁ hb₁ hab₁ hc₁ hd₁ hcd₁ hu₁ hw₁ hu1w1 huw_adj hau hcw
          have ha₁Nx : a₁ ∈ Nx := mem_of_mem_erase ha₁
          have hb₁Nx : b₁ ∈ Nx := mem_of_mem_erase hb₁
          have hc₁Ny : c₁ ∈ Ny := mem_of_mem_erase hc₁
          have hd₁Ny : d₁ ∈ Ny := mem_of_mem_erase hd₁
          have ha₁A : a₁ ∈ A := (mem_filter.mp ha₁Nx).1
          have hb₁A : b₁ ∈ A := (mem_filter.mp hb₁Nx).1
          have hc₁A : c₁ ∈ A := (mem_filter.mp hc₁Ny).1
          have hd₁A : d₁ ∈ A := (mem_filter.mp hd₁Ny).1
          have hxa₁ : G.Adj x a₁ := (mem_filter.mp ha₁Nx).2
          have hxb₁ : G.Adj x b₁ := (mem_filter.mp hb₁Nx).2
          have hyc₁ : G.Adj y c₁ := (mem_filter.mp hc₁Ny).2
          have hyd₁ : G.Adj y d₁ := (mem_filter.mp hd₁Ny).2
          have hna₁b₁ : ¬ G.Adj a₁ b₁ := fun h => htf x hxA a₁ ha₁A b₁ hb₁A hxa₁ h hxb₁
          have hnc₁d₁ : ¬ G.Adj c₁ d₁ := fun h => htf y hyA c₁ hc₁A d₁ hd₁A hyc₁ h hyd₁
          have hna₁y : ¬ G.Adj a₁ y := fun h => htf x hxA a₁ ha₁A y hyA hxa₁ h hxy
          have hnb₁y : ¬ G.Adj b₁ y := fun h => htf x hxA b₁ hb₁A y hyA hxb₁ h hxy
          have hnc₁x : ¬ G.Adj c₁ x := fun h => htf y hyA c₁ hc₁A x hxA hyc₁ h hxy.symm
          have hnd₁x : ¬ G.Adj d₁ x := fun h => htf y hyA d₁ hd₁A x hxA hyd₁ h hxy.symm
          have hnw₁a₁ : ¬ G.Adj w₁ a₁ := fun h => htf a₁ ha₁A u₁ (hRsub hu₁) w₁ (hRsub hw₁) hau huw_adj h.symm
          have hnu₁c₁ : ¬ G.Adj u₁ c₁ := fun h => htf c₁ hc₁A w₁ (hRsub hw₁) u₁ (hRsub hu₁) hcw huw_adj.symm h.symm
          have hne_a₁y : a₁ ≠ y := (mem_erase.mp ha₁).1
          have hne_b₁y : b₁ ≠ y := (mem_erase.mp hb₁).1
          have hne_c₁x : c₁ ≠ x := (mem_erase.mp hc₁).1
          have hne_d₁x : d₁ ≠ x := (mem_erase.mp hd₁).1
          have hdisj_ab_cd : Disjoint ({a₁, b₁} : Finset V) {c₁, d₁} := by
            rw [disj_pair_iff]
            exact ⟨fun h => disjoint_left.mp hNxNy ha₁Nx (h ▸ hc₁Ny),
                   fun h => disjoint_left.mp hNxNy ha₁Nx (h ▸ hd₁Ny),
                   fun h => disjoint_left.mp hNxNy hb₁Nx (h ▸ hc₁Ny),
                   fun h => disjoint_left.mp hNxNy hb₁Nx (h ▸ hd₁Ny)⟩
          have hne_R_Nx : ∀ r ∈ R, ∀ z ∈ Nx, r ≠ z := fun r hr z hz h =>
            (mem_sdiff.mp hr).2 (mem_union_left Ny (h ▸ hz))
          have hne_R_Ny : ∀ r ∈ R, ∀ z ∈ Ny, r ≠ z := fun r hr z hz h =>
            (mem_sdiff.mp hr).2 (mem_union_right Nx (h ▸ hz))
          by_cases hb1w1 : G.Adj b₁ w₁
          · by_cases hd1u1 : G.Adj d₁ u₁
            · -- M' = {(x, a₁), (y, c₁), (b₁, w₁), (d₁, u₁)}, I = {a₁, b₁, w₁, y} (only edge inside I is b₁ w₁ ∈ M'!)
              have g12 : Disjoint ({x, a₁} : Finset V) {y, c₁} := by
                rw [disj_pair_iff]
                exact ⟨hxy.ne, hne_c₁x.symm, hne_a₁y, (disj_pair_iff.mp hdisj_ab_cd).1⟩
              have g13 : Disjoint ({x, a₁} : Finset V) {b₁, w₁} := by
                rw [disj_pair_iff]
                exact ⟨hxb₁.ne, (hR_nonadj w₁ hw₁).1.symm, hab₁, (hne_R_Nx w₁ hw₁ a₁ ha₁Nx).symm⟩
              have g14 : Disjoint ({x, a₁} : Finset V) {d₁, u₁} := by
                rw [disj_pair_iff]
                exact ⟨hne_d₁x.symm, (hR_nonadj u₁ hu₁).1.symm,
                       (disj_pair_iff.mp hdisj_ab_cd).2.1, (hne_R_Nx u₁ hu₁ a₁ ha₁Nx).symm⟩
              have g23 : Disjoint ({y, c₁} : Finset V) {b₁, w₁} := by
                rw [disj_pair_iff]
                exact ⟨hne_b₁y.symm, (hR_nonadj w₁ hw₁).2.1.symm,
                       (disj_pair_iff.mp hdisj_ab_cd).2.2.1.symm, (hne_R_Ny w₁ hw₁ c₁ hc₁Ny).symm⟩
              have g24 : Disjoint ({y, c₁} : Finset V) {d₁, u₁} := by
                rw [disj_pair_iff]
                exact ⟨hyd₁.ne, (hR_nonadj u₁ hu₁).2.1.symm, hcd₁, (hne_R_Ny u₁ hu₁ c₁ hc₁Ny).symm⟩
              have g34 : Disjoint ({b₁, w₁} : Finset V) {d₁, u₁} := by
                rw [disj_pair_iff]
                exact ⟨(disj_pair_iff.mp hdisj_ab_cd).2.2.2, (hne_R_Nx u₁ hu₁ b₁ hb₁Nx).symm,
                       hne_R_Ny w₁ hw₁ d₁ hd₁Ny, hu1w1.symm⟩
              let M' : Finset (V × V) := {(x, a₁), (y, c₁), (b₁, w₁), (d₁, u₁)}
              have hM' := isLinkMatching_quad G A hxA ha₁A hxa₁ hyA hc₁A hyc₁ hb₁A (hRsub hw₁) hb1w1
                hd₁A (hRsub hu₁) hd1u1 g12 g13 g14 g23 g24 g34
              have hM'c : M'.card = 4 := card_quad_edges g12 g13 g14 g23 g24 g34
              have hIsub : ({a₁, b₁, w₁, y} : Finset V) ⊆ A := by
                intro z hz
                simp only [mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl | rfl | rfl
                · exact ha₁A
                · exact hb₁A
                · exact hRsub hw₁
                · exact hyA
              have hIcard : ({a₁, b₁, w₁, y} : Finset V).card = 4 := by
                rw [card_insert_of_notMem, card_insert_of_notMem, card_pair (hR_nonadj w₁ hw₁).2.1]
                · simp [(hne_R_Nx w₁ hw₁ b₁ hb₁Nx).symm, hne_b₁y]
                · simp [hab₁, (hne_R_Nx w₁ hw₁ a₁ ha₁Nx).symm, hne_a₁y]
              refine cert_of_matching_indep G v A hA hno M' (card_pos.mp (by omega)) hM'
                {a₁, b₁, w₁, y} hIsub (by omega) ?_
              intro p hp q hq hpq
              simp only [mem_insert, mem_singleton] at hp hq
              rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq <;> rw [hp, hq] at hpq ⊢
              all_goals first
                | exact absurd hpq (G.loopless.irrefl _)
                | exact absurd hpq hna₁b₁ | exact absurd hpq.symm hna₁b₁
                | exact absurd hpq hna₁y | exact absurd hpq.symm hna₁y
                | exact absurd hpq hnb₁y | exact absurd hpq.symm hnb₁y
                | exact absurd hpq hnw₁a₁ | exact absurd hpq.symm hnw₁a₁
                | exact absurd hpq (hR_nonadj w₁ hw₁).2.2.2 | exact absurd hpq.symm (hR_nonadj w₁ hw₁).2.2.2
                | exact mem_image.mpr ⟨(b₁, w₁), by simp [M'], rfl⟩
                | exact mem_image.mpr ⟨(b₁, w₁), by simp [M'], Sym2.eq_swap⟩
            · -- I = {c₁, d₁, u₁, x} is independent of size 4!
              have hIsub : ({c₁, d₁, u₁, x} : Finset V) ⊆ A := by
                intro z hz
                simp only [mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl | rfl | rfl
                · exact hc₁A
                · exact hd₁A
                · exact hRsub hu₁
                · exact hxA
              have hIcard : ({c₁, d₁, u₁, x} : Finset V).card = 4 := by
                rw [card_insert_of_notMem, card_insert_of_notMem, card_pair (hR_nonadj u₁ hu₁).1]
                · simp [(hne_R_Ny u₁ hu₁ d₁ hd₁Ny).symm, hne_d₁x]
                · simp [hcd₁, (hne_R_Ny u₁ hu₁ c₁ hc₁Ny).symm, hne_c₁x]
              refine cert_of_matching_indep G v A hA hno M hMne hM {c₁, d₁, u₁, x} hIsub (by omega) ?_
              intro p hp q hq hpq
              simp only [mem_insert, mem_singleton] at hp hq
              rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq <;> rw [hp, hq] at hpq ⊢
              all_goals first
                | exact absurd hpq (G.loopless.irrefl _)
                | exact absurd hpq hnc₁d₁ | exact absurd hpq.symm hnc₁d₁
                | exact absurd hpq hnc₁x | exact absurd hpq.symm hnc₁x
                | exact absurd hpq hnd₁x | exact absurd hpq.symm hnd₁x
                | exact absurd hpq hnu₁c₁ | exact absurd hpq.symm hnu₁c₁
                | exact absurd hpq hd1u1 | exact absurd hpq.symm hd1u1
                | exact absurd hpq (hR_nonadj u₁ hu₁).2.2.1 | exact absurd hpq.symm (hR_nonadj u₁ hu₁).2.2.1
          · -- I = {a₁, b₁, w₁, y} is independent of size 4!
            have hIsub : ({a₁, b₁, w₁, y} : Finset V) ⊆ A := by
              intro z hz
              simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl | rfl | rfl
              · exact ha₁A
              · exact hb₁A
              · exact hRsub hw₁
              · exact hyA
            have hIcard : ({a₁, b₁, w₁, y} : Finset V).card = 4 := by
              rw [card_insert_of_notMem, card_insert_of_notMem, card_pair (hR_nonadj w₁ hw₁).2.1]
              · simp [(hne_R_Nx w₁ hw₁ b₁ hb₁Nx).symm, hne_b₁y]
              · simp [hab₁, (hne_R_Nx w₁ hw₁ a₁ ha₁Nx).symm, hne_a₁y]
            refine cert_of_matching_indep G v A hA hno M hMne hM {a₁, b₁, w₁, y} hIsub (by omega) ?_
            intro p hp q hq hpq
            simp only [mem_insert, mem_singleton] at hp hq
            rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq <;> rw [hp, hq] at hpq ⊢
            all_goals first
              | exact absurd hpq (G.loopless.irrefl _)
              | exact absurd hpq hna₁b₁ | exact absurd hpq.symm hna₁b₁
              | exact absurd hpq hna₁y | exact absurd hpq.symm hna₁y
              | exact absurd hpq hnb₁y | exact absurd hpq.symm hnb₁y
              | exact absurd hpq hnw₁a₁ | exact absurd hpq.symm hnw₁a₁
              | exact absurd hpq hb1w1 | exact absurd hpq.symm hb1w1
              | exact absurd hpq (hR_nonadj w₁ hw₁).2.2.2 | exact absurd hpq.symm (hR_nonadj w₁ hw₁).2.2.2
        have ha_er : a ∈ Nx.erase y := by rw [hNxeq]; simp
        have hb_er : b ∈ Nx.erase y := by rw [hNxeq]; simp
        have hc_er : c ∈ Ny.erase x := by rw [hNyeq]; simp
        have hd_er : d ∈ Ny.erase x := by rw [hNyeq]; simp
        rcases hmem_abcd u' hu'A hu'ne.1 hu'ne.2.1 hu'ne.2.2.1 hu'ne.2.2.2 with hu'ab | hu'cd <;>
        rcases hmem_abcd w' hw'A hw'ne.1 hw'ne.2.1 hw'ne.2.2.1 hw'ne.2.2.2 with hw'ab | hw'cd
        · exact hboth_ab ⟨hu'ab, hw'ab⟩
        · simp only [mem_insert, mem_singleton] at hu'ab hw'cd
          rcases hu'ab with hu' | hu' <;> rcases hw'cd with hw' | hw'
          · exact hfin8 a b c d u w ha_er hb_er hab hc_er hd_er hcd huR hwR huw hadj_uw (hu' ▸ huu'.symm) (hw' ▸ hww'.symm)
          · exact hfin8 a b d c u w ha_er hb_er hab hd_er hc_er hcd.symm huR hwR huw hadj_uw (hu' ▸ huu'.symm) (hw' ▸ hww'.symm)
          · exact hfin8 b a c d u w hb_er ha_er hab.symm hc_er hd_er hcd huR hwR huw hadj_uw (hu' ▸ huu'.symm) (hw' ▸ hww'.symm)
          · exact hfin8 b a d c u w hb_er ha_er hab.symm hd_er hc_er hcd.symm huR hwR huw hadj_uw (hu' ▸ huu'.symm) (hw' ▸ hww'.symm)
        · simp only [mem_insert, mem_singleton] at hu'cd hw'ab
          rcases hw'ab with hw' | hw' <;> rcases hu'cd with hu' | hu'
          · exact hfin8 a b c d w u ha_er hb_er hab hc_er hd_er hcd hwR huR huw.symm hadj_uw.symm (hw' ▸ hww'.symm) (hu' ▸ huu'.symm)
          · exact hfin8 a b d c w u ha_er hb_er hab hd_er hc_er hcd.symm hwR huR huw.symm hadj_uw.symm (hw' ▸ hww'.symm) (hu' ▸ huu'.symm)
          · exact hfin8 b a c d w u hb_er ha_er hab.symm hc_er hd_er hcd hwR huR huw.symm hadj_uw.symm (hw' ▸ hww'.symm) (hu' ▸ huu'.symm)
          · exact hfin8 b a d c w u hb_er ha_er hab.symm hd_er hc_er hcd.symm hwR huR huw.symm hadj_uw.symm (hw' ▸ hww'.symm) (hu' ▸ huu'.symm)
        · exact hboth_cd ⟨hu'cd, hw'cd⟩

end LinkObstructions

/-- The K4-free all-packing core with a non-bipartite triangle-support link of order exactly 9. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
  G.CliqueFree 4 →
  (∀ P : Finset (Finset V), P.Nonempty →
    (∀ t ∈ P, G.IsNClique 3 t) →
    (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
    ∀ X : Finset (Sym2 V), X.card ≤ 2 * P.card →
      ∃ u, (G.deleteEdges (X : Set (Sym2 V))).IsNClique 3 u ∧
        ∃ t ∈ P, 1 < (t ∩ u).card) →
  (¬ ∃ (v : V) (M : Finset (V × V)) (C : Finset V), M.Nonempty ∧ C.card ≤ M.card ∧
    (∀ e ∈ M, G.Adj v e.1 ∧ G.Adj v e.2 ∧ G.Adj e.1 e.2) ∧
    (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint ({a.1, a.2} : Finset V) {b.1, b.2}) ∧
    (∀ a b, G.Adj v a → G.Adj v b → G.Adj a b →
      (∃ p ∈ M, a ∈ ({p.1, p.2} : Finset V) ∨ b ∈ ({p.1, p.2} : Finset V)) →
      a ∈ C ∨ b ∈ C ∨ s(a, b) ∈ M.image (fun p => s(p.1, p.2)))) →
  (∀ v w, G.Adj v w → (∃ z, G.Adj v z ∧ G.Adj w z) →
    ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj w a ∧ G.Adj v b ∧ G.Adj w b) →
  (∃ (v : V) (A : Finset V), A.card = 9 ∧ ¬ (G.induce (A : Set V)).Colorable 2 ∧ ∀ w,
    w ∈ A ↔ G.Adj v w ∧ ∃ z, G.Adj v z ∧ G.Adj w z) →
  (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
    (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1) → T.card ≤ k) →
  ∃ S : Finset (Sym2 V), S.card ≤ 2 * k ∧ (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

/-- The K4-free all-packing core with a non-bipartite triangle-support link of order exactly 10. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
  G.CliqueFree 4 →
  (∀ P : Finset (Finset V), P.Nonempty →
    (∀ t ∈ P, G.IsNClique 3 t) →
    (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
    ∀ X : Finset (Sym2 V), X.card ≤ 2 * P.card →
      ∃ u, (G.deleteEdges (X : Set (Sym2 V))).IsNClique 3 u ∧
        ∃ t ∈ P, 1 < (t ∩ u).card) →
  (¬ ∃ (v : V) (M : Finset (V × V)) (C : Finset V), M.Nonempty ∧ C.card ≤ M.card ∧
    (∀ e ∈ M, G.Adj v e.1 ∧ G.Adj v e.2 ∧ G.Adj e.1 e.2) ∧
    (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint ({a.1, a.2} : Finset V) {b.1, b.2}) ∧
    (∀ a b, G.Adj v a → G.Adj v b → G.Adj a b →
      (∃ p ∈ M, a ∈ ({p.1, p.2} : Finset V) ∨ b ∈ ({p.1, p.2} : Finset V)) →
      a ∈ C ∨ b ∈ C ∨ s(a, b) ∈ M.image (fun p => s(p.1, p.2)))) →
  (∀ v w, G.Adj v w → (∃ z, G.Adj v z ∧ G.Adj w z) →
    ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj w a ∧ G.Adj v b ∧ G.Adj w b) →
  (∃ (v : V) (A : Finset V), A.card = 10 ∧ ¬ (G.induce (A : Set V)).Colorable 2 ∧ ∀ w,
    w ∈ A ↔ G.Adj v w ∧ ∃ z, G.Adj v z ∧ G.Adj w z) →
  (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
    (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1) → T.card ≤ k) →
  ∃ S : Finset (Sym2 V), S.card ≤ 2 * k ∧ (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

theorem main : H1 → H2 →
    OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R2_H1_R2.H1 := by
  intro h9 h10 V _ _ G k hfree hcore hno hsecond hsmall hpack
  obtain ⟨v, A, hAne, hAle, hAspec⟩ := hsmall
  have hge9 : 9 ≤ A.card := link_card_ge_nine G hfree v A hAne hAspec hno hsecond
  have hnbip : ¬ (G.induce (A : Set V)).Colorable 2 := link_not_bipartite G v A hAne hAspec hno
  have h910 : A.card = 9 ∨ A.card = 10 := by omega
  rcases h910 with hcard9 | hcard10
  · exact h9 V G k hfree hcore hno hsecond ⟨v, A, hcard9, hnbip, hAspec⟩ hpack
  · exact h10 V G k hfree hcore hno hsecond ⟨v, A, hcard10, hnbip, hAspec⟩ hpack

end OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R2_H1_R2_H1_R1
