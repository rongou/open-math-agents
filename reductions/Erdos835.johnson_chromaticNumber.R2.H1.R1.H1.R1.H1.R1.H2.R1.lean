import OMAReductions.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H1_R1

/-!
A Steiner system S(4, 5, 15) induces a Steiner triple system on 13 points
by taking the blocks through a pair and deleting that pair. The two
isomorphism types of triple systems of order 13 can be represented by
a cyclic design and the result of switching a Pasch configuration in it.

H1 is the classification of the derived triple system. H2 and H3 rule out
extensions of the two fixed designs, so the searches can start with the 26
blocks through the marked pair already prescribed. The reduction derives the
triple system and extends its relabeling to a permutation of all 15 points.
-/

open Finset

namespace OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H1_R1_H2_R1

private lemma not_mem_lift (U : Finset (Fin 13)) (x : Fin 15) (hx : x.val < 2) :
    x ∉ U.map (Fin.natAddEmb 2) := by
  rintro h
  obtain ⟨i, _, hi⟩ := mem_map.mp h
  have he : 2 + i.val = x.val := congrArg Fin.val hi
  omega

private lemma card_marked (U : Finset (Fin 13)) :
    (insert (0 : Fin 15) (insert 1 (U.map (Fin.natAddEmb 2)))).card = U.card + 2 := by
  have h0 := not_mem_lift U 0 (by decide)
  have h1 := not_mem_lift U 1 (by decide)
  rw [card_insert_of_notMem (by simp [h0]), card_insert_of_notMem h1, card_map]

private lemma mem_marked_iff (U : Finset (Fin 13)) (i : Fin 13) :
    Fin.natAdd 2 i ∈ insert (0 : Fin 15) (insert 1 (U.map (Fin.natAddEmb 2))) ↔ i ∈ U := by
  change (Fin.natAddEmb 2) i ∈ insert (0 : Fin 15) (insert 1 (U.map (Fin.natAddEmb 2))) ↔ i ∈ U
  have h0 : (Fin.natAddEmb 2) i ≠ (0 : Fin 15) := by
    intro h
    have he : 2 + i.val = 0 := congrArg Fin.val h
    omega
  have h1 : (Fin.natAddEmb 2) i ≠ (1 : Fin 15) := by
    intro h
    have he : 2 + i.val = 1 := congrArg Fin.val h
    omega
  simp only [mem_insert, h0, h1, false_or, mem_map]
  exact ⟨fun ⟨j, hj, he⟩ => (Fin.natAddEmb 2).injective he ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

private lemma exists_derived_system (S : Finset (Finset (Fin 15)))
    (hcard : ∀ B ∈ S, B.card = 5)
    (hcover : ∀ P : Finset (Fin 15), P.card = 4 → ∃! B ∈ S, P ⊆ B) :
    ∃ L : Finset (Finset (Fin 13)),
      (∀ U ∈ L, U.card = 3) ∧
      (∀ P : Finset (Fin 13), P.card = 2 → ∃! U ∈ L, P ⊆ U) ∧
      (∀ U ∈ L, insert 0 (insert 1 (U.map (Fin.natAddEmb 2))) ∈ S) := by
  let marked (U : Finset (Fin 13)) : Finset (Fin 15) :=
    insert 0 (insert 1 (U.map (Fin.natAddEmb 2)))
  have marked_mono : Monotone marked := by
    intro T U h
    exact insert_subset_insert _ (insert_subset_insert _ (map_subset_map.mpr h))
  let L := (univ.powersetCard 3).filter (fun U : Finset (Fin 13) => marked U ∈ S)
  have memL (U : Finset (Fin 13)) : U ∈ L ↔ U.card = 3 ∧ marked U ∈ S := by
    simp [L, mem_powersetCard]
  refine ⟨L, fun U hU => ((memL U).mp hU).1, ?_, fun U hU => ((memL U).mp hU).2⟩
  intro P hP
  obtain ⟨B, ⟨hB, hPB⟩, huniq⟩ := hcover (marked P) (by
    change (insert (0 : Fin 15) (insert 1 (P.map (Fin.natAddEmb 2)))).card = 4
    rw [card_marked, hP])
  let U : Finset (Fin 13) := univ.filter fun i => Fin.natAdd 2 i ∈ B
  have hU : marked U = B := by
    ext x
    by_cases h0 : x = 0
    · subst x
      exact iff_of_true (by simp [marked]) (hPB (by simp [marked]))
    by_cases h1 : x = 1
    · subst x
      exact iff_of_true (by simp [marked]) (hPB (by simp [marked]))
    have hx0 : x.val ≠ 0 := fun e => h0 (Fin.ext e)
    have hx1 : x.val ≠ 1 := fun e => h1 (Fin.ext e)
    let i : Fin 13 := ⟨x.val - 2, by omega⟩
    have hi : Fin.natAdd 2 i = x := Fin.ext (by change 2 + (x.val - 2) = x.val; omega)
    rw [← hi]
    change (Fin.natAdd 2 i ∈ insert (0 : Fin 15) (insert 1 (U.map (Fin.natAddEmb 2)))) ↔ _
    rw [mem_marked_iff]
    simp [U]
  have hUcard : U.card = 3 := by
    have he : U.card + 2 = B.card := (card_marked U).symm.trans (congrArg Finset.card hU)
    have := hcard B hB
    omega
  refine ⟨U, ⟨(memL U).mpr ⟨hUcard, hU ▸ hB⟩, ?_⟩, ?_⟩
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, hPB ((mem_marked_iff P i).mpr hi)⟩
  · intro V ⟨hV, hPV⟩
    have he : marked V = marked U :=
      (huniq _ ⟨((memL V).mp hV).2, marked_mono hPV⟩).trans hU.symm
    ext i
    simpa only [marked, mem_marked_iff] using
      (show Fin.natAdd 2 i ∈ marked V ↔ Fin.natAdd 2 i ∈ marked U from he ▸ Iff.rfl)

private lemma relabel_marked (S : Finset (Finset (Fin 15)))
    (hcard : ∀ B ∈ S, B.card = 5)
    (hcover : ∀ P : Finset (Fin 15), P.card = 4 → ∃! B ∈ S, P ⊆ B)
    (L : Finset (Finset (Fin 13))) (e : Equiv.Perm (Fin 13))
    (he : ∀ U ∈ L, insert 0 (insert 1 ((U.map e.toEmbedding).map (Fin.natAddEmb 2))) ∈ S) :
    ∃ S' : Finset (Finset (Fin 15)),
      (∀ B ∈ S', B.card = 5) ∧
      (∀ P : Finset (Fin 15), P.card = 4 → ∃! B ∈ S', P ⊆ B) ∧
      (∀ U ∈ L, insert 0 (insert 1 (U.map (Fin.natAddEmb 2))) ∈ S') := by
  let fin : Fin 2 ⊕ Fin 13 ≃ Fin 15 := finSumFinEquiv
  let perm := fin.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin 2)) e).trans fin)
  let f : Finset (Fin 15) ≃ Finset (Fin 15) := perm.finsetCongr
  let normalized := S.map f.symm.toEmbedding
  have mem_norm (B : Finset (Fin 15)) : B ∈ normalized ↔ f B ∈ S :=
    mem_map_equiv
  have hsub (P B : Finset (Fin 15)) : f P ⊆ f B ↔ P ⊆ B := map_subset_map
  have hsize (B : Finset (Fin 15)) : (f B).card = B.card := card_map _
  refine ⟨normalized, ?_, ?_, ?_⟩
  · intro B hB
    rw [← hsize B]
    exact hcard _ ((mem_norm B).mp hB)
  · intro P hP
    obtain ⟨B, ⟨hB, hPB⟩, huniq⟩ := hcover (f P) (by rw [hsize, hP])
    refine ⟨f.symm B, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_norm, f.apply_symm_apply]
      exact hB
    · rw [← hsub, f.apply_symm_apply]
      exact hPB
    · intro V ⟨hV, hPV⟩
      exact f.injective ((huniq _ ⟨(mem_norm V).mp hV, (hsub _ _).mpr hPV⟩).trans
        (f.apply_symm_apply B).symm)
  · intro U hU
    have h0 : perm (0 : Fin 15) = 0 := rfl
    have h1 : perm (1 : Fin 15) = 1 := rfl
    have hperm (i : Fin 13) : perm (Fin.natAdd 2 i) = Fin.natAdd 2 (e i) := by
      change fin (Equiv.sumCongr (Equiv.refl (Fin 2)) e (fin.symm (Fin.natAdd 2 i))) = _
      rw [show Fin.natAdd 2 i = fin (Sum.inr i) from rfl, fin.symm_apply_apply]
      rfl
    have hm : (U.map (Fin.natAddEmb 2)).map perm.toEmbedding =
        (U.map e.toEmbedding).map (Fin.natAddEmb 2) := by
      simp only [map_map]
      congr 1
      ext i
      exact congrArg Fin.val (hperm i)
    apply (mem_norm _).mpr
    change (insert (0 : Fin 15) (insert 1 (U.map (Fin.natAddEmb 2)))).map
      perm.toEmbedding ∈ S
    simpa only [map_insert, Equiv.toEmbedding_apply, h0, h1, hm] using he U hU

/-- The classification of Steiner triple systems on 13 points. -/
def H1 : Prop :=
  let cyclic : Finset (Finset (Fin 13)) := (univ : Finset (Fin 13)).biUnion fun i =>
    {{i, i + 1, i + 4}, {i, i + 2, i + 7}}
  let switched : Finset (Finset (Fin 13)) := cyclic \ {{0, 1, 4}, {0, 2, 7}, {1, 7, 9}, {2, 4, 9}} ∪
    {{0, 1, 7}, {0, 2, 4}, {1, 4, 9}, {2, 7, 9}}
  ∀ L : Finset (Finset (Fin 13)),
    (∀ U ∈ L, U.card = 3) →
    (∀ P : Finset (Fin 13), P.card = 2 → ∃! U ∈ L, P ⊆ U) →
    ∃ e : Equiv.Perm (Fin 13),
      (∀ U ∈ cyclic, U.map e.toEmbedding ∈ L) ∨
      (∀ U ∈ switched, U.map e.toEmbedding ∈ L)

/-- A marked pair with cyclic derived design cannot occur. -/
def H2 : Prop :=
  let cyclic : Finset (Finset (Fin 13)) := (univ : Finset (Fin 13)).biUnion fun i =>
    {{i, i + 1, i + 4}, {i, i + 2, i + 7}}
  ∀ S : Finset (Finset (Fin 15)),
    (∀ B ∈ S, B.card = 5) →
    (∀ T : Finset (Fin 15), T.card = 4 → ∃! B ∈ S, T ⊆ B) →
    (∀ U ∈ cyclic, insert 0 (insert 1 (U.map (Fin.natAddEmb 2))) ∈ S) →
    False

/-- A marked pair with the switched derived design cannot occur. -/
def H3 : Prop :=
  let cyclic : Finset (Finset (Fin 13)) := (univ : Finset (Fin 13)).biUnion fun i =>
    {{i, i + 1, i + 4}, {i, i + 2, i + 7}}
  let switched : Finset (Finset (Fin 13)) := cyclic \ {{0, 1, 4}, {0, 2, 7}, {1, 7, 9}, {2, 4, 9}} ∪
    {{0, 1, 7}, {0, 2, 4}, {1, 4, 9}, {2, 7, 9}}
  ∀ S : Finset (Finset (Fin 15)),
    (∀ B ∈ S, B.card = 5) →
    (∀ T : Finset (Fin 15), T.card = 4 → ∃! B ∈ S, T ⊆ B) →
    (∀ U ∈ switched, insert 0 (insert 1 (U.map (Fin.natAddEmb 2))) ∈ S) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H1_R1.H2 := by
  rintro h1 h2 h3 ⟨S, hcard, hcover⟩
  obtain ⟨L, hLcard, hLcover, hLmem⟩ := exists_derived_system S hcard hcover
  obtain ⟨e, hcyclic | hswitched⟩ := h1 L hLcard hLcover
  · obtain ⟨T, hTcard, hTcover, hT⟩ :=
      relabel_marked S hcard hcover _ e (fun U hU => hLmem _ (hcyclic U hU))
    exact h2 T hTcard hTcover hT
  · obtain ⟨T, hTcard, hTcover, hT⟩ :=
      relabel_marked S hcard hcover _ e (fun U hU => hLmem _ (hswitched U hU))
    exact h3 T hTcard hTcover hT

end OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H1_R1_H2_R1
