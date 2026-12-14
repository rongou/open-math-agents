import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Reduction RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1 of step RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4
-- Credit: @tic-top

/-!
# The rest of the `a = 6` pivot is a degree-eight configuration

Vertex `0` has degree seven here: the neighbour `1` in `L` and six neighbours `A` in `R`. Put the
deleted vertex `w` back (adjacent to exactly `L = {0..9}`) and delete vertex `0` instead; relabel
`w` as `0`. The result is again a `K4`-free graph on `24` vertices without independent `5`-sets
(a `K4` through `w` is a triangle in `L`, an independent `5`-set through `w` is an independent
`4`-set in `R`). In it the eight vertices `T = {w, 1} ∪ A`, the neighbourhood of the deleted
vertex, span no triangle: one through `w` needs two `T`-neighbours of `w`, which has only `1`;
one avoiding `w` closes a `K4` with the old vertex `0`. The sixteen vertices outside `T` (the
non-neighbours `M8 ∪ (R \ A)` of the old vertex `0`) carry no independent `4`-set: it would close an
independent `5`-set with the old vertex `0`. This contradicts the degree-eight case of
`R(4,5) = 25` (hypothesis `H1` of the root reduction `R1`).

That case follows from the `(4,4;16)` classification `H1` and the two gluing exclusions `H2` and
`H3`, stated verbatim as the hypotheses of the reduction `R1.H1.R1`; its `main` is copied below as
`degree_eight`.
-/

open Finset SimpleGraph

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1

/-- Classify the possible sixteen-vertex outside graphs up to relabeling. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 16), G.CliqueFree 4 → Gᶜ.CliqueFree 4 →
    ∃ word : Nat, (word = 0xcb94e332f53ae143a3b6933356490b ∨
      word = 0xacb96354eb266b51b2b6553699403b) ∧
      ∃ e : Fin 16 ≃ Fin 16, ∀ i j : Fin 16, i < j →
        (G.Adj (e i) (e j) ↔ word.testBit (j.val*(j.val-1)/2+i.val) = true)

/-- The first outside graph admits no gluing to a triangle-free eight-set. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (G.comap (Fin.castAdd 16 : Fin 8 → Fin 24)).CliqueFree 3 →
    (∀ i j : Fin 16, i < j →
      (G.Adj (Fin.natAdd 8 i) (Fin.natAdd 8 j) ↔
        (0xcb94e332f53ae143a3b6933356490b : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) → False

/-- The second outside graph admits no gluing to a triangle-free eight-set. -/
def H3 : Prop :=
  ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (G.comap (Fin.castAdd 16 : Fin 8 → Fin 24)).CliqueFree 3 →
    (∀ i j : Fin 16, i < j →
      (G.Adj (Fin.natAdd 8 i) (Fin.natAdd 8 j) ↔
        (0xacb96354eb266b51b2b6553699403b : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) → False

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.lean
private theorem exclude_of_labels {G : SimpleGraph (Fin 24)}
    (hG : G.CliqueFree 4) (hC : Gᶜ.CliqueFree 5)
    (inner : Fin 8 ↪ Fin 24) (outer : Fin 16 ↪ Fin 24)
    (apart : Disjoint (Set.range inner) (Set.range outer))
    (triangleFree : (G.comap inner).CliqueFree 3) (word : Nat)
    (fixed : ∀ i j : Fin 16, i < j →
      (G.Adj (outer i) (outer j) ↔ word.testBit (j.val*(j.val-1)/2+i.val) = true))
    (exclude : ∀ K : SimpleGraph (Fin 24), K.CliqueFree 4 → Kᶜ.CliqueFree 5 →
      (K.comap (Fin.castAdd 16 : Fin 8 → Fin 24)).CliqueFree 3 →
      (∀ i j : Fin 16, i < j →
        (K.Adj (Fin.natAdd 8 i) (Fin.natAdd 8 j) ↔
          word.testBit (j.val*(j.val-1)/2+i.val) = true)) → False) : False := by
  let joined := Fin.Embedding.append apart
  let e : Fin 24 ≃ Fin 24 := Equiv.ofBijective joined
    ⟨joined.injective,Finite.surjective_of_injective joined.injective⟩
  have el (i : Fin 8) : e (Fin.castAdd 16 i) = inner i := Fin.append_left inner outer i
  have er (i : Fin 16) : e (Fin.natAdd 8 i) = outer i := Fin.append_right inner outer i
  let K := G.comap e
  have iso : K ≃g G := SimpleGraph.Iso.comap e G
  have hK : K.CliqueFree 4 := hG.comap iso.toEmbedding.isContained
  have hKC : Kᶜ.CliqueFree 5 :=
    hC.comap (SimpleGraph.Embedding.complEquiv iso.toEmbedding).isContained
  have block : K.comap (Fin.castAdd 16 : Fin 8 → Fin 24) = G.comap inner := by
    ext i j
    change G.Adj (e (Fin.castAdd 16 i)) (e (Fin.castAdd 16 j)) ↔ G.Adj (inner i) (inner j)
    rw [el,el]
  apply exclude K hK hKC (block.symm ▸ triangleFree)
  intro i j hij
  change G.Adj (e (Fin.natAdd 8 i)) (e (Fin.natAdd 8 j)) ↔ _
  rw [er,er]
  exact fixed i j hij

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.lean
/-- The degree-eight case of `R(4,5) = 25` (the theorem `main` of the reduction `R1.H1.R1`). -/
theorem degree_eight (classify : H1) (first : H2) (second : H3) :
    OMA.R_RamseyNumbers_ramsey_number_four_five_R1.H1 := by
  classical
  intro G hG hC T eight
  by_cases htri : ∃ S ⊆ T, G.IsNClique 3 S
  · exact Or.inl htri
  by_cases hind : ∃ S : Finset (Fin 24), Disjoint S T ∧ Gᶜ.IsNClique 4 S
  · exact Or.inr hind
  exfalso
  have sixteen : Tᶜ.card = 16 := by rw [Finset.card_compl, Fintype.card_fin, eight]
  let inner : Fin 8 ↪ Fin 24 :=
    (T.equivFinOfCardEq eight).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ T))
  let outer : Fin 16 ↪ Fin 24 :=
    (Tᶜ.equivFinOfCardEq sixteen).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ Tᶜ))
  have hin (i : Fin 8) : inner i ∈ T := ((T.equivFinOfCardEq eight).symm i).property
  have hout (i : Fin 16) : outer i ∉ T :=
    Finset.mem_compl.mp ((Tᶜ.equivFinOfCardEq sixteen).symm i).property
  have innerFree : (G.comap inner).CliqueFree 3 := by
    intro S clique
    refine htri ⟨S.map inner,?_ , OMA.R_RamseyNumbers_ramsey_number_four_five_R1.map_clique
      (SimpleGraph.Embedding.comap inner G) clique⟩
    intro w hw
    obtain ⟨i,_,rfl⟩ := mem_map.mp hw
    exact hin i
  let O := G.comap outer
  let embed : O ↪g G := SimpleGraph.Embedding.comap outer G
  have outerFree : O.CliqueFree 4 := hG.comap embed.isContained
  have outerCompFree : Oᶜ.CliqueFree 4 := by
    intro S clique
    have mapped : Gᶜ.IsNClique 4 (S.map outer) :=
      OMA.R_RamseyNumbers_ramsey_number_four_five_R1.map_clique
        (SimpleGraph.Embedding.complEquiv embed) clique
    refine hind ⟨S.map outer,Finset.disjoint_left.mpr ?_,mapped⟩
    intro w hw ht
    obtain ⟨i,_,rfl⟩ := mem_map.mp hw
    exact hout i ht
  obtain ⟨word,cases,e,fixed⟩ := classify O outerFree outerCompFree
  let outer' := e.toEmbedding.trans outer
  have apart : Disjoint (Set.range inner) (Set.range outer') := by
    apply Set.disjoint_left.mpr
    rintro w ⟨i,rfl⟩ ⟨j,he⟩
    exact hout (e j) (he.symm ▸ hin i)
  have edges (i j : Fin 16) (hij : i < j) :
      G.Adj (outer' i) (outer' j) ↔ word.testBit (j.val*(j.val-1)/2+i.val) = true :=
    fixed i j hij
  rcases cases with rfl | rfl
  · exact exclude_of_labels hG hC inner outer' apart innerFree _ edges first
  · exact exclude_of_labels hG hC inner outer' apart innerFree _ edges second

/-- Dropping one vertex of an `(n+1)`-clique leaves an `n`-clique. -/
theorem clique_erase {G : SimpleGraph (Fin 24)} {n : ℕ} {S : Finset (Fin 24)}
    (h : G.IsNClique (n + 1) S) {a : Fin 24} (ha : a ∈ S) : G.IsNClique n (S.erase a) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    exact h.1 (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy
  · rw [Finset.card_erase_of_mem ha, h.2]
    omega

/-- A clique stays a clique in a graph with more edges on it. -/
theorem nclique_of_adj {G G' : SimpleGraph (Fin 24)} {n : ℕ} {S : Finset (Fin 24)}
    (h : G.IsNClique n S) (hadj : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → G'.Adj x y) :
    G'.IsNClique n S := by
  refine ⟨?_, h.2⟩
  intro x hx y hy hxy
  exact hadj x hx y hy (h.1 hx hy hxy)

theorem main : H1 → H2 → H3 →
    OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro classify first second G inst hK hI L M8 R hTri hInd h01 hM8 hLdeg hA hLR hMdeg hMsum
    hRdeg hRL
  have hLmem : ∀ v : Fin 24, v ∈ L ↔ v.val < 10 := fun v => by simp [L]
  have hMmem : ∀ v : Fin 24, v ∈ M8 ↔ 2 ≤ v.val ∧ v.val < 10 := fun v => by simp [M8]
  have hRmem : ∀ v : Fin 24, v ∈ R ↔ 10 ≤ v.val := fun v => by simp [R]
  set A := R.filter (G.Adj 0) with hAdef
  have hAmem : ∀ v, v ∈ A ↔ 10 ≤ v.val ∧ G.Adj 0 v := fun v => by
    rw [hAdef, Finset.mem_filter, hRmem]
  -- the deleted vertex `w` put back at label `0`, the old vertex `0` deleted
  let H : SimpleGraph (Fin 24) := SimpleGraph.fromRel
    (fun u v : Fin 24 => (u = 0 ∧ v.val < 10) ∨ (u ≠ 0 ∧ v ≠ 0 ∧ G.Adj u v))
  have adjH : ∀ u v : Fin 24, u ≠ 0 → v ≠ 0 → (H.Adj u v ↔ G.Adj u v) := by
    intro u v hu hv
    show (SimpleGraph.fromRel _).Adj u v ↔ _
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, (⟨h, _⟩ | ⟨_, _, h⟩) | (⟨h, _⟩ | ⟨_, _, h⟩)⟩
      · exact absurd h hu
      · exact h
      · exact absurd h hv
      · exact h.symm
    · intro h
      exact ⟨G.ne_of_adj h, Or.inl (Or.inr ⟨hu, hv, h⟩)⟩
  have adjH0 : ∀ v : Fin 24, v ≠ 0 → (H.Adj 0 v ↔ v.val < 10) := by
    intro v hv
    show (SimpleGraph.fromRel _).Adj 0 v ↔ _
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, (⟨_, h⟩ | ⟨h, _, _⟩) | (⟨h, _⟩ | ⟨_, h, _⟩)⟩
      · exact h
      · exact absurd rfl h
      · exact absurd h hv
      · exact absurd rfl h
    · intro h
      exact ⟨fun h' => hv h'.symm, Or.inl (Or.inl ⟨rfl, h⟩)⟩
  have cadj : ∀ u v : Fin 24, u ≠ 0 → v ≠ 0 → Hᶜ.Adj u v → Gᶜ.Adj u v := by
    intro u v hu hv h
    rw [SimpleGraph.compl_adj] at h ⊢
    exact ⟨h.1, fun h' => h.2 ((adjH u v hu hv).mpr h')⟩
  -- `H` is `K4`-free: a `K4` through `w` is a triangle in `L`
  have hK' : H.CliqueFree 4 := by
    intro S hS
    by_cases h0 : (0 : Fin 24) ∈ S
    · have hS3 : H.IsNClique 3 (S.erase 0) := clique_erase hS h0
      apply hTri (S.erase 0) _ (nclique_of_adj hS3 fun x hx y hy hxy =>
        (adjH x y (Finset.ne_of_mem_erase hx) (Finset.ne_of_mem_erase hy)).mp hxy)
      intro v hv
      rw [hLmem]
      exact (adjH0 v (Finset.ne_of_mem_erase hv)).mp
        (hS.1 h0 (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv).symm)
    · exact hK S (nclique_of_adj hS fun x hx y hy hxy =>
        (adjH x y (by rintro rfl; exact h0 hx) (by rintro rfl; exact h0 hy)).mp hxy)
  -- `H` has no independent `5`-set: one through `w` is an independent `4`-set in `R`
  have hI' : Hᶜ.CliqueFree 5 := by
    intro S hS
    by_cases h0 : (0 : Fin 24) ∈ S
    · have hS4 : Hᶜ.IsNClique 4 (S.erase 0) := clique_erase hS h0
      apply hInd (S.erase 0) _ (nclique_of_adj hS4 fun x hx y hy hxy =>
        cadj x y (Finset.ne_of_mem_erase hx) (Finset.ne_of_mem_erase hy) hxy)
      intro v hv
      rw [hRmem]
      have hne := Finset.ne_of_mem_erase hv
      have hadj := hS.1 h0 (Finset.mem_of_mem_erase hv) (Ne.symm hne)
      rw [SimpleGraph.compl_adj, adjH0 v hne] at hadj
      have := hadj.2
      omega
    · exact hI S (nclique_of_adj hS fun x hx y hy hxy =>
        cadj x y (by rintro rfl; exact h0 hx) (by rintro rfl; exact h0 hy) hxy)
  -- the neighbourhood of the old vertex `0`
  have h0A : (0 : Fin 24) ∉ A := fun h => absurd ((hAmem 0).mp h).1 (by decide)
  have h1A : (1 : Fin 24) ∉ A := fun h => absurd ((hAmem 1).mp h).1 (by decide)
  have h0T : (0 : Fin 24) ∉ insert 1 A := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · exact absurd h (by decide)
    · exact h0A h
  have hT : (insert 0 (insert 1 A)).card = 8 := by
    rw [Finset.card_insert_of_notMem h0T, Finset.card_insert_of_notMem h1A, hA]
  rcases degree_eight classify first second H hK' hI' (insert 0 (insert 1 A)) hT with
    ⟨S, hST, hS⟩ | ⟨S, hdisj, hS⟩
  · by_cases h0 : (0 : Fin 24) ∈ S
    · -- `w` has the single neighbour `1` in `T`
      have hS2 : H.IsNClique 2 (S.erase 0) := clique_erase hS h0
      have hsub : S.erase 0 ⊆ {1} := by
        intro v hv
        have hne := Finset.ne_of_mem_erase hv
        have hvS := Finset.mem_of_mem_erase hv
        have hadj := (adjH0 v hne).mp (hS.1 h0 hvS (Ne.symm hne))
        rcases Finset.mem_insert.mp (hST hvS) with h | h
        · exact absurd h hne
        rcases Finset.mem_insert.mp h with h | h
        · exact Finset.mem_singleton.mpr h
        · have := ((hAmem v).mp h).1
          omega
      have hle := Finset.card_le_card hsub
      rw [hS2.2, Finset.card_singleton] at hle
      omega
    · -- a triangle in `{1} ∪ A` closes a `K4` with the old vertex `0`
      apply hK (insert 0 S)
      have hG3 : G.IsNClique 3 S := nclique_of_adj hS fun x hx y hy hxy =>
        (adjH x y (by rintro rfl; exact h0 hx) (by rintro rfl; exact h0 hy)).mp hxy
      refine hG3.insert ?_
      intro b hb
      rcases Finset.mem_insert.mp (hST hb) with h | h
      · subst h
        exact absurd hb h0
      rcases Finset.mem_insert.mp h with h | h
      · rw [h]
        exact h01
      · exact ((hAmem b).mp h).2
  · -- an independent `4`-set outside `T` closes an independent `5`-set with the old vertex `0`
    have h0S : (0 : Fin 24) ∉ S := fun h =>
      Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self _ _)
    have h1S : (1 : Fin 24) ∉ S := fun h =>
      Finset.disjoint_left.mp hdisj h (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    apply hI (insert 0 S)
    have hG4 : Gᶜ.IsNClique 4 S := nclique_of_adj hS fun x hx y hy hxy =>
      cadj x y (by rintro rfl; exact h0S hx) (by rintro rfl; exact h0S hy) hxy
    refine hG4.insert ?_
    intro b hb
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact h0S hb
    have hb1 : b ≠ 1 := by
      rintro rfl
      exact h1S hb
    have hbA : b ∉ A := fun h => Finset.disjoint_left.mp hdisj hb
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    rw [SimpleGraph.compl_adj]
    refine ⟨Ne.symm hb0, fun hadj => ?_⟩
    by_cases hb10 : b.val < 10
    · apply hM8 b _ hadj
      rw [hMmem]
      have hb0' : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
      have hb1' : b.val ≠ 1 := fun h => hb1 (Fin.ext h)
      omega
    · exact hbA ((hAmem b).mpr ⟨by omega, hadj⟩)

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
