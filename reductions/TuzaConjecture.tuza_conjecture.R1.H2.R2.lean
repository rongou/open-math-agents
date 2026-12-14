import OMAReductions.R_TuzaConjecture_tuza_conjecture_R1
import Mathlib.Combinatorics.Hall.Finite

-- Credit: @samuelmichelich (Codex, gpt-6.2-sol)

/-!
If there are at most three triangles per unit of maximum packing size,
repeatedly pair two triangles sharing an edge. One edge per pair and
one per unmatched triangle gives a cover. The unmatched triangles are
edge-disjoint, so twice the cover size is bounded by the number of
triangles plus the maximum packing size. Four packing classes also suffice:
pair the classes and cover each pair with at most one packing's worth of
edges by Hall's theorem. The two remaining classes distinguish whether
an edge supports five or more triangles.
-/

namespace OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R2

open TuzaConjecture

/-- Recursively pair intersecting members until the unpaired members form a packing.
Choose one point for each pair and each unpaired member. -/
theorem pair_cover {α β : Type*} [DecidableEq α] [DecidableEq β]
    (members : Finset α) (incidence : β → α → Prop)
    (nonempty : ∀ a ∈ members, ∃ b, incidence b a) :
    ∃ cover : Finset β, ∃ packing : Finset α,
      packing ⊆ members ∧
      (∀ a ∈ members, ∃ b ∈ cover, incidence b a) ∧
      (∀ a ∈ packing, ∀ a' ∈ packing, a ≠ a' → ∀ b, incidence b a → ¬ incidence b a') ∧
      (∀ b ∈ cover, ∃ a ∈ members, incidence b a) ∧
      2 * cover.card ≤ members.card + packing.card := by
  classical
  induction members using Finset.strongInductionOn with
  | _ members ih =>
    by_cases overlap : ∃ a ∈ members, ∃ a' ∈ members, a ≠ a' ∧
        ∃ b, incidence b a ∧ incidence b a'
    · obtain ⟨a, ha, a', ha', distinct, b, hba, hba'⟩ := overlap
      let rest := (members.erase a).erase a'
      have smaller : rest ⊂ members :=
        Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset a' (members.erase a))
          (Finset.erase_ssubset ha)
      have removed : rest.card + 2 = members.card := by
        have ha'rest : a' ∈ members.erase a := Finset.mem_erase.mpr ⟨distinct.symm, ha'⟩
        dsimp [rest]
        rw [Finset.card_erase_of_mem ha'rest, Finset.card_erase_of_mem ha]
        have first := Finset.card_pos.mpr ⟨a', ha'rest⟩
        rw [Finset.card_erase_of_mem ha] at first
        omega
      obtain ⟨C, P, hP, hC, separate, eligible, count⟩ :=
        ih rest smaller (fun x hx => nonempty x (smaller.subset hx))
      refine ⟨insert b C, P, hP.trans smaller.subset, ?_, separate, ?_, ?_⟩
      · intro x hx
        by_cases first : x = a
        · exact ⟨b, Finset.mem_insert_self _ _, first ▸ hba⟩
        by_cases second : x = a'
        · exact ⟨b, Finset.mem_insert_self _ _, second ▸ hba'⟩
        have still : x ∈ rest := Finset.mem_erase.mpr ⟨second, Finset.mem_erase.mpr ⟨first, hx⟩⟩
        obtain ⟨edge, he, hit⟩ := hC x still
        exact ⟨edge, Finset.mem_insert_of_mem he, hit⟩
      · intro edge he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact ⟨a, ha, hba⟩
        obtain ⟨x, hx, hit⟩ := eligible edge he
        exact ⟨x, smaller.subset hx, hit⟩
      · have size := Finset.card_insert_le b C
        omega
    · let choosePoint (a : members) : β := Classical.choose (nonempty a a.2)
      let cover := members.attach.image choosePoint
      have size : cover.card ≤ members.card := by
        calc
          cover.card ≤ members.attach.card := Finset.card_image_le
          _ = _ := Finset.card_attach
      refine ⟨cover, members, Finset.Subset.rfl, ?_, ?_, ?_, by omega⟩
      · intro a ha
        exact ⟨choosePoint ⟨a, ha⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
          Classical.choose_spec (nonempty a ha)⟩
      · intro a ha a' ha' distinct b hit hits'
        exact overlap ⟨a, ha, a', ha', distinct, b, hit, hits'⟩
      · intro b hb
        obtain ⟨a, _, equal⟩ := Finset.mem_image.mp hb
        exact ⟨a, a.2, equal ▸ Classical.choose_spec (nonempty a a.2)⟩

/-- The number of members alone suffices when it is at most three times
an upper bound on the packing size. -/
theorem cover_from_member_count {α β : Type*} [DecidableEq α] [DecidableEq β]
    (members : Finset α) (incidence : β → α → Prop) (packingBound : ℕ)
    (nonempty : ∀ a ∈ members, ∃ b, incidence b a)
    (triangleCount : members.card ≤ 3 * packingBound)
    (bound : ∀ P : Finset α, P ⊆ members →
      (∀ a ∈ P, ∀ a' ∈ P, a ≠ a' → ∀ b, incidence b a → ¬ incidence b a') → P.card ≤ packingBound) :
    ∃ C : Finset β, (∀ a ∈ members, ∃ b ∈ C, incidence b a) ∧
      (∀ b ∈ C, ∃ a ∈ members, incidence b a) ∧ C.card ≤ 2 * packingBound := by
  obtain ⟨C, P, hP, hits, pairwise, used, count⟩ := pair_cover members incidence nonempty
  have maxP := bound P hP pairwise
  exact ⟨C, hits, used, by omega⟩

/-- Tuza's bound holds when the number of triangles is at most three times
its edge-disjoint packing number. -/
theorem at_most_three_times_packing {V : Type} [Fintype V] (G : SimpleGraph V) [DecidablePred (G.IsNClique 3)]
    (sparse : ((Finset.univ : Finset (Finset V)).filter (fun T => G.IsNClique 3 T)).card ≤
      3 * trianglePackingNumber G) :
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G := by
  classical
  let triangles := (Finset.univ : Finset (Finset V)).filter (fun T => G.IsNClique 3 T)
  have triangle (T : Finset V) : T ∈ triangles ↔ G.IsNClique 3 T := by
    simp [triangles]
  let hits (e : G.edgeSet) (T : Finset V) : Prop := ∀ x ∈ e.val, x ∈ T
  have edgeInside {x y : V} {T : Finset V} (hx : x ∈ T) (hy : y ∈ T) :
      ∀ z ∈ s(x, y), z ∈ T := by
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hx
    · exact hy
  have hasEdge (T : Finset V) (hT : T ∈ triangles) : ∃ e : G.edgeSet, hits e T := by
    have clique := (triangle T).mp hT
    have size := clique.card_eq
    obtain ⟨x, hx, y, hy, different⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    have edge : s(x, y) ∈ G.edgeSet := (G.mem_edgeSet).mpr (clique.1 hx hy different)
    exact ⟨⟨s(x, y), edge⟩, edgeInside hx hy⟩
  have maximum (P : Finset (Finset V)) (hP : P ⊆ triangles)
      (pack : ∀ T ∈ P, ∀ U ∈ P, T ≠ U → ∀ e, hits e T → ¬ hits e U) :
      P.card ≤ trianglePackingNumber G := by
    have valid : IsTrianglePacking G (P : Set (Finset V)) := by
      refine ⟨fun T hT => (triangle T).mp (hP hT), ?_⟩
      intro T hT U hU different
      apply (Set.ncard_le_one (s := (T : Set V) ∩ (U : Set V))).mpr
      intro x hx y hy
      by_contra distinct
      have clique := (triangle T).mp (hP hT)
      have edge : s(x, y) ∈ G.edgeSet := (G.mem_edgeSet).mpr (clique.1 hx.1 hy.1 distinct)
      exact pack T hT U hU different ⟨s(x, y), edge⟩ (edgeInside hx.1 hy.1) (edgeInside hx.2 hy.2)
    have bounded : BddAbove {n | ∃ Q : Set (Finset V), IsTrianglePacking G Q ∧ Q.ncard = n} :=
      ⟨Nat.card (Finset V), fun _ ⟨Q, _, size⟩ => size ▸ Set.ncard_le_card Q⟩
    exact le_csSup bounded ⟨P, valid, by simp⟩
  obtain ⟨C, covering, _, cardinality⟩ := cover_from_member_count
    triangles hits (trianglePackingNumber G) hasEdge sparse maximum
  let liftEdge : G.edgeSet ↪ Sym2 V := ⟨Subtype.val, Subtype.val_injective⟩
  let edges : Finset (Sym2 V) := C.map liftEdge
  have valid : IsTriangleCover G (edges : Set (Sym2 V)) := by
    constructor
    · intro e he
      obtain ⟨edge, _, rfl⟩ := Finset.mem_map.mp he
      exact edge.2
    · intro T hT
      obtain ⟨edge, member, hit⟩ := covering T ((triangle T).mpr hT)
      exact ⟨edge, Finset.mem_map.mpr ⟨edge, member, rfl⟩, hit⟩
  have smallest : triangleCoverNumber G ≤ edges.card :=
    Nat.sInf_le ⟨edges, valid, by simp⟩
  exact smallest.trans (by simpa [edges] using cardinality)

/-- A bipartition into two packings can be covered at the price of one packing.
Adjoin dummy right-hand members to apply Hall's theorem, then pick one point
for each right-hand member or unmatched left-hand member. -/
theorem cover_two_classes {L R β : Type*} [Fintype L] [Fintype R] [DecidableEq β]
    (left : β → L → Prop) (right : β → R → Prop) (cap : ℕ)
    (leftHas : ∀ l, ∃ b, left b l) (rightHas : ∀ r, ∃ b, right b r)
    (packingBound : ∀ (S : Finset L) (T : Finset R),
      (∀ l ∈ S, ∀ r ∈ T, ∀ b, left b l → ¬ right b r) → S.card + T.card ≤ cap) :
    ∃ C : Finset β, (∀ l, ∃ b ∈ C, left b l) ∧ (∀ r, ∃ b ∈ C, right b r) ∧ C.card ≤ cap := by
  classical
  let d := cap - Fintype.card R
  have rightSize : Fintype.card R ≤ cap := by
    simpa using packingBound ∅ Finset.univ (by simp)
  let neighbors (l : L) : Finset R := Finset.univ.filter (fun r => ∃ b, left b l ∧ right b r)
  let eligible (l : L) : Finset (R ⊕ Fin d) := (neighbors l).disjSum Finset.univ
  have hall (S : Finset L) : S.card ≤ (S.biUnion eligible).card := by
    rcases S.eq_empty_or_nonempty with rfl | someLeft
    · simp
    let seen := S.biUnion neighbors
    let spared := Finset.univ \ seen
    have across : ∀ l ∈ S, ∀ r ∈ spared, ∀ b, left b l → ¬ right b r := by
      intro l hl r hr b hbl hbr
      have excluded : r ∉ seen := (Finset.mem_sdiff.mp hr).2
      exact excluded (Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, b, hbl, hbr⟩⟩)
    have bound := packingBound S spared across
    have counted : spared.card + seen.card = Fintype.card R := by
      simpa [spared] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ seen)
    have combined : S.biUnion eligible = seen.disjSum (Finset.univ : Finset (Fin d)) := by
      ext x
      cases x with
      | inl r => simp [eligible, seen, Finset.mem_biUnion]
      | inr i => simpa [eligible, Finset.mem_biUnion] using (show ∃ a, a ∈ S from someLeft)
    rw [combined, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
    dsimp [d]
    omega
  obtain ⟨matchTo, injective, matchMem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' eligible).mp hall
  have shared {l : L} {r : R} (equal : matchTo l = Sum.inl r) : ∃ b, left b l ∧ right b r := by
    have member := matchMem l
    rw [equal] at member
    exact (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp member)).2
  let rightPoint (r : R) : β :=
    if linked : ∃ l, matchTo l = Sum.inl r then
      Classical.choose (shared (Classical.choose_spec linked))
    else Classical.choose (rightHas r)
  have rightCovered (r : R) : right (rightPoint r) r := by
    unfold rightPoint
    split
    next linked => exact (Classical.choose_spec (shared (Classical.choose_spec linked))).2
    next => exact Classical.choose_spec (rightHas r)
  have leftCovered {l : L} {r : R} (equal : matchTo l = Sum.inl r) : left (rightPoint r) l := by
    let linked : ∃ a, matchTo a = Sum.inl r := ⟨l, equal⟩
    have same : Classical.choose linked = l := injective ((Classical.choose_spec linked).trans equal.symm)
    unfold rightPoint
    rw [dif_pos linked]
    exact same ▸ (Classical.choose_spec (shared (Classical.choose_spec linked))).1
  let missed : Finset L := Finset.univ.filter (fun l => ∃ i, matchTo l = Sum.inr i)
  have limit : missed.card ≤ d := by
    calc
      missed.card ≤ ((∅ : Finset R).disjSum (Finset.univ : Finset (Fin d))).card := by
        apply Finset.card_le_card_of_injOn matchTo ?_ injective.injOn
        intro l hl
        obtain ⟨i, equal⟩ := (Finset.mem_filter.mp hl).2
        rw [equal]
        simp
      _ = d := by simp
  let fallback (l : L) : β := Classical.choose (leftHas l)
  let Cright := (Finset.univ : Finset R).image rightPoint
  let Cleft := missed.image fallback
  have countR : Cright.card ≤ Fintype.card R := Finset.card_image_le.trans_eq Finset.card_univ
  have countL : Cleft.card ≤ d := Finset.card_image_le.trans limit
  have countBoth : (Cright ∪ Cleft).card ≤ Cright.card + Cleft.card := Finset.card_union_le _ _
  refine ⟨Cright ∪ Cleft, ?_, ?_, ?_⟩
  · intro l
    cases equal : matchTo l with
    | inl r =>
      have member : rightPoint r ∈ Cright := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact ⟨rightPoint r, Finset.mem_union_left _ member, leftCovered equal⟩
    | inr i =>
      have missing : l ∈ missed := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, equal⟩
      have member : fallback l ∈ Cleft := Finset.mem_image_of_mem _ missing
      exact ⟨fallback l, Finset.mem_union_right _ member, Classical.choose_spec (leftHas l)⟩
  · intro r
    have member : rightPoint r ∈ Cright := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact ⟨rightPoint r, Finset.mem_union_left _ member, rightCovered r⟩
  · dsimp [d] at countL
    omega

/-- Four packing classes suffice, by covering the union of each pair at the cost
of a single maximum packing. -/
theorem cover_four_classes {α β : Type*} [DecidableEq α] [DecidableEq β]
    (members : Finset α) (incidence : β → α → Prop) (color : α → Fin 4) (cap : ℕ)
    (nonempty : ∀ a ∈ members, ∃ b, incidence b a)
    (separate : ∀ a ∈ members, ∀ a' ∈ members, a ≠ a' → color a = color a' →
      ∀ b, incidence b a → ¬ incidence b a')
    (bound : ∀ P : Finset α, P ⊆ members →
      (∀ a ∈ P, ∀ a' ∈ P, a ≠ a' → ∀ b, incidence b a → ¬ incidence b a') → P.card ≤ cap) :
    ∃ C : Finset β, (∀ a ∈ members, ∃ b ∈ C, incidence b a) ∧ C.card ≤ 2 * cap := by
  classical
  have coverPair (i j : Fin 4) (distinct : i ≠ j) :
      ∃ C : Finset β, (∀ a ∈ members, color a = i ∨ color a = j → ∃ b ∈ C, incidence b a) ∧
      C.card ≤ cap := by
    let li := members.filter (fun a => color a = i)
    let rj := members.filter (fun a => color a = j)
    let underlying (u : Finset α) : u ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
    have leftIndex (a : li) : (a : α) ∈ members ∧ color a = i := Finset.mem_filter.mp a.2
    have rightIndex (a : rj) : (a : α) ∈ members ∧ color a = j := Finset.mem_filter.mp a.2
    have hallBound (S : Finset li) (T : Finset rj)
        (across : ∀ l ∈ S, ∀ r ∈ T, ∀ b, incidence b l → ¬ incidence b r) :
        S.card + T.card ≤ cap := by
      have disjoint : Disjoint (S.map (underlying li)) (T.map (underlying rj)) := by
        apply Finset.disjoint_left.mpr
        intro a sa ta
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp sa
        obtain ⟨y, _, equality⟩ := Finset.mem_map.mp ta
        have same : (y : α) = (x : α) := equality
        exact distinct ((leftIndex x).2.symm.trans ((congrArg color same).symm.trans (rightIndex y).2))
      have total : (S.map (underlying li) ∪ T.map (underlying rj)).card = S.card + T.card := by
        rw [Finset.card_union_of_disjoint disjoint, Finset.card_map, Finset.card_map]
      rw [← total]
      apply bound _ ?_ ?_
      · intro a member
        rcases Finset.mem_union.mp member with l | r
        · obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp l
          exact (leftIndex x).1
        · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp r
          exact (rightIndex y).1
      · intro a ha a' ha' neq b hab hab'
        rcases Finset.mem_union.mp ha with ll | lr <;> rcases Finset.mem_union.mp ha' with rl | rr
        · obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ll
          obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp rl
          exact separate x (leftIndex x).1 y (leftIndex y).1 neq
            ((leftIndex x).2.trans (leftIndex y).2.symm) b hab hab'
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ll
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp rr
          exact across x hx y hy b hab hab'
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp lr
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp rl
          exact across y hy x hx b hab' hab
        · obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp lr
          obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp rr
          exact separate x (rightIndex x).1 y (rightIndex y).1 neq
            ((rightIndex x).2.trans (rightIndex y).2.symm) b hab hab'
    obtain ⟨C, coversL, coversR, count⟩ := cover_two_classes
      (fun b (l : li) => incidence b l) (fun b (r : rj) => incidence b r) cap
      (fun l => nonempty l (leftIndex l).1) (fun r => nonempty r (rightIndex r).1) hallBound
    refine ⟨C, ?_, count⟩
    intro a ha side
    rcases side with left | right
    · exact coversL ⟨a, Finset.mem_filter.mpr ⟨ha, left⟩⟩
    · exact coversR ⟨a, Finset.mem_filter.mpr ⟨ha, right⟩⟩
  obtain ⟨C, coversC, countC⟩ := coverPair 0 1 (by decide)
  obtain ⟨D, coversD, countD⟩ := coverPair 2 3 (by decide)
  refine ⟨C ∪ D, ?_, ?_⟩
  · intro a ha
    have side : ∀ i : Fin 4, (i = 0 ∨ i = 1) ∨ (i = 2 ∨ i = 3) := by decide +kernel
    rcases side (color a) with first | second
    · obtain ⟨b, hb, hit⟩ := coversC a ha first
      exact ⟨b, Finset.mem_union_left _ hb, hit⟩
    · obtain ⟨b, hb, hit⟩ := coversD a ha second
      exact ⟨b, Finset.mem_union_right _ hb, hit⟩
  · have unionBound := Finset.card_union_le C D
    omega

/-- Four edge-disjoint packing classes suffice for Tuza's bound. -/
theorem four_packing_classes {V : Type} [Fintype V] (G : SimpleGraph V)
    (color : Finset V → Fin 4)
    (coloring : ∀ T U : Finset V, G.IsNClique 3 T → G.IsNClique 3 U → T ≠ U →
      color T = color U → ∀ e ∈ G.edgeSet, (∀ x ∈ e, x ∈ T) → ¬ (∀ x ∈ e, x ∈ U)) :
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G := by
  classical
  let triangles := (Finset.univ : Finset (Finset V)).filter (fun T => G.IsNClique 3 T)
  have triangle (T : Finset V) : T ∈ triangles ↔ G.IsNClique 3 T := by
    simp [triangles]
  let hits (e : G.edgeSet) (T : Finset V) : Prop := ∀ x ∈ e.val, x ∈ T
  have edgeInside {x y : V} {T : Finset V} (hx : x ∈ T) (hy : y ∈ T) :
      ∀ z ∈ s(x, y), z ∈ T := by
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hx
    · exact hy
  have hasEdge (T : Finset V) (hT : T ∈ triangles) : ∃ e : G.edgeSet, hits e T := by
    have clique := (triangle T).mp hT
    have size := clique.card_eq
    obtain ⟨x, hx, y, hy, different⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    have edge : s(x, y) ∈ G.edgeSet := (G.mem_edgeSet).mpr (clique.1 hx hy different)
    exact ⟨⟨s(x, y), edge⟩, edgeInside hx hy⟩
  have maximum (P : Finset (Finset V)) (hP : P ⊆ triangles)
      (pack : ∀ T ∈ P, ∀ U ∈ P, T ≠ U → ∀ e, hits e T → ¬ hits e U) :
      P.card ≤ trianglePackingNumber G := by
    have valid : IsTrianglePacking G (P : Set (Finset V)) := by
      refine ⟨fun T hT => (triangle T).mp (hP hT), ?_⟩
      intro T hT U hU different
      apply (Set.ncard_le_one (s := (T : Set V) ∩ (U : Set V))).mpr
      intro x hx y hy
      by_contra distinct
      have clique := (triangle T).mp (hP hT)
      have edge : s(x, y) ∈ G.edgeSet := (G.mem_edgeSet).mpr (clique.1 hx.1 hy.1 distinct)
      exact pack T hT U hU different ⟨s(x, y), edge⟩ (edgeInside hx.1 hy.1) (edgeInside hx.2 hy.2)
    have bounded : BddAbove {n | ∃ Q : Set (Finset V), IsTrianglePacking G Q ∧ Q.ncard = n} :=
      ⟨Nat.card (Finset V), fun _ ⟨Q, _, size⟩ => size ▸ Set.ncard_le_card Q⟩
    exact le_csSup bounded ⟨P, valid, by simp⟩
  obtain ⟨C, covering, cardinality⟩ := cover_four_classes
    triangles hits color _ hasEdge
    (fun T hT U hU neq same e => coloring T U ((triangle T).mp hT) ((triangle U).mp hU) neq same e e.2)
    maximum
  let liftEdge : G.edgeSet ↪ Sym2 V := ⟨Subtype.val, Subtype.val_injective⟩
  let edges : Finset (Sym2 V) := C.map liftEdge
  have valid : IsTriangleCover G (edges : Set (Sym2 V)) := by
    constructor
    · intro e he
      obtain ⟨edge, _, rfl⟩ := Finset.mem_map.mp he
      exact edge.2
    · intro T hT
      obtain ⟨edge, member, hit⟩ := covering T ((triangle T).mpr hT)
      exact ⟨edge, Finset.mem_map.mpr ⟨edge, member, rfl⟩, hit⟩
  have smallest : triangleCoverNumber G ≤ edges.card :=
    Nat.sInf_le ⟨edges, valid, by simp⟩
  exact smallest.trans (by simpa [edges] using cardinality)

/-- The remaining triangle-dense graphs with at most four triangles on every edge. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 2 ≤ trianglePackingNumber G →
    3 * trianglePackingNumber G < {T : Finset V | G.IsNClique 3 T}.ncard →
    (¬ ∃ color : Finset V → Fin 4,
      ∀ T U : Finset V, G.IsNClique 3 T → G.IsNClique 3 U → T ≠ U →
        color T = color U → ∀ e ∈ G.edgeSet, (∀ x ∈ e, x ∈ T) → ¬ (∀ x ∈ e, x ∈ U)) →
    (∀ e ∈ G.edgeSet, {T : Finset V | G.IsNClique 3 T ∧ (∀ x ∈ e, x ∈ T)}.ncard ≤ 4) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

/-- The remaining triangle-dense graphs with an edge on at least five triangles. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 2 ≤ trianglePackingNumber G →
    3 * trianglePackingNumber G < {T : Finset V | G.IsNClique 3 T}.ncard →
    (¬ ∃ color : Finset V → Fin 4,
      ∀ T U : Finset V, G.IsNClique 3 T → G.IsNClique 3 U → T ≠ U →
        color T = color U → ∀ e ∈ G.edgeSet, (∀ x ∈ e, x ∈ T) → ¬ (∀ x ∈ e, x ∈ U)) →
    (∃ e ∈ G.edgeSet, 5 ≤ {T : Finset V | G.IsNClique 3 T ∧ (∀ x ∈ e, x ∈ T)}.ncard) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

theorem main : H1 → H2 → OMA.R_TuzaConjecture_tuza_conjecture_R1.H2 := by
  classical
  intro smallCodegree largeCodegree V _ G enough
  by_cases colored : ∃ color : Finset V → Fin 4,
      ∀ T U : Finset V, G.IsNClique 3 T → G.IsNClique 3 U → T ≠ U →
        color T = color U → ∀ e ∈ G.edgeSet, (∀ x ∈ e, x ∈ T) → ¬ (∀ x ∈ e, x ∈ U)
  · obtain ⟨color, proper⟩ := colored
    exact four_packing_classes G color proper
  by_cases sparse : {T : Finset V | G.IsNClique 3 T}.ncard ≤ 3 * trianglePackingNumber G
  · let triangles : Finset (Finset V) := Finset.univ.filter (G.IsNClique 3)
    have same : (triangles : Set (Finset V)) = {T : Finset V | G.IsNClique 3 T} := by
      ext T
      simp [triangles]
    rw [← same, Set.ncard_coe_finset] at sparse
    exact at_most_three_times_packing G sparse
  · by_cases small : ∀ e ∈ G.edgeSet,
        {T : Finset V | G.IsNClique 3 T ∧ (∀ x ∈ e, x ∈ T)}.ncard ≤ 4
    · exact smallCodegree V G enough (Nat.lt_of_not_ge sparse) colored small
    · push Not at small
      exact largeCodegree V G enough (Nat.lt_of_not_ge sparse) colored small

end OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R2
