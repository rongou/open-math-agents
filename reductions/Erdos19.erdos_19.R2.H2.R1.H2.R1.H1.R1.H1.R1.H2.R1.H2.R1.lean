import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
# Colorings of eleven-point linear families of pairs and triples

The first child is independent of pair-covering and criticality. It asks for
all families with at most six triples and all families whose triples meet each
other. The remaining children have at least seven triples. Their triple matching
numbers are respectively two and three. Three disjoint triples leave two points
outside their union.
-/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-- Color linear pair-and-triple families that have few triples or intersecting triples. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 11))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ b ∈ L, b.card ≤ 3) →
    ((L.filter fun b => 3 ≤ b.card).card ≤ 6 ∨
      ∀ A ∈ L.filter (fun b => 3 ≤ b.card), ∀ B ∈ L.filter (fun b => 3 ≤ b.card),
        A ≠ B → (A ∩ B).Nonempty) →
    ∃ c : L → Fin 11, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- At least seven triples, with a pair of disjoint triples and no three pairwise disjoint triples. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 11))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 11, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      (∀ a ∈ S, 11 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        ∀ v : Fin 11, k + (S.filter fun e => e.card = 2 ∧ v ∈ e).card + 1 ≤ 11) →
    11 < L.card →
    7 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 3) →
    (∃ A ∈ L.filter (fun b => 3 ≤ b.card), ∃ B ∈ L.filter (fun b => 3 ≤ b.card), A ∩ B = ∅) →
    (¬ ∃ A ∈ L.filter (fun b => 3 ≤ b.card), ∃ B ∈ L.filter (fun b => 3 ≤ b.card),
      ∃ C ∈ L.filter (fun b => 3 ≤ b.card), A ∩ B = ∅ ∧ A ∩ C = ∅ ∧ B ∩ C = ∅) →
    ∃ c : L → Fin 11, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- At least seven triples, with three pairwise disjoint triples. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 11))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 11, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      (∀ a ∈ S, 11 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        ∀ v : Fin 11, k + (S.filter fun e => e.card = 2 ∧ v ∈ e).card + 1 ≤ 11) →
    11 < L.card →
    7 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 3) →
    (∃ A ∈ L.filter (fun b => 3 ≤ b.card), ∃ B ∈ L.filter (fun b => 3 ≤ b.card),
      ∃ C ∈ L.filter (fun b => 3 ≤ b.card), A ∩ B = ∅ ∧ A ∩ C = ∅ ∧ B ∩ C = ∅) →
    ∃ c : L → Fin 11, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  intro smallOrMeeting matchTwo matchThree L low linear cover core size _ rank
  let P := L.filter fun b => 3 ≤ b.card
  by_cases small : P.card ≤ 6
  · exact smallOrMeeting L low linear rank (Or.inl small)
  have large : 7 ≤ P.card := by omega
  by_cases meet : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → (A ∩ B).Nonempty
  · exact smallOrMeeting L low linear rank (Or.inr meet)
  have pair : ∃ A ∈ P, ∃ B ∈ P, A ∩ B = ∅ := by
    by_contra noPair
    apply meet
    intro A hA B hB _
    by_contra emptyIntersection
    exact noPair ⟨A,hA,B,hB,Finset.not_nonempty_iff_eq_empty.mp emptyIntersection⟩
  by_cases three : ∃ A ∈ P, ∃ B ∈ P, ∃ C ∈ P, A ∩ B = ∅ ∧ A ∩ C = ∅ ∧ B ∩ C = ∅
  · exact matchThree L low linear cover core size large rank three
  · exact matchTwo L low linear cover core size large rank pair three

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
