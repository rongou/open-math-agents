import OMAStatements.S_opg_triangle_packing_vs_triangle_edge_transversal

/-!
# Prescribing triangles and avoiding edges in a minimal Tuza counterexample

Minimise the packing bound k. Prescribe p edge-disjoint triangles and forbid
d additional edges outside them. A packing satisfying both requests can lose
at most (p + d - 1) / 2 triangles, rounded down with truncated subtraction.
In particular any pair extends to maximum, a triangle can be prescribed while
avoiding an extra edge, and any two edges can be avoided simultaneously.

At the first possible failure for prescribed triangles, a nonextendible
triple forces a tight residual graph with packing number k - 4 and covering
number 2(k - 4). This isolates an equality case for the second step.

The union argument builds on the packing lift in the R2 reduction of this
problem (Puleo's local reduction). Here the recursive budget is determined
by the deficit in an extension, without assuming any cheap local cover.
-/

namespace OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R3
open SimpleGraph Finset

private theorem blockEdges {V : Type} [DecidableEq V]
    (P : Finset (Finset V)) (hc : ∀ t ∈ P, t.card = 3) :
    ∃ B : Finset (Sym2 V), B.card ≤ 3 * P.card ∧
      ∀ t ∈ P, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → s(a,b) ∈ B := by
  induction P using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert t P h ih =>
    obtain ⟨B, hb, hm⟩ := ih (fun u hu => hc u (mem_insert_of_mem hu))
    obtain ⟨x, y, z, _, _, _, ht⟩ := card_eq_three.mp (hc t (mem_insert_self _ _))
    let A : Finset (Sym2 V) := {s(x,y), s(x,z), s(y,z)}
    have ha : A.card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
        (by simp)) 1)
    refine ⟨A ∪ B, (card_union_le _ _).trans ?_, ?_⟩
    · rw [card_insert_of_notMem h]
      omega
    intro u hu a hav b hbv hn
    rcases mem_insert.mp hu with rfl | hu
    · apply mem_union_left
      rw [ht] at hav hbv
      simp only [mem_insert, mem_singleton] at hav hbv
      rcases hav with rfl | rfl | rfl <;> rcases hbv with rfl | rfl | rfl <;>
        first | exact (hn rfl).elim | simp [A, Sym2.eq_swap]
    · exact mem_union_right _ (hm u hu a hav b hbv hn)

private theorem coverLift {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (X S : Finset (Sym2 V))
    (hf : ((G.deleteEdges (X : Set (Sym2 V))).deleteEdges (S : Set (Sym2 V))).CliqueFree 3) :
    (G.deleteEdges (↑(X ∪ S) : Set (Sym2 V))).CliqueFree 3 := by
  intro t ht
  apply hf t
  refine ⟨?_, ht.2⟩
  intro a ha b hb hn
  obtain ⟨hg, h⟩ := deleteEdges_adj.mp (ht.1 ha hb hn)
  exact deleteEdges_adj.mpr ⟨deleteEdges_adj.mpr ⟨hg, fun e => h (mem_union_left S e)⟩,
    fun e => h (mem_union_right X e)⟩

private theorem packLift {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (P : Finset (Finset V)) (D B : Finset (Sym2 V))
    (hp : ∀ t ∈ P, (G.deleteEdges (D : Set (Sym2 V))).IsNClique 3 t)
    (dp : ∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1)
    (hb : ∀ t ∈ P, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → s(a,b) ∈ B)
    (Q : Finset (Finset V))
    (hq : ∀ u ∈ Q, (G.deleteEdges (↑(B ∪ D) : Set (Sym2 V))).IsNClique 3 u)
    (dq : ∀ t ∈ Q, ∀ u ∈ Q, t ≠ u → (t ∩ u).card ≤ 1) :
    (P ∪ Q).card = P.card + Q.card ∧
    (∀ t ∈ P ∪ Q, (G.deleteEdges (D : Set (Sym2 V))).IsNClique 3 t) ∧
    (∀ t ∈ P ∪ Q, ∀ u ∈ P ∪ Q, t ≠ u → (t ∩ u).card ≤ 1) := by
  have cross (t) (ht : t ∈ P) (u) (hu : u ∈ Q) : (t ∩ u).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro a b ha hb'
    obtain ⟨hat, hau⟩ := mem_inter.mp ha
    obtain ⟨hbt, hbu⟩ := mem_inter.mp hb'
    by_contra hn
    exact (deleteEdges_adj.mp ((hq u hu).1 hau hbu hn)).2
      (mem_union_left D (hb t ht a hat b hbt hn))
  refine ⟨card_union_of_disjoint (disjoint_left.mpr ?_), ?_, ?_⟩
  · intro t h h'
    have hc := cross t h t h'
    simp [(hp t h).card_eq] at hc
  · intro t ht
    rcases mem_union.mp ht with h | h
    · exact hp t h
    refine (hq t h).mono ?_
    intro a b he
    obtain ⟨hg, hn⟩ := deleteEdges_adj.mp he
    exact deleteEdges_adj.mpr ⟨hg, fun e => hn (mem_union_right B e)⟩
  · intro t ht u hu ne
    rcases mem_union.mp ht with tp | tq <;> rcases mem_union.mp hu with up | uq
    · exact dp t tp u up ne
    · exact cross t tp u uq
    · rw [inter_comm]
      exact cross u up t tq
    · exact dq t tq u uq ne

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
      (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1) → T.card ≤ k) →
    (∀ (P : Finset (Finset V)) (D : Finset (Sym2 V)),
      (∀ t ∈ P, (G.deleteEdges (D : Set (Sym2 V))).IsNClique 3 t) →
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
      ∃ T : Finset (Finset V), P ⊆ T ∧ k ≤ T.card + (P.card + D.card - 1) / 2 ∧
        (∀ t ∈ T, (G.deleteEdges (D : Set (Sym2 V))).IsNClique 3 t) ∧
        (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1)) →
    (∀ P : Finset (Finset V), P.card = 3 →
      (∀ t ∈ P, G.IsNClique 3 t) →
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
      ∃ T : Finset (Finset V), P ⊆ T ∧ T.card = k ∧
        (∀ t ∈ T, G.IsNClique 3 t) ∧
        (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1)) →
    ∃ S : Finset (Sym2 V), S.card ≤ 2 * k ∧
      (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
      (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1) → T.card ≤ k) →
    (∀ (P : Finset (Finset V)) (D : Finset (Sym2 V)),
      (∀ t ∈ P, (G.deleteEdges (D : Set (Sym2 V))).IsNClique 3 t) →
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
      ∃ T : Finset (Finset V), P ⊆ T ∧ k ≤ T.card + (P.card + D.card - 1) / 2 ∧
        (∀ t ∈ T, (G.deleteEdges (D : Set (Sym2 V))).IsNClique 3 t) ∧
        (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1)) →
    (∃ (P : Finset (Finset V)) (B : Finset (Sym2 V)), 4 ≤ k ∧ P.card = 3 ∧
      (∀ t ∈ P, G.IsNClique 3 t) ∧
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) ∧
      B.card = 9 ∧ (∀ t ∈ P, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → s(a,b) ∈ B) ∧
      (∀ Q : Finset (Finset V), (∀ t ∈ Q, (G.deleteEdges (B : Set (Sym2 V))).IsNClique 3 t) →
        (∀ t ∈ Q, ∀ u ∈ Q, t ≠ u → (t ∩ u).card ≤ 1) → Q.card ≤ k - 4) ∧
      (∃ Q : Finset (Finset V), Q.card = k - 4 ∧
        (∀ t ∈ Q, (G.deleteEdges (B : Set (Sym2 V))).IsNClique 3 t) ∧
        (∀ t ∈ Q, ∀ u ∈ Q, t ≠ u → (t ∩ u).card ≤ 1)) ∧
      (∃ S : Finset (Sym2 V), S.card = 2 * (k - 4) ∧
        ((G.deleteEdges (B : Set (Sym2 V))).deleteEdges (S : Set (Sym2 V))).CliqueFree 3) ∧
      (∀ S : Finset (Sym2 V),
        ((G.deleteEdges (B : Set (Sym2 V))).deleteEdges (S : Set (Sym2 V))).CliqueFree 3 →
        2 * (k - 4) ≤ S.card)) →
    ∃ S : Finset (Sym2 V), S.card ≤ 2 * k ∧
      (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

theorem main : H1 → H2 → type_of% @OMA.S_opg_triangle_packing_vs_triangle_edge_transversal.main := by
  classical
  intro h₁ h₂ V _ _ G k
  induction k using Nat.strong_induction_on generalizing G with
  | h k ih =>
    intro hk
    by_contra bad
    have ext : ∀ (P : Finset (Finset V)) (D : Finset (Sym2 V)),
      (∀ t ∈ P, (G.deleteEdges (D : Set (Sym2 V))).IsNClique 3 t) →
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
      ∃ T : Finset (Finset V), P ⊆ T ∧ k ≤ T.card + (P.card + D.card - 1) / 2 ∧
        (∀ t ∈ T, (G.deleteEdges (D : Set (Sym2 V))).IsNClique 3 t) ∧
        (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1) := by
      intro P D hp dp
      by_contra fail
      have small : P.card + (P.card + D.card - 1) / 2 < k := by
        by_contra! h
        exact fail ⟨P, Subset.rfl, h, hp, dp⟩
      obtain ⟨B, hb, hm⟩ := blockEdges P (fun t ht => (hp t ht).card_eq)
      let j := k - P.card - (P.card + D.card - 1) / 2 - 1
      have hj : j < k := by unfold j; omega
      have lim : ∀ Q : Finset (Finset V),
          (∀ t ∈ Q, (G.deleteEdges (↑(B ∪ D) : Set (Sym2 V))).IsNClique 3 t) →
          (∀ t ∈ Q, ∀ u ∈ Q, t ≠ u → (t ∩ u).card ≤ 1) → Q.card ≤ j := by
        intro Q hq dq
        obtain ⟨he, hu, du⟩ := packLift G P D B hp dp hm Q hq dq
        by_contra! big
        apply fail
        exact ⟨P ∪ Q, subset_union_left, by unfold j at big; omega, hu, du⟩
      obtain ⟨S, hs, hf⟩ := ih j hj _ lim
      apply bad
      refine ⟨(B ∪ D) ∪ S, (card_union_le _ _).trans ?_, coverLift G (B ∪ D) S hf⟩
      have := card_union_le B D
      unfold j at hs
      omega
    by_cases triples : ∀ P : Finset (Finset V), P.card = 3 →
      (∀ t ∈ P, G.IsNClique 3 t) →
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
      ∃ T : Finset (Finset V), P ⊆ T ∧ T.card = k ∧
        (∀ t ∈ T, G.IsNClique 3 t) ∧
        (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1)
    · exact bad (h₁ V G k hk ext triples)
    apply bad
    apply h₂ V G k hk ext
    simp only [not_forall] at triples
    obtain ⟨P, hp3, hp, dp, fail⟩ := triples
    have hk4 : 4 ≤ k := by
      have := hk P hp dp
      have hn : P.card ≠ k := fun he => fail ⟨P, Subset.rfl, he, hp, dp⟩
      omega
    obtain ⟨B, hb, hm⟩ := blockEdges P (fun t ht => (hp t ht).card_eq)
    let H := G.deleteEdges (B : Set (Sym2 V))
    have cap : ∀ Q : Finset (Finset V), (∀ t ∈ Q, H.IsNClique 3 t) →
        (∀ t ∈ Q, ∀ u ∈ Q, t ≠ u → (t ∩ u).card ≤ 1) → Q.card ≤ k - 4 := by
      intro Q hq dq
      have hp' : ∀ t ∈ P, (G.deleteEdges (↑(∅ : Finset (Sym2 V)) : Set (Sym2 V))).IsNClique 3 t := by
        simpa using hp
      obtain ⟨he, hu, du⟩ := packLift G P ∅ B hp' dp hm Q (by simpa [H] using hq) dq
      simp only [coe_empty, deleteEdges_empty] at hu
      have := hk _ hu du
      have hn : (P ∪ Q).card ≠ k := fun e => fail ⟨_, subset_union_left, e, hu, du⟩
      omega
    obtain ⟨S, hs, hf⟩ := ih (k - 4) (by omega) H cap
    have cost (X : Finset (Sym2 V)) (hx : (H.deleteEdges (X : Set (Sym2 V))).CliqueFree 3) :
        2 * k < B.card + X.card := by
      by_contra! h
      exact bad ⟨B ∪ X, (card_union_le _ _).trans h, coverLift G B X hx⟩
    have hcost := cost S hf
    refine ⟨P, B, hk4, hp3, hp, dp, by omega, hm, cap, ?_, ⟨S, by omega, hf⟩,
      fun X hx => by have := cost X hx; omega⟩
    by_cases h : k = 4
    · exact ⟨∅, by simp [h], by simp, by simp⟩
    by_contra fail'
    have low : ∀ Q : Finset (Finset V), (∀ t ∈ Q, H.IsNClique 3 t) →
        (∀ t ∈ Q, ∀ u ∈ Q, t ≠ u → (t ∩ u).card ≤ 1) → Q.card ≤ k - 5 := by
      intro Q hq dq
      have := cap Q hq dq
      have hn : Q.card ≠ k - 4 := fun e => fail' ⟨Q, e, hq, dq⟩
      omega
    obtain ⟨X, hx, ht⟩ := ih (k - 5) (by omega) H low
    have := cost X ht
    omega

end OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R3
