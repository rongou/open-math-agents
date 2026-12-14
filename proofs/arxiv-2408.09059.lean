import OMAStatements.S_arxiv_2408_09059
import Mathlib

-- In each of the three graphs any two distinct edges share a vertex or are opposite edges of a
-- 4-cycle, so a B-colouring is injective on edges, and any colouring injective on edges is a
-- B-colouring. Hence q_B equals the number of edges.


open OMA.S_arxiv_2408_09059

theorem q1 {V ι : Type*} [Fintype ι] [Nonempty ι] (G : SimpleGraph V) (f : ι → Sym2 V)
    (hinj : Function.Injective f) (hrange : ∀ e, e ∈ G.edgeSet ↔ ∃ i, f i = e)
    (hconf : ∀ i j, i ≠ j → (∃ v, v ∈ f i ∧ v ∈ f j) ∨
      ∃ a b c d, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧ a ≠ c ∧ b ≠ d ∧
        f i = s(a, b) ∧ f j = s(c, d)) :
    qB G = Fintype.card ι := by
  classical
  unfold qB
  have z6 : Fintype.card ι ∈ {k : ℕ | ∃ z5 : Sym2 V → Fin k, IsBColouring G z5} := by
    let e := Fintype.equivFin ι
    let g : Sym2 V → ι := fun x => if h : ∃ i, f i = x then h.choose else Classical.arbitrary ι
    have hg : ∀ i, g (f i) = i := by
      intro i
      have h : ∃ j, f j = f i := ⟨i, rfl⟩
      simp only [g, dif_pos h]
      exact hinj h.choose_spec
    have z0 : ∀ x ∈ G.edgeSet, ∀ y ∈ G.edgeSet, x ≠ y → e (g x) ≠ e (g y) := by
      intro x hx y hy z8 h
      obtain ⟨i, rfl⟩ := (hrange x).1 hx
      obtain ⟨j, rfl⟩ := (hrange y).1 hy
      rw [e.injective.eq_iff, hg, hg] at h
      exact z8 (by rw [h])
    refine ⟨fun x => e (g x), fun x hx y hy z8 _ => z0 x hx y hy z8, ?_⟩
    intro a b c d z1 z2 z3 z4 z9 z10
    have e1 : s(a, b) ∈ G.edgeSet := z1
    have e2 : s(b, c) ∈ G.edgeSet := z2
    have e3 : s(c, d) ∈ G.edgeSet := z3
    have e4 : s(d, a) ∈ G.edgeSet := z4
    have z19 := z1.ne
    have z20 := z2.ne
    have z21 := z3.ne
    have z22 := z4.ne
    have z13 : s(a, b) ≠ s(b, c) := by
      intro h; rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    have z14 : s(a, b) ≠ s(c, d) := by
      intro h; rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    have z15 : s(a, b) ≠ s(d, a) := by
      intro h; rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    have z16 : s(b, c) ≠ s(c, d) := by
      intro h; rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    have z17 : s(b, c) ≠ s(d, a) := by
      intro h; rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    have z18 : s(c, d) ≠ s(d, a) := by
      intro h; rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨z0 _ e1 _ e2 z13, z0 _ e1 _ e3 z14, z0 _ e1 _ e4 z15⟩,
      ⟨z0 _ e2 _ e3 z16, z0 _ e2 _ e4 z17⟩, z0 _ e3 _ e4 z18⟩
  refine le_antisymm (Nat.sInf_le z6) (le_csInf ⟨_, z6⟩ ?_)
  · rintro k ⟨z5, hp, hc⟩
    have z12 : Function.Injective (fun i => z5 (f i)) := by
      intro i j z11
      by_contra z7
      rcases hconf i j z7 with hv | ⟨a, b, c, d, z1, z2, z3, z4, z9, z10, hi, hj⟩
      · exact hp (f i) ((hrange _).2 ⟨i, rfl⟩) (f j) ((hrange _).2 ⟨j, rfl⟩)
          (fun h => z7 (hinj h)) hv z11
      · have := hc a b c d z1 z2 z3 z4 z9 z10
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or] at this
        apply this.1.2.1
        simpa [hi, hj] using z11
    simpa using Fintype.card_le_of_injective _ z12

theorem c4 : qB (SimpleGraph.cycleGraph 4) = 4 := by
  have h := q1 (ι := Fin 4) (SimpleGraph.cycleGraph 4) (fun i => s(i, i + 1)) (by decide)
    (by
      intro e
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.cycleGraph_adj]
        revert a b
        decide)
    (by
      simp only [SimpleGraph.cycleGraph_adj]
      decide)
  simpa using h

theorem q2 : qB ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}) = 5 := by
  have h := q1 (ι := Fin 5) ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)})
    (fun i => s(![0, 0, 0, 1, 1] i, ![1, 2, 3, 2, 3] i)) (by decide)
    (by
      intro e
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj]
        simp only [SimpleGraph.top_adj, Set.mem_singleton_iff]
        revert a b
        decide)
    (by
      simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff]
      decide)
  simpa using h

theorem q3 (n : ℕ) (hn : 2 ≤ n) : qB (completeBipartiteGraph (Fin 2) (Fin n)) = 2 * n := by
  have : NeZero n := ⟨by omega⟩
  have h := q1 (ι := Fin 2 × Fin n) (completeBipartiteGraph (Fin 2) (Fin n))
    (fun p => s(Sum.inl p.1, Sum.inr p.2))
    (by
      rintro ⟨i, j⟩ ⟨i', j'⟩ h
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Sum.inl.injEq] at h1
        rw [Sum.inr.injEq] at h2
        exact Prod.ext h1 h2
      · cases h1)
    (by
      intro e
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet]
        rcases a with a | a <;> rcases b with b | b
        · simp [completeBipartiteGraph]
        · simp [completeBipartiteGraph]
        · simp [completeBipartiteGraph]
        · simp [completeBipartiteGraph])
    (by
      rintro ⟨i, j⟩ ⟨i', j'⟩ z7
      by_cases hi : i = i'
      · exact Or.inl ⟨Sum.inl i, by simp, by simp [hi]⟩
      by_cases hj : j = j'
      · exact Or.inl ⟨Sum.inr j, by simp, by simp [hj]⟩
      refine Or.inr ⟨Sum.inl i, Sum.inr j, Sum.inl i', Sum.inr j', ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
      · simp [completeBipartiteGraph]
      · simp [completeBipartiteGraph]
      · simp [completeBipartiteGraph]
      · simp [completeBipartiteGraph]
      · simpa using hi
      · simpa using hj)
  simpa using h


theorem OMA.solution : type_of% @OMA.S_arxiv_2408_09059.main :=
  ⟨c4, q2, q3⟩
