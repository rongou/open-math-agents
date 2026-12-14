import OMAStatements.S_mo_82121
import Mathlib

universe u

open SimpleGraph

theorem OMA.lgReach {V : Type u} {G : SimpleGraph V} :
    ∀ {u v : V} (_p : G.Walk u v) (e f : G.edgeSet), u ∈ (e : Sym2 V) → v ∈ (f : Sym2 V) →
      G.lineGraph.Reachable e f := by
  intro u v p
  induction p with
  | nil =>
    intro e f he hf
    by_cases h : e = f
    · subst h; rfl
    · exact Adj.reachable (lineGraph_adj_iff_exists.mpr ⟨h, _, he, hf⟩)
  | @cons a b c h p ih =>
    intro e f he hf
    have h1 : G.lineGraph.Reachable e ⟨s(a, b), h⟩ := by
      by_cases hh : e = ⟨s(a, b), h⟩
      · rw [hh]
      · exact Adj.reachable (lineGraph_adj_iff_exists.mpr ⟨hh, a, he, Sym2.mem_mk_left a b⟩)
    exact h1.trans (ih ⟨s(a, b), h⟩ f (Sym2.mem_mk_right a b) hf)

theorem OMA.lgConn {V : Type u} {G : SimpleGraph V} (hG : G.Connected)
    (hne : G.edgeSet.Nonempty) : G.lineGraph.Connected := by
  have : Nonempty G.edgeSet := hne.to_subtype
  refine ⟨fun e f => ?_⟩
  obtain ⟨p⟩ := hG.preconnected e.val.out.1 f.val.out.1
  exact OMA.lgReach p e f (Sym2.out_fst_mem _) (Sym2.out_fst_mem _)

theorem OMA.vine : ∀ (m : ℕ) {V : Type u} [Fintype V] (T : SimpleGraph V),
    Fintype.card V = m + 1 → T.IsTree → OMA.S_mo_82121.HasRegularVine m T := by
  intro m
  induction m with
  | zero => intro V _ T _ _; trivial
  | succ m ih =>
    intro V _ T hcard hT
    cases m with
    | zero => exact hT
    | succ k =>
      classical
      refine ⟨hT, ?_⟩
      have hE : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
      have hcE : Fintype.card T.edgeSet = k + 2 := by
        rw [SimpleGraph.edgeFinset, Set.toFinset_card] at hE
        omega
      have hne : T.edgeSet.Nonempty := by
        rw [← Set.nonempty_coe_sort, ← Fintype.card_pos_iff]
        omega
      obtain ⟨U, hU, hUt⟩ := (OMA.lgConn hT.connected hne).exists_isTree_le
      exact ⟨U, hU, ih U hcE hUt⟩

theorem OMA.solution : type_of% @OMA.S_mo_82121.main := by
  intro n T hT
  have hn : 0 < n := Fin.pos hT.connected.nonempty.some
  exact OMA.vine (n - 1) T (by simp; omega) hT

