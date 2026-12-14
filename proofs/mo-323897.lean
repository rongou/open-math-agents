import OMAStatements.S_mo_323897

namespace OMA.S_mo_323897

open SimpleGraph

lemma verts_univ {V : Type*} {G : SimpleGraph V} {M : G.Subgraph} (h : M.IsPerfectMatching) :
    M.verts = Set.univ := Set.eq_univ_of_forall h.2

theorem inheritedEquiv (n k : ℕ) (G : SimpleGraph (Fin n)) (color : Fin n → Fin n → Fin k)
      (wanted : Fin n → Fin k)
      (hsym : ∀ u v, G.Adj u v → color u v = color v u) :
      Nonempty
        ({M : G.Subgraph // Realizes color wanted M} ≃
          ((a : Fin k) → {M : (colorGraph G color wanted a).Subgraph // M.IsPerfectMatching})) := by
  -- key: matched pairs have equal wanted
  have key : ∀ M : G.Subgraph, Realizes color wanted M → ∀ u v, M.Adj u v → wanted v = wanted u :=
    fun M hM u v h => by
      rw [← hM.2 v u h.symm, ← hM.2 u v h, hsym u v (M.adj_sub h)]
  refine ⟨{
    toFun := fun M a => ⟨{
        verts := Set.univ
        Adj := fun u v => M.1.Adj u.1 v.1
        adj_sub := fun {u v} h => by
          refine ⟨M.1.adj_sub h, ?_, ?_⟩
          · rw [M.2.2 _ _ h, u.2]
          · rw [M.2.2 _ _ h.symm, v.2]
        edge_vert := fun _ => Set.mem_univ _
        symm := ⟨fun _ _ h => h.symm⟩ }, by
        rw [Subgraph.isPerfectMatching_iff]
        intro u
        obtain ⟨w, hw, hu⟩ := Subgraph.isPerfectMatching_iff.1 M.2.1 u.1
        refine ⟨⟨w, (key M.1 M.2 _ _ hw).trans u.2⟩, hw, fun y hy => ?_⟩
        exact Subtype.ext (hu _ hy)⟩
    invFun := fun N => ⟨{
        verts := Set.univ
        Adj := fun u v => ∃ a, ∃ hu : wanted u = a, ∃ hv : wanted v = a,
          (N a).1.Adj ⟨u, hu⟩ ⟨v, hv⟩
        adj_sub := fun {u v} h => by
          obtain ⟨a, hu, hv, h⟩ := h
          exact ((N a).1.adj_sub h).1
        edge_vert := fun _ => Set.mem_univ _
        symm := ⟨fun u v h => by
          obtain ⟨a, hu, hv, h⟩ := h
          exact ⟨a, hv, hu, h.symm⟩⟩ }, by
        refine ⟨?_, ?_⟩
        · rw [Subgraph.isPerfectMatching_iff]
          intro u
          obtain ⟨w, hw, hu⟩ := Subgraph.isPerfectMatching_iff.1 (N (wanted u)).2 ⟨u, rfl⟩
          refine ⟨w.1, ⟨wanted u, rfl, w.2, hw⟩, fun y hy => ?_⟩
          obtain ⟨a, ha, hy', h⟩ := hy
          subst ha
          exact congrArg Subtype.val (hu ⟨y, hy'⟩ h)
        · intro u v h
          obtain ⟨a, hu, hv, h⟩ := h
          rw [((N a).1.adj_sub h).2.1, hu]⟩
    left_inv := fun M => by
      apply Subtype.ext
      apply Subgraph.ext
      · exact (verts_univ M.2.1).symm
      · funext u v
        apply propext
        constructor
        · rintro ⟨a, hu, hv, h⟩
          exact h
        · intro h
          exact ⟨wanted u, rfl, key M.1 M.2 _ _ h, h⟩
    right_inv := fun N => by
      funext a
      apply Subtype.ext
      apply Subgraph.ext
      · exact (verts_univ (N a).2).symm
      · funext u v
        apply propext
        constructor
        · rintro ⟨b, hu, hv, h⟩
          have : b = a := hu.symm.trans u.2
          subst this
          exact h
        · intro h
          exact ⟨a, u.2, v.2, h⟩ }⟩

end OMA.S_mo_323897

theorem OMA.solution : type_of% @OMA.S_mo_323897.main := by
  intro n k G color wanted hsym
  exact OMA.S_mo_323897.inheritedEquiv n k G color wanted hsym
