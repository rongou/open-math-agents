import OMAStatements.S_arxiv_2104_07764

open OMA.S_arxiv_2104_07764

private def G : PrGraph 2 where
  red x y := x ≠ y
  purple _ _ := False
  redSymm _ _ h := Ne.symm h
  purpleSymm _ _ h := h
  purpleRed := by intro x y h; exact False.elim h

private def key (v : BipartiteVertex 2) : Prop :=
  v.1 = true ↔ v.2 = 0

private theorem edge_key (u v : BipartiteVertex 2) (h : G.bipEdge u v) :
    key u = key v := by
  rcases u with ⟨p, a⟩
  rcases v with ⟨q, b⟩
  cases p <;> cases q <;> fin_cases a <;> fin_cases b <;>
    simp_all [PrGraph.bipEdge, G, key]

private theorem path_key (u v : BipartiteVertex 2 × BipartiteVertex 2)
    (h : Relation.ReflTransGen G.avoids u v) : key u.1 = key v.1 := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (edge_key _ _ hstep.1)

private theorem key_inj (u v : BipartiteVertex 2) (hp : u.1 = v.1)
    (hk : key u = key v) : u = v := by
  rcases u with ⟨p, a⟩
  rcases v with ⟨q, b⟩
  cases p <;> cases q <;> fin_cases a <;> fin_cases b <;> simp_all [key]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2104_07764.main) := by
  intro h
  have hn : ¬ G.InvertiblePair := by
    rintro ⟨u, v, hne, hp, huv, _⟩
    exact hne (key_inj u v hp (path_key (u,v) (v,u) huv))
  have hc : ¬ G.Chain := by
    rintro ⟨m, u, d, hm, hstart, hend, hs, ht, hp, hq, hr⟩
    exact hp.2
  obtain ⟨rank, heq, hmin, _⟩ := (h 2 G).1.mp ⟨hn, hc⟩
  rcases le_total (rank false 0) (rank false 1) with hle | hle
  · have hf := hmin 0 1 0 1 hle (by rw [← heq]; exact hle)
        (by decide : (0 : Fin 2) ≠ 1) (by decide : (1 : Fin 2) ≠ 0)
    exact hf rfl
  · have hf := hmin 1 0 1 0 hle (by rw [← heq]; exact hle)
        (by decide : (1 : Fin 2) ≠ 0) (by decide : (0 : Fin 2) ≠ 1)
    exact hf rfl
