import OMAStatements.S_arxiv_2411_16548

open OMA.S_arxiv_2411_16548

theorem on_shortest_walk {V : Type} {G : SimpleGraph V} (hc : G.Connected)
    {a b y : V} {p : G.Walk a b} (hp : p.length = G.dist a b) (hy : y ∈ p.support) :
    G.dist a b = G.dist a y + G.dist y b := by
  obtain ⟨q, r, rfl⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp hy
  rw [SimpleGraph.Walk.length_append] at hp
  have hq := G.dist_le q
  have hr := G.dist_le r
  exact le_antisymm hc.dist_triangle (by omega)

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_16548.main := by
  intro V G s hc hslim u v w x huw hvx
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
  obtain ⟨q₁, hq₁⟩ := hc.exists_walk_length_eq_dist v w
  obtain ⟨q₂, hq₂⟩ := hc.exists_walk_length_eq_dist w x
  obtain ⟨r, hr⟩ := hc.exists_walk_length_eq_dist u x
  rcases hslim u v x p (q₁.append q₂) r hp (by rw [SimpleGraph.Walk.length_append, hq₁, hq₂, hvx]) hr w (by simp) with ⟨y, hy, hwy⟩ | ⟨y, hy, hwy⟩
  · have hpy := on_shortest_walk hc hp hy
    have htri : G.dist u w ≤ G.dist u y + G.dist y w := hc.dist_triangle
    rw [show G.dist y w = G.dist w y from G.dist_comm] at htri
    omega
  · have hry := on_shortest_walk hc hr hy
    have htri : G.dist u w ≤ G.dist u y + G.dist y w ∧
        G.dist w x ≤ G.dist w y + G.dist y x := ⟨hc.dist_triangle, hc.dist_triangle⟩
    rw [show G.dist y w = G.dist w y from G.dist_comm] at htri
    omega
