import OMAStatements.S_arxiv_2501_12055

open OMA.S_arxiv_2501_12055 Polynomial

private theorem choice_sum (p : Walk) (i : Fin 3) (m : ℕ) (v : Vertex) :
    ((choices p i m v).map fun q => q.endpoint.weight).sum =
      (m : ℤ[X]) * v.weight := by
  simp [choices, List.map_map, Function.comp_def, nsmul_eq_mul]

private theorem extend_degree (k : ℕ) (p q : Walk) (hq : q ∈ extensions k p) :
    q.endpoint.degree = p.endpoint.degree + 1 := by
  rcases p with ⟨⟨b,a,s⟩,e⟩
  cases b <;>
    simp only [extensions, choices, List.mem_append, List.mem_map, List.mem_range] at hq <;>
    rcases hq with (⟨c,hc,rfl⟩ | ⟨c,hc,rfl⟩) | ⟨c,hc,rfl⟩ <;>
    simp [Vertex.degree] at * <;>
    try omega
  all_goals
    have hs : 0 < s := by
      by_contra! h
      have : s = 0 := by omega
      simp [this] at hc
    omega

private theorem extend_sum (k : ℕ) (hk : 0 < k) (p : Walk) :
    ((extensions k p).map fun q => q.endpoint.weight).sum =
      advance k (p.endpoint.degree + 1) p.endpoint.weight := by
  rcases p with ⟨⟨b,a,s⟩,e⟩
  have hk' : 1 ≤ k := hk
  simp only [extensions, List.map_append, List.sum_append, choice_sum]
  cases b <;> cases a <;> cases s <;>
    simp [Vertex.weight, Vertex.degree, advance, Nat.cast_sub hk',
      derivative_mul, derivative_add, derivative_pow_succ, derivative_X,
      Nat.cast_add, Nat.cast_mul] <;>
    (try simp [pow_succ]) <;> ring

private theorem advance_plus (k n : ℕ) (f g : ℤ[X]) :
    advance k n (f + g) = advance k n f + advance k n g := by
  unfold advance
  rw [derivative_add]
  ring

private theorem sum_step (k n : ℕ) (hk : 0 < k) (l : List Walk)
    (hl : ∀ p ∈ l, p.endpoint.degree = n) :
    ((l.flatMap (extensions k)).map fun p => p.endpoint.weight).sum =
      advance k (n+1) ((l.map fun p => p.endpoint.weight).sum) := by
  induction l with
  | nil => simp [advance]
  | cons p l ih =>
    have hp := hl p (by simp)
    have ht : ∀ q ∈ l, q.endpoint.degree = n := by
      intro q hq
      exact hl q (by simp [hq])
    simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, advance_plus]
    rw [extend_sum k hk, hp, ih ht]

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_12055.main := by
  intro k hk n
  induction n with
  | zero => simp [walks, Vertex.degree, Vertex.weight, eulerian, advance]
  | succ n ih =>
    constructor
    · intro p hp
      rw [walks, List.mem_flatMap] at hp
      obtain ⟨q,hq,he⟩ := hp
      rw [extend_degree k q p he, ih.1 q hq]
    · rw [eulerian, ih.2, walks, sum_step k n hk _ ih.1]
