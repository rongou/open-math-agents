import OMAStatements.S_opg_pentagon_problem

open SimpleGraph

namespace OMA.R_opg_pentagon_problem_R1

private abbrev C5 := cycleGraph 5

private theorem adj_sub_right (a b t : Fin 5) :
    C5.Adj (a - t) (b - t) ↔ C5.Adj a b := by
  simp [C5, cycleGraph_adj, sub_sub_sub_cancel_right]

private theorem adj_add_right (a b t : Fin 5) :
    C5.Adj (a + t) (b + t) ↔ C5.Adj a b := by
  simp [C5, cycleGraph_adj, add_sub_add_right_eq_sub]

private theorem adj_neg (a b : Fin 5) : C5.Adj (-a) (-b) ↔ C5.Adj a b := by
  simp only [C5, cycleGraph_adj, neg_sub_neg]
  exact or_comm

/-- Colour difference 0 means equality, and differences 1 and 4 mean
adjacency. The unique incompatible case is equality on one side of
the cut and adjacency on the other. -/
private def Compatible (a b : Fin 5) : Prop :=
  ¬ (a = 0 ∧ C5.Adj 0 b) ∧ ¬ (b = 0 ∧ C5.Adj 0 a)

private theorem compat_check (a b : Fin 5) :
    Compatible a b ↔
      ∃ t : Fin 5, C5.Adj 0 t ∧ (C5.Adj a (b + t) ∨ C5.Adj a (-b + t)) := by
  simp only [Compatible, C5, cycleGraph_adj]
  revert a b
  decide

/-- The exact boundary condition for dihedral gluing across two marked edges. -/
private theorem boundary_glue (a₁ a₂ b₁ b₂ : Fin 5) :
    (¬ (a₁ = a₂ ∧ C5.Adj b₁ b₂) ∧ ¬ (b₁ = b₂ ∧ C5.Adj a₁ a₂)) ↔
      ∃ t : Fin 5, ∃ ε : Bool,
        let φ := fun i : Fin 5 => (if ε then -(i - b₁) else i - b₁) + t + a₁
        (∀ x y, C5.Adj (φ x) (φ y) ↔ C5.Adj x y) ∧
        C5.Adj a₁ (φ b₁) ∧ C5.Adj a₂ (φ b₂) := by
  have hA : C5.Adj 0 (a₂ - a₁) ↔ C5.Adj a₁ a₂ := by
    simpa using adj_sub_right a₁ a₂ a₁
  have hB : C5.Adj 0 (b₂ - b₁) ↔ C5.Adj b₁ b₂ := by
    simpa using adj_sub_right b₁ b₂ b₁
  rw [← hA, ← hB]
  constructor
  · intro h
    have hc : Compatible (a₂ - a₁) (b₂ - b₁) := by
      simpa only [Compatible, sub_eq_zero, eq_comm] using h
    obtain ⟨t, ht, hab | hab⟩ := (compat_check ..).mp hc
    · refine ⟨t, false, ?_, ?_, ?_⟩
      · intro x y
        simp only [Bool.false_eq_true, ↓reduceIte, adj_add_right, adj_sub_right]
      · simpa [adj_add_right] using (adj_add_right 0 t a₁).mpr ht
      · simpa [adj_add_right, sub_add_cancel] using
          (adj_add_right (a₂ - a₁) (b₂ - b₁ + t) a₁).mpr hab
    · refine ⟨t, true, ?_, ?_, ?_⟩
      · intro x y
        simp only [↓reduceIte, adj_add_right, adj_neg, adj_sub_right]
      · simpa [adj_add_right] using (adj_add_right 0 t a₁).mpr ht
      · simpa [adj_add_right, sub_add_cancel] using
          (adj_add_right (a₂ - a₁) (-(b₂ - b₁) + t) a₁).mpr hab
  · rintro ⟨t, ε, _, h₁, h₂⟩
    have ht : C5.Adj 0 t := by
      apply (adj_add_right 0 t a₁).mp
      simpa using h₁
    have ha : C5.Adj (a₂ - a₁) ((if ε then -(b₂ - b₁) else b₂ - b₁) + t) := by
      apply (adj_add_right (a₂ - a₁)
        ((if ε then -(b₂ - b₁) else b₂ - b₁) + t) a₁).mp
      simpa only [sub_add_cancel] using h₂
    have hc : Compatible (a₂ - a₁) (b₂ - b₁) := (compat_check ..).mpr ⟨t, ht, by
      cases ε <;> simp_all⟩
    simpa only [Compatible, sub_eq_zero, eq_comm] using hc


variable {V : Type*} (G : SimpleGraph V) (S : Set V)

/-- Combine two homomorphisms of opposite induced subgraphs once all
boundary edges are sent to edges of the target. -/
private noncomputable def glueHom
    (f : G.induce S →g C5) (g : G.induce Sᶜ →g C5)
    (h : ∀ (a : S) (b : (Sᶜ : Set V)), G.Adj a.val b.val → C5.Adj (f a) (g b)) : G →g C5 := by
  classical
  refine ⟨fun v => if hv : v ∈ S then f ⟨v, hv⟩ else g ⟨v, hv⟩, ?_⟩
  intro v w hvw
  by_cases hv : v ∈ S
  · by_cases hw : w ∈ S
    · simpa only [dif_pos hv, dif_pos hw] using f.map_adj (show (G.induce S).Adj ⟨v,hv⟩ ⟨w,hw⟩ from hvw)
    · simpa only [dif_pos hv, dif_neg hw] using h ⟨v,hv⟩ ⟨w,hw⟩ hvw
  · by_cases hw : w ∈ S
    · simpa only [dif_neg hv, dif_pos hw] using (h ⟨w,hw⟩ ⟨v,hv⟩ hvw.symm).symm
    · simpa only [dif_neg hv, dif_neg hw] using
        g.map_adj (show (G.induce Sᶜ).Adj ⟨v,hv⟩ ⟨w,hw⟩ from hvw)

/-- If there are no crossing edges, arbitrary colourings of the two sides glue. -/
private theorem glue_of_no_crossing
    (f : G.induce S →g C5) (g : G.induce Sᶜ →g C5)
    (h : ∀ (a : S) (b : (Sᶜ : Set V)), ¬ G.Adj a.val b.val) : Nonempty (G →g C5) :=
  ⟨glueHom G S f g fun a b hadj => False.elim (h a b hadj)⟩

/-- Two C5-colourable sides of a cut glue if the boundary pairs are
compatible. The two designated edges may coincide. -/
private theorem glue_of_two_crossings
    (f : G.induce S →g C5) (g : G.induce Sᶜ →g C5)
    (a₁ a₂ : S) (b₁ b₂ : (Sᶜ : Set V))
    (hcut : ∀ (a : S) (b : (Sᶜ : Set V)), G.Adj a.val b.val →
      (a = a₁ ∧ b = b₁) ∨ (a = a₂ ∧ b = b₂))
    (hc : ¬ (f a₁ = f a₂ ∧ C5.Adj (g b₁) (g b₂)) ∧
      ¬ (g b₁ = g b₂ ∧ C5.Adj (f a₁) (f a₂))) :
    Nonempty (G →g C5) := by
  obtain ⟨t, ε, hφ, h₁, h₂⟩ := (boundary_glue (f a₁) (f a₂) (g b₁) (g b₂)).mp hc
  let φ : C5 →g C5 :=
    ⟨fun i => (if ε then -(i - g b₁) else i - g b₁) + t + f a₁,
      fun h => (hφ ..).mpr h⟩
  refine ⟨glueHom G S f (φ.comp g) ?_⟩
  intro a b hadj
  rcases hcut a b hadj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h₁
  · exact h₂

/-- A single crossing edge never obstructs gluing C5-colourings. -/
private theorem glue_of_one_crossing
    (f : G.induce S →g C5) (g : G.induce Sᶜ →g C5)
    (a₀ : S) (b₀ : (Sᶜ : Set V))
    (hcut : ∀ (a : S) (b : (Sᶜ : Set V)), G.Adj a.val b.val → a = a₀ ∧ b = b₀) :
    Nonempty (G →g C5) := by
  exact glue_of_two_crossings G S f g a₀ a₀ b₀ b₀
    (fun a b h => Or.inl (hcut a b h)) (by simp)


private def evenLayers (n : ℕ) : Fin 5 :=
  if n = 0 then 0 else if n % 2 = 0 then 2 else 1

private def oddLayers (n : ℕ) : Fin 5 :=
  if n = 0 then 0 else if n = 1 then 4 else if n % 2 = 0 then 3 else 2

private theorem evenLayers_adj (n : ℕ) : C5.Adj (evenLayers n) (evenLayers (n + 1)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · decide
  by_cases hp : n % 2 = 0
  · have hq : (n+1) % 2 ≠ 0 := by omega
    simpa only [evenLayers, if_neg hn, if_neg (by omega : n+1 ≠ 0), if_pos hp, if_neg hq]
      using (by decide : C5.Adj 2 1)
  · have hq : (n+1) % 2 = 0 := by omega
    simpa only [evenLayers, if_neg hn, if_neg (by omega : n+1 ≠ 0), if_neg hp, if_pos hq]
      using (by decide : C5.Adj 1 2)

private theorem oddLayers_adj (n : ℕ) : C5.Adj (oddLayers n) (oddLayers (n + 1)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · decide
  rcases eq_or_ne n 1 with rfl | h₁
  · decide
  by_cases hp : n % 2 = 0
  · have hq : (n+1) % 2 ≠ 0 := by omega
    simpa only [oddLayers, if_neg hn, if_neg h₁, if_neg (by omega : n+1 ≠ 0),
      if_neg (by omega : n+1 ≠ 1), if_pos hp, if_neg hq] using (by decide : C5.Adj 3 2)
  · have hq : (n+1) % 2 = 0 := by omega
    simpa only [oddLayers, if_neg hn, if_neg h₁, if_neg (by omega : n+1 ≠ 0),
      if_neg (by omega : n+1 ≠ 1), if_neg hp, if_pos hq] using (by decide : C5.Adj 2 3)

private theorem layer_steps {V : Type*} {G : SimpleGraph V} (hc : G.Connected)
    (hb : G.Colorable 2) (a : V) {u v : V} (h : G.Adj u v) :
    G.dist a v = G.dist a u + 1 ∨ G.dist a u = G.dist a v + 1 := by
  have hne : G.dist a v ≠ G.dist a u := by
    intro he
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a u
    obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist a v
    have hv := two_colorable_iff_forall_loop_even.mp hb a ((p.concat h).append q.reverse)
    simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse, hp, hq] at hv
    rw [Nat.even_iff] at hv
    omega
  rcases h.diff_dist_adj (u := a) with he | he | he
  · exact (hne he).elim
  · exact Or.inl he
  · right
    omega

/-- Any two distinct nonadjacent vertices of a connected bipartite
graph can be sent to the nonadjacent pair 0, 2 of the pentagon. -/
private theorem bipartite_ports {V : Type*} {G : SimpleGraph V} (hc : G.Connected)
    (hb : G.Colorable 2) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ∃ f : G →g C5, f u = 0 ∧ f v = 2 := by
  have hd : 1 < G.dist u v := hc.one_lt_dist_of_ne_of_not_adj huv hnadj
  let L : ℕ → Fin 5 := if G.dist u v % 2 = 0 then evenLayers else oddLayers
  have hs (n : ℕ) : C5.Adj (L n) (L (n + 1)) := by
    simp only [L]
    split <;> first | exact evenLayers_adj n | exact oddLayers_adj n
  refine ⟨⟨fun v' => L (G.dist u v'), ?_⟩, ?_, ?_⟩
  · intro a b he
    change C5.Adj (L (G.dist u a)) (L (G.dist u b))
    rcases layer_steps hc hb u he with he' | he'
    · rw [he']
      exact hs _
    · rw [he']
      exact (hs _).symm
  · change L (G.dist u u) = 0
    simp only [SimpleGraph.dist_self, L]
    split <;> rfl
  · change L (G.dist u v) = 2
    simp only [L]
    split
    · simp [evenLayers, *, show G.dist u v ≠ 0 by omega]
    · simp [oddLayers, *, show G.dist u v ≠ 0 by omega, show G.dist u v ≠ 1 by omega]

/-- A connected bipartite side with distinct nonadjacent ports can be
glued across a two-edge cut to any pentagon colouring of the other side. -/
private theorem glue_of_bipartite_side
    (g : G.induce Sᶜ →g C5) (a₁ a₂ : S) (b₁ b₂ : (Sᶜ : Set V))
    (hcut : ∀ (a : S) (b : (Sᶜ : Set V)), G.Adj a.val b.val →
      (a = a₁ ∧ b = b₁) ∨ (a = a₂ ∧ b = b₂))
    (hc : (G.induce S).Connected) (hb : (G.induce S).Colorable 2)
    (ha : a₁ ≠ a₂) (hn : ¬ (G.induce S).Adj a₁ a₂) : Nonempty (G →g C5) := by
  obtain ⟨f, h₁, h₂⟩ := bipartite_ports hc hb ha hn
  refine glue_of_two_crossings G S f g a₁ a₂ b₁ b₂ hcut ?_
  rw [h₁, h₂]
  have h₀₂ : ¬ C5.Adj 0 2 := by decide
  simp [h₀₂]


open Set


private def bip_apply {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    (a : V) (A B : Fin 5) (he : C5.Adj A B) : G →g C5 where
  toFun v := if c v = c a then A else B
  map_rel' := by
    intro x y hxy
    change C5.Adj (if c x = c a then A else B) (if c y = c a then A else B)
    by_cases hx : c x = c a
    · have hy : c y ≠ c a := fun h => c.valid hxy (hx.trans h.symm)
      simpa only [if_pos hx, if_neg hy] using he
    · have hy : c y = c a := by
        by_contra hy
        have h1 := Fin.val_injective.ne hx
        have h2 := Fin.val_injective.ne hy
        have h3 := Fin.val_injective.ne (c.valid hxy)
        omega
      simpa only [if_neg hx, if_pos hy] using he.symm

private def ports {V : Type*} (S : Set V) (a₁ a₂ : S) : Set V :=
  Sᶜ ∪ {a₁.val, a₂.val}

/-- A bipartite piece with equal or adjacent ports can be replaced by
the induced subgraph that keeps only its ports. -/
private theorem fill_bipartite_piece
    (a₁ a₂ : S)
    (hcut : ∀ (a : S) (b : (Sᶜ : Set V)), G.Adj a.val b.val → a = a₁ ∨ a = a₂)
    (hb : (G.induce S).Colorable 2) (ha : a₁ = a₂ ∨ (G.induce S).Adj a₁ a₂)
    (hP : G.induce (ports S a₁ a₂) →g C5) : Nonempty (G →g C5) := by
  classical
  let p₁ : ports S a₁ a₂ := ⟨a₁.val, Or.inr (by simp)⟩
  let p₂ : ports S a₁ a₂ := ⟨a₂.val, Or.inr (by simp)⟩
  let c := hb.some
  obtain ⟨f, hf₁, hf₂⟩ : ∃ f : G.induce S →g C5, f a₁ = hP p₁ ∧ f a₂ = hP p₂ := by
    rcases ha with h | h
    · have he : C5.Adj (hP p₁) ((1 : Fin 5) + hP p₁) := by
        simpa only [zero_add] using
          (adj_add_right 0 1 (hP p₁)).mpr (by decide : C5.Adj 0 1)
      have hp : p₁ = p₂ := Subtype.ext (congrArg (fun a : S => a.val) h)
      let f := bip_apply c a₁ (hP p₁) (1 + hP p₁) he
      have hf : f a₁ = hP p₁ := by simp [f, bip_apply]
      exact ⟨f, hf, (congrArg f h).symm.trans (hf.trans (congrArg hP hp))⟩
    · have he : C5.Adj (hP p₁) (hP p₂) := hP.map_adj h
      let f := bip_apply c a₁ (hP p₁) (hP p₂) he
      refine ⟨f, ?_, ?_⟩
      · simp [f, bip_apply]
      · have hc := c.valid h.symm
        simp [f, bip_apply, hc]
  let g : G.induce Sᶜ →g C5 :=
    ⟨fun b => hP ⟨b.val, Or.inl b.property⟩, fun h => hP.map_adj h⟩
  refine ⟨glueHom G S f g ?_⟩
  intro a b h
  rcases hcut a b h with rfl | rfl
  · rw [hf₁]
    exact hP.map_adj h
  · rw [hf₂]
    exact hP.map_adj h


private theorem three_step_choice (mate b : Fin 5) :
    ∃ a x y : Fin 5, C5.Adj a mate ∧ C5.Adj a x ∧ C5.Adj x y ∧ C5.Adj y b := by
  simp only [C5, cycleGraph_adj]
  revert mate b
  decide

private def localPatch (a b x y : Fin 5) (n : ℕ) : Fin 5 :=
  if n = 0 then a else if n = 1 then x else if n = 2 then y else b

private theorem patch_adj {a b x y : Fin 5}
    (h₁ : C5.Adj a x) (h₂ : C5.Adj x y) (h₃ : C5.Adj y b)
    {n : ℕ} (hn : n < 3) :
    C5.Adj (localPatch a b x y n) (localPatch a b x y (n+1)) := by
  interval_cases n <;> simp [localPatch, *]

/-- Independent radius-two adjustments satisfy the prescribed exterior
neighbour constraints at ports with pairwise distance at least six. -/
private theorem distant_ports {V ι : Type*} {H : SimpleGraph V} (hc : H.Connected)
    (hb : H.Colorable 2) (port : ι → V) (mate : ι → Fin 5)
    (hfar : ∀ i j, i ≠ j → 6 ≤ H.dist (port i) (port j)) :
    ∃ f : H →g C5, ∀ i, C5.Adj (f (port i)) (mate i) := by
  classical
  obtain ⟨u₀⟩ := hc.nonempty
  let c := hb.some
  let base := bip_apply c u₀ 0 1 (by decide)
  let opposite := fun i => if c (port i) = c u₀ then (1 : Fin 5) else 0
  have hbase (i : ι) (v : V) (hv : H.dist (port i) v = 3) : base v = opposite i := by
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist (port i) v
    let cb := recolorOfEquiv H finTwoEquiv c
    have ho : Odd p.length := by rw [hp,hv]; decide
    have hcc : c (port i) ≠ c v := by
      intro hh
      have hs := (cb.odd_length_iff_not_congr p).mp ho
      have he : cb (port i) = cb v := congrArg finTwoEquiv hh
      rw [he] at hs
      tauto
    by_cases hx : c (port i) = c u₀
    · have hy : c v ≠ c u₀ := fun h => hcc (hx.trans h.symm)
      simp [base, bip_apply, opposite, hx, hy]
    · have hy : c v = c u₀ := by
        by_contra hy
        have h1 := Fin.val_injective.ne hx
        have h2 := Fin.val_injective.ne hy
        have h3 := Fin.val_injective.ne hcc
        omega
      simp [base, bip_apply, opposite, hx, hy]
  choose a x y hz using fun i => three_step_choice (mate i) (opposite i)
  let L := fun i => localPatch (a i) (opposite i) (x i) (y i)
  let near := fun v => ∃ i, H.dist (port i) v < 3
  let value := fun v => if h : near v then L h.choose (H.dist (port h.choose) v) else base v
  have at_near (i : ι) (v : V) (hv : H.dist (port i) v < 3) :
      value v = L i (H.dist (port i) v) := by
    have hh : near v := ⟨i, hv⟩
    simp only [value, dif_pos hh]
    have hi : hh.choose = i := by
      by_contra hne
      have hh' := hh.choose_spec
      have ht := hc.dist_triangle (u := port hh.choose) (v := v) (w := port i)
      rw [H.dist_comm (u := v) (v := port i)] at ht
      have := hfar hh.choose i hne
      change H.dist (port hh.choose) v < 3 at hh'
      omega
    rw [hi]
  have at_frontier (i : ι) (v : V) (hv : H.dist (port i) v = 3) :
      value v = L i (H.dist (port i) v) := by
    have hn : ¬ near v := by
      rintro ⟨j,hj⟩
      have hne : i ≠ j := by rintro rfl; omega
      have ht := hc.dist_triangle (u := port i) (v := v) (w := port j)
      rw [H.dist_comm (u := v) (v := port j)] at ht
      have := hfar i j hne
      omega
    simp only [value, dif_neg hn, hv, L]
    simpa [localPatch] using hbase i v hv
  have edge_near (i : ι) {v w : V} (hv : H.dist (port i) v < 3) (he : H.Adj v w) :
      C5.Adj (value v) (value w) := by
    have hw : H.dist (port i) w ≤ 3 := by
      rcases layer_steps hc hb (port i) he with he' | he' <;> omega
    rw [at_near i v hv, show value w = L i (H.dist (port i) w) by
      by_cases h : H.dist (port i) w < 3
      · exact at_near i w h
      · exact at_frontier i w (by omega)]
    rcases layer_steps hc hb (port i) he with he' | he'
    · rw [he']
      exact patch_adj (hz i).2.1 (hz i).2.2.1 (hz i).2.2.2 hv
    · rw [he']
      exact (patch_adj (hz i).2.1 (hz i).2.2.1 (hz i).2.2.2
        (show H.dist (port i) w < 3 by omega)).symm
  refine ⟨⟨value, ?_⟩, ?_⟩
  · intro v w he
    change C5.Adj (value v) (value w)
    by_cases hv : near v
    · obtain ⟨i, hi⟩ := hv
      exact edge_near i hi he
    · by_cases hw : near w
      · obtain ⟨i, hi⟩ := hw
        exact (edge_near i hi he.symm).symm
      · simpa only [value, dif_neg hv, dif_neg hw] using base.map_adj he
  · intro i
    change C5.Adj (value (port i)) (mate i)
    rw [at_near i (port i) (by simp), SimpleGraph.dist_self]
    exact (hz i).1

/-- A connected bipartite piece with well-separated left endpoints of
its crossing edges can be filled around any colouring of its complement. -/
private theorem glue_of_distant_ports {ι : Type*} (g : G.induce Sᶜ →g C5)
    (left : ι → S) (right : ι → (Sᶜ : Set V))
    (hcut : ∀ (a : S) (b : (Sᶜ : Set V)), G.Adj a.val b.val →
      ∃ i, a = left i ∧ b = right i)
    (hc : (G.induce S).Connected) (hb : (G.induce S).Colorable 2)
    (hfar : ∀ i j, i ≠ j → 6 ≤ (G.induce S).dist (left i) (left j)) :
      Nonempty (G →g C5) := by
  obtain ⟨f, hf⟩ := distant_ports hc hb left (fun i => g (right i)) hfar
  refine ⟨glueHom G S f g ?_⟩
  intro a b he
  obtain ⟨i,rfl,rfl⟩ := hcut a b he
  exact hf i

/-- A cut that can be sewn together from smaller pentagon-colourable graphs. -/
private def ReducibleCut {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  (∀ (a : S) (b : (Sᶜ : Set V)), ¬ G.Adj a.val b.val) ∨
  (∃ (a₀ : S) (b₀ : (Sᶜ : Set V)),
    ∀ (a : S) (b : (Sᶜ : Set V)), G.Adj a.val b.val → a = a₀ ∧ b = b₀) ∨
  (∃ (a₁ a₂ : S) (b₁ b₂ : (Sᶜ : Set V)),
    (∀ (a : S) (b : (Sᶜ : Set V)), G.Adj a.val b.val →
      (a = a₁ ∧ b = b₁) ∨ (a = a₂ ∧ b = b₂)) ∧
    (G.induce S).Connected ∧ (G.induce S).Colorable 2 ∧
    a₁ ≠ a₂ ∧ ¬ (G.induce S).Adj a₁ a₂) ∨
  (∃ k : ℕ, ∃ (left : Fin k → S) (right : Fin k → (Sᶜ : Set V)),
    (∀ (a : S) (b : (Sᶜ : Set V)), G.Adj a.val b.val →
      ∃ i, a = left i ∧ b = right i) ∧
    (G.induce S).Connected ∧ (G.induce S).Colorable 2 ∧
    ∀ i j, i ≠ j → 6 ≤ (G.induce S).dist (left i) (left j))

private def NoReducibleCut {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, S.Nonempty → (Sᶜ : Set V).Nonempty → ¬ ReducibleCut G S

private def HasPortCompression {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (S : Set V) (a₁ a₂ : S),
    (∀ (a : S) (b : (Sᶜ : Set V)), G.Adj a.val b.val → a = a₁ ∨ a = a₂) ∧
    (G.induce S).Colorable 2 ∧ (a₁ = a₂ ∨ (G.induce S).Adj a₁ a₂) ∧
    ((ports S a₁ a₂)ᶜ : Set V).Nonempty

private def CutCore {V : Type*} (G : SimpleGraph V) : Prop :=
  NoReducibleCut G ∧ ¬ HasPortCompression G

private theorem glue_of_reducible_cut (f : G.induce S →g C5)
    (g : G.induce Sᶜ →g C5) (h : ReducibleCut G S) : Nonempty (G →g C5) := by
  rcases h with h₀ | h₁ | h₂ | h₃
  · exact glue_of_no_crossing G S f g h₀
  · obtain ⟨a,b,h⟩ := h₁
    exact glue_of_one_crossing G S f g a b h
  · obtain ⟨a₁,a₂,b₁,b₂,h,hconn,hcolor,hne,hnadj⟩ := h₂
    exact glue_of_bipartite_side G S g a₁ a₂ b₁ b₂ h hconn hcolor hne hnadj
  · obtain ⟨k,left,right,h,hconn,hcolor,hfar⟩ := h₃
    exact glue_of_distant_ports G S g left right h hconn hcolor hfar

private theorem core_connected {V : Type*} {G : SimpleGraph V}
    (hn : Nonempty V) (h : NoReducibleCut G) : G.Connected := by
  refine @SimpleGraph.Connected.mk V G ?_ hn
  intro a b
  by_contra! hnr
  let S : Set V := {v | G.Reachable a v}
  apply h S ⟨a, Reachable.refl _⟩ ⟨b,hnr⟩
  left
  intro u v huv
  exact v.property (u.property.trans huv.reachable)

private theorem cut_of_bridge {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : G.IsBridge s(a,b)) :
    ∃ S : Set V, S.Nonempty ∧ (Sᶜ : Set V).Nonempty ∧ ReducibleCut G S := by
  let H := G.deleteEdges {s(a,b)}
  let S : Set V := {v | H.Reachable a v}
  have ha : a ∈ S := Reachable.refl _
  have hb : b ∉ S := isBridge_iff.mp hab
  refine ⟨S, ⟨a,ha⟩, ⟨b,hb⟩, Or.inr (Or.inl ⟨⟨a,ha⟩,⟨b,hb⟩,?_⟩)⟩
  intro u v huv
  have hdel : s(u.val,v.val) = s(a,b) := by
    by_contra hneq
    have he : H.Adj u.val v.val := deleteEdges_adj.mpr ⟨huv,hneq⟩
    exact v.property (u.property.trans he.reachable)
  rcases (Sym2.mk_eq_mk_iff (p := (u.val,v.val)) (q := (a,b))).mp hdel with hpair | hpair
  · exact ⟨Subtype.ext (congrArg Prod.fst hpair), Subtype.ext (congrArg Prod.snd hpair)⟩
  · have hu : u.val = b := congrArg Prod.fst hpair
    exact False.elim (hb (hu ▸ u.property))

private theorem core_no_bridges {V : Type*} {G : SimpleGraph V}
    (h : NoReducibleCut G) (a b : V) : ¬ G.IsBridge s(a,b) := by
  intro he
  obtain ⟨S,ha,hb,hcut⟩ := cut_of_bridge he
  exact h S ha hb hcut

private theorem card_subtype_lt {V : Type*} [Fintype V] (S : Set V) [Fintype S]
    (hS : (Sᶜ : Set V).Nonempty) : Fintype.card S < Fintype.card V := by
  refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective ?_
  intro h
  obtain ⟨v,hv⟩ := hS
  obtain ⟨w,rfl⟩ := h v
  exact hv w.property

private theorem subcubic_induce {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : ∀ v, (G.neighborSet v).ncard ≤ 3) (S : Set V) (v : S) :
    ((G.induce S).neighborSet v).ncard ≤ 3 :=
  (Set.ncard_le_ncard_of_injOn (t := G.neighborSet v.val) Subtype.val
    (fun _ hw => hw) Subtype.val_injective.injOn).trans (h v.val)

/-- To colour all subcubic graphs at a given girth it suffices to
colour the subcubic graphs with no reducible cut. -/
private theorem reduce_to_core (γ : ℕ)
    (hcore : ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
      G.Connected → (∀ a b : W, ¬ G.IsBridge s(a,b)) → CutCore G →
      (∀ v, (G.neighborSet v).ncard ≤ 3) → (γ : ℕ∞) ≤ G.egirth →
      Nonempty (G →g C5))
    (V : Type) [Fintype V] (G : SimpleGraph V)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 3) (hγ : (γ : ℕ∞) ≤ G.egirth) :
    Nonempty (G →g C5) := by
  classical
  suffices ∀ n : ℕ, ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
    Fintype.card W = n → (∀ v, (H.neighborSet v).ncard ≤ 3) →
    (γ : ℕ∞) ≤ H.egirth → Nonempty (H →g C5) from
      this (Fintype.card V) V G rfl hdeg hγ
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ H hn hd hg
    by_cases hnon : Nonempty W
    · by_cases core : NoReducibleCut H
      · by_cases port : HasPortCompression H
        · obtain ⟨S,a₁,a₂,hcut,hb,ha,hcomp⟩ := port
          let T := ports S a₁ a₂
          let : Fintype T := Fintype.ofFinite T
          have ht := (card_subtype_lt T hcomp).trans_le hn.le
          obtain ⟨f⟩ := ih _ ht T (H.induce T) rfl (subcubic_induce hd T)
            (hg.trans (IsContained.egirth_le ⟨(Embedding.induce T).toCopy⟩))
          exact fill_bipartite_piece H S a₁ a₂ hcut hb ha f
        · exact hcore W H (core_connected hnon core) (core_no_bridges core) ⟨core,port⟩ hd hg
      · unfold NoReducibleCut at core
        push Not at core
        obtain ⟨S, hS, hSc, hcut⟩ := core
        let : Fintype S := Fintype.ofFinite S
        let : Fintype (Sᶜ : Set W) := Fintype.ofFinite (Sᶜ : Set W)
        have hleft := (card_subtype_lt S hSc).trans_le hn.le
        have hright := (card_subtype_lt (Sᶜ : Set W) (by simpa using hS)).trans_le hn.le
        obtain ⟨f⟩ := ih _ hleft S (H.induce S) rfl (subcubic_induce hd S)
          (hg.trans (IsContained.egirth_le ⟨(Embedding.induce S).toCopy⟩))
        obtain ⟨g⟩ := ih _ hright (Sᶜ : Set W) (H.induce Sᶜ) rfl (subcubic_induce hd Sᶜ)
          (hg.trans (IsContained.egirth_le ⟨(Embedding.induce Sᶜ).toCopy⟩))
        exact glue_of_reducible_cut H S f g hcut
    · exact ⟨⟨fun _ => 0, fun {u} {_} _ => (hnon ⟨u⟩).elim⟩⟩


private def HasTwoEdgeSeparator {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, S.Nonempty ∧ (Sᶜ : Set V).Nonempty ∧
    ∃ (a₁ a₂ : S) (b₁ b₂ : (Sᶜ : Set V)),
      ∀ (a : S) (b : (Sᶜ : Set V)), G.Adj a.val b.val →
        (a = a₁ ∧ b = b₁) ∨ (a = a₂ ∧ b = b₂)

/-- The core without a two-edge separator. Together with bridgelessness,
this is the branch without any cut of size at most two. -/
def H1 : Prop :=
  ∃ γ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.Connected → (∀ a b : V, ¬ G.IsBridge s(a,b)) →
    ¬ HasTwoEdgeSeparator G → CutCore G →
    (∀ v, (G.neighborSet v).ncard ≤ 3) → (γ : ℕ∞) ≤ G.egirth →
    Nonempty (G →g C5)

/-- The remaining graphs have a two-edge separator, but none of
the explicitly removable cuts or compressible bipartite pieces. -/
def H2 : Prop :=
  ∃ γ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.Connected → (∀ a b : V, ¬ G.IsBridge s(a,b)) →
    HasTwoEdgeSeparator G → CutCore G →
    (∀ v, (G.neighborSet v).ncard ≤ 3) → (γ : ℕ∞) ≤ G.egirth →
    Nonempty (G →g C5)

theorem main : H1 → H2 → type_of% @OMA.S_opg_pentagon_problem.main := by
  classical
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  refine ⟨max a b, ?_⟩
  intro V _ G _ hd hg
  apply reduce_to_core (max a b) _ V G _ hg
  · intro W _ H hc hbr hcore hdeg hg'
    by_cases hs : HasTwoEdgeSeparator H
    · exact hb W H hc hbr hs hcore hdeg
        (le_trans (by exact_mod_cast le_max_right a b) hg')
    · exact ha W H hc hbr hs hcore hdeg
        (le_trans (by exact_mod_cast le_max_left a b) hg')
  · intro v
    rw [Set.ncard_eq_toFinset_card', ← G.neighborFinset_def, ← SimpleGraph.degree]
    exact (hd.degree_eq v).le

end OMA.R_opg_pentagon_problem_R1
