import OMAStatements.S_arxiv_2305_07456

/- Crux. For every type V, every acyclic simple graph F on V, and every
four subsets A, B, C, D of V, suppose each of A, B, C, D contains a walk
between every pair of its vertices. If A meets B, B meets C, C meets D, and
D meets A, then either B meets D or there are x in A and y in C with
x = y or F.Adj x y. -/

open SimpleGraph OMA.S_arxiv_2305_07456

namespace OMA.CoarseGridCounterexample

private abbrev Vertex := ℕ × ℕ × ℕ

private def Up (x y : Vertex) : Prop :=
  x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 + 1 = y.2.2

private def Across (x y : Vertex) : Prop :=
  x.1 = y.1 ∧ x.2.2 = 0 ∧ y.2.2 = 0 ∧ x.2.1 + 1 = y.2.1

private def forest : SimpleGraph Vertex where
  Adj x y := Up x y ∨ Up y x ∨ Across x y ∨ Across y x
  symm := by
    constructor
    intro x y h
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  loopless := by
    constructor
    intro x h
    simp [Up, Across] at h

private def Hub (x : Vertex) : Prop := x.1 ≤ x.2.2

private def graph : SimpleGraph Vertex where
  Adj x y := forest.Adj x y ∨ (Hub x ∧ Hub y ∧ x ≠ y)
  symm := by
    constructor
    intro x y h
    rcases h with h | ⟨hx, hy, hn⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hy, hx, hn.symm⟩
  loopless := by
    constructor
    intro x h
    rcases h with h | ⟨_, _, hn⟩
    · exact forest.loopless.irrefl x h
    · exact hn rfl

private theorem within_mono {V : Type} {G : SimpleGraph V} {S T : Set V}
    {x y : V} (h : Within G S x y) (hst : S ⊆ T) : Within G T x y :=
  ⟨h.choose, fun z hz => hst (h.choose_spec z hz)⟩

private theorem within_refl {V : Type} {G : SimpleGraph V} {S : Set V} {x : V}
    (hx : x ∈ S) : Within G S x x := by
  refine ⟨.nil, ?_⟩
  simpa

private theorem within_symm {V : Type} {G : SimpleGraph V} {S : Set V} {x y : V}
    (h : Within G S x y) : Within G S y x := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w.reverse, fun z hz => hw z (by simpa using hz)⟩

private theorem within_trans {V : Type} {G : SimpleGraph V} {S : Set V} {x y z : V}
    (hxy : Within G S x y) (hyz : Within G S y z) : Within G S x z := by
  obtain ⟨p, hp⟩ := hxy
  obtain ⟨q, hq⟩ := hyz
  exact ⟨p.append q, fun t ht => ((p.mem_support_append_iff q).mp ht).elim (hp t) (hq t)⟩

private theorem within_adj {V : Type} {G : SimpleGraph V} {S : Set V} {x y : V}
    (h : G.Adj x y) (hx : x ∈ S) (hy : y ∈ S) : Within G S x y := by
  refine ⟨h.toWalk, ?_⟩
  intro z hz
  change z ∈ [x, y] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  exact hz.elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)

private def WalkConnected {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → Within G S x y

private theorem union_connected {V : Type} {G : SimpleGraph V} {S T : Set V}
    (hS : WalkConnected G S) (hT : WalkConnected G T)
    (hST : (S ∩ T).Nonempty) : WalkConnected G (S ∪ T) := by
  obtain ⟨z, hzS, hzT⟩ := hST
  intro x y hx hy
  have toZ : ∀ {a : V}, a ∈ S ∪ T → Within G (S ∪ T) a z := by
    intro a ha
    exact ha.elim
      (fun h => within_mono (hS h hzS) Set.subset_union_left)
      (fun h => within_mono (hT h hzT) Set.subset_union_right)
  exact within_trans (toZ hx) (within_symm (toZ hy))

private theorem walk_crosses {V : Type} {G : SimpleGraph V} {x y : V}
    (w : G.Walk x y) {P : V → Prop} (hx : P x) (hy : ¬ P y) :
    ∃ a b, G.Adj a b ∧ P a ∧ ¬ P b ∧ a ∈ w.support ∧ b ∈ w.support := by
  classical
  induction w with
  | nil => exact (hy hx).elim
  | @cons a b c hab p ih =>
    by_cases hb : P b
    · obtain ⟨u, v, huv, hu, hv, hpu, hpv⟩ := ih hb hy
      exact ⟨u, v, huv, hu, hv, List.mem_cons_of_mem _ hpu, List.mem_cons_of_mem _ hpv⟩
    · exact ⟨a, b, hab, hx, hb, (Walk.cons hab p).start_mem_support,
        List.mem_cons_of_mem _ p.start_mem_support⟩

private theorem no_ring_in_forest {V : Type} {F : SimpleGraph V} (hF : F.IsAcyclic)
    {A B C D : Set V} (hA : WalkConnected F A) (hB : WalkConnected F B)
    (hC : WalkConnected F C) (hD : WalkConnected F D)
    (hab : (A ∩ B).Nonempty) (hbc : (B ∩ C).Nonempty)
    (hcd : (C ∩ D).Nonempty) (hda : (D ∩ A).Nonempty)
    (hac : ∀ ⦃a c⦄, a ∈ A → c ∈ C → a ≠ c ∧ ¬ F.Adj a c)
    (hbd : Disjoint B D) : False := by
  classical
  obtain ⟨a, haA, haB⟩ := hab
  obtain ⟨c, hcB, hcC⟩ := hbc
  obtain ⟨d, hdC, hdD⟩ := hcd
  obtain ⟨e, heD, heA⟩ := hda
  obtain ⟨p, hp⟩ := hB haB hcB
  let S := A ∪ (D ∪ C)
  have hq : Within F S a c :=
    within_trans (within_mono (hA haA heA) (fun _ h => Or.inl h))
      (within_trans (within_mono (hD heD hdD) (fun _ h => Or.inr (Or.inl h)))
        (within_mono (hC hdC hcC) (fun _ h => Or.inr (Or.inr h))))
  obtain ⟨q, hq⟩ := hq
  have hpaths : p.toPath = q.toPath := isAcyclic_iff_path_unique.mp hF _ _
  have hcA : ¬ c ∈ A := fun h => (hac h hcC).1 rfl
  obtain ⟨u, v, huv, huA, hvA, _, hv⟩ := walk_crosses p.toPath.val haA hcA
  have hvB : v ∈ B := hp v (p.support_toPath_subset hv)
  have hvq : v ∈ q.toPath.val.support := by simpa only [hpaths] using hv
  have hvS : v ∈ S := hq v (q.support_toPath_subset hvq)
  rcases hvS with h | h | h
  · exact hvA h
  · exact (Set.disjoint_left.mp hbd) hvB h
  · exact (hac huA h).2 huv

private theorem bridge_of_cut {V : Type} {F : SimpleGraph V} {x y : V}
    {P : V → Prop} (hx : P x) (hy : ¬ P y)
    (hcut : ∀ ⦃a b⦄, F.Adj a b → P a → ¬ P b → a = x ∧ b = y) :
    F.IsBridge s(x, y) := by
  rw [isBridge_iff]
  rintro ⟨w⟩
  obtain ⟨a, b, hab, ha, hb, _, _⟩ := walk_crosses w hx hy
  have hadj := deleteEdges_adj.mp hab
  obtain ⟨rfl, rfl⟩ := hcut hadj.1 ha hb
  exact hadj.2 (Set.mem_singleton _)

private theorem up_bridge {a b : Vertex} (h : Up a b) :
    forest.IsBridge s(a, b) := by
  obtain ⟨hr, hc, hh⟩ := h
  refine bridge_of_cut (P := fun x =>
    x.1 ≠ a.1 ∨ x.2.1 ≠ a.2.1 ∨ x.2.2 ≤ a.2.2) (by omega) (by omega) ?_
  intro x y hxy hx hy
  change Up x y ∨ Up y x ∨ Across x y ∨ Across y x at hxy
  simp only [Up, Across] at hxy
  constructor <;> apply Prod.ext <;> (try apply Prod.ext) <;> omega

private theorem across_bridge {a b : Vertex} (h : Across a b) :
    forest.IsBridge s(a, b) := by
  obtain ⟨hr, ha, hb, hc⟩ := h
  refine bridge_of_cut (P := fun x => x.1 ≠ a.1 ∨ x.2.1 ≤ a.2.1)
    (by omega) (by omega) ?_
  intro x y hxy hx hy
  change Up x y ∨ Up y x ∨ Across x y ∨ Across y x at hxy
  simp only [Up, Across] at hxy
  constructor <;> apply Prod.ext <;> (try apply Prod.ext) <;> omega

private theorem forest_acyclic : forest.IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro a b h
  rcases h with h | h | h | h
  · exact up_bridge h
  · rw [Sym2.eq_swap]
    exact up_bridge h
  · exact across_bridge h
  · rw [Sym2.eq_swap]
    exact across_bridge h

private theorem within_forest {S : Set Vertex} {x y : Vertex}
    (h : Within graph S x y) (hS : ∀ z ∈ S, ¬ Hub z) : Within forest S x y := by
  obtain ⟨w, hw⟩ := h
  induction w with
  | nil => exact within_refl (hw _ Walk.nil.start_mem_support)
  | @cons a b c hadj p ih =>
    have ha : a ∈ S := hw _ (Walk.cons hadj p).start_mem_support
    have hb : b ∈ S := hw _ (List.mem_cons_of_mem _ p.start_mem_support)
    have hlocal : forest.Adj a b := hadj.elim id (fun h => (hS a ha h.1).elim)
    exact within_trans (within_adj hlocal ha hb)
      (ih fun z hz => hw z (List.mem_cons_of_mem _ hz))

private theorem along_steps {V : Type} {G : SimpleGraph V} {S : Set V}
    (f : ℕ → V) (hf : ∀ t, G.Adj (f t) (f (t+1))) {i j : ℕ} (hij : i ≤ j) :
    (∀ t, i ≤ t → t ≤ j → f t ∈ S) → Within G S (f i) (f j) := by
  induction j, hij using Nat.le_induction with
  | base =>
    intro hs
    exact within_refl (hs i le_rfl le_rfl)
  | succ j hij ih =>
    intro hs
    exact within_trans (ih fun t hit htj => hs t hit (by omega))
      (within_adj (hf j) (hs j hij (by omega)) (hs (j+1) (by omega) le_rfl))

private theorem up_adj (r c h : ℕ) : graph.Adj (r, c, h) (r, c, h+1) :=
  Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)

private theorem across_adj (r c : ℕ) : graph.Adj (r, c, 0) (r, c+1, 0) :=
  Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))

private def hubAbove (x : Vertex) : Vertex := (x.1, x.2.1, max x.1 x.2.2)

private theorem hub_above (x : Vertex) : Hub (hubAbove x) :=
  le_max_left _ _

private theorem within_hubAbove {S : Set Vertex} (x : Vertex)
    (hs : ∀ t, x.2.2 ≤ t → (x.1, x.2.1, t) ∈ S) :
    Within graph S x (hubAbove x) :=
  along_steps (fun t => (x.1, x.2.1, t)) (up_adj x.1 x.2.1)
    (le_max_right x.1 x.2.2) (fun t ht _ => hs t ht)

private theorem within_hubs {S : Set Vertex} {x y : Vertex} (hx : x ∈ S) (hy : y ∈ S)
    (hX : Hub x) (hY : Hub y) : Within graph S x y := by
  classical
  by_cases heq : x = y
  · subst y
    exact within_refl hx
  · exact within_adj (Or.inr ⟨hX, hY, heq⟩) hx hy

private theorem join_columns {S : Set Vertex} (x y : Vertex)
    (hx : ∀ t, x.2.2 ≤ t → (x.1, x.2.1, t) ∈ S)
    (hy : ∀ t, y.2.2 ≤ t → (y.1, y.2.1, t) ∈ S) : Within graph S x y :=
  within_trans (within_hubAbove x hx)
    (within_trans (within_hubs (hx _ (le_max_right _ _)) (hy _ (le_max_right _ _))
      (hub_above x) (hub_above y)) (within_symm (within_hubAbove y hy)))

private def box (m : ℕ) : Finset Vertex :=
  (Finset.range (m+1)).product ((Finset.range (m+1)).product (Finset.range (m+1)))

private theorem mem_box {m : ℕ} {x : Vertex} :
    x ∈ box m ↔ x.1 ≤ m ∧ x.2.1 ≤ m ∧ x.2.2 ≤ m := by
  simp [box, Nat.lt_succ_iff]

private theorem ray_escapes (r : Ray graph) (N m : ℕ) :
    ∃ i ≥ N, r.val i ∉ box m := by
  let f : ℕ → Vertex := fun t => r.val (t + N)
  have hf : Function.Injective f := by
    intro a b hab
    have h := r.property.1 hab
    omega
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ :=
    (Set.infinite_range_of_injective hf).exists_notMem_finset (box m)
  exact ⟨t+N, by omega, ht⟩

private theorem graph_oneEnded : OneEnded graph := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · constructor
    all_goals
      first
      | exact ⟨(0, 0, 0)⟩
      | intro x y
        obtain ⟨w, _⟩ := join_columns (S := Set.univ) x y
          (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _)
        exact ⟨w⟩
  · refine ⟨⟨fun n => (0, n, 0), ?_, across_adj 0⟩⟩
    intro a b hab
    exact congrArg (fun x : Vertex => x.2.1) hab
  · intro r s F N
    let size : Vertex → ℕ := fun x => max x.1 (max x.2.1 x.2.2)
    let m := F.sup size
    have hF : ∀ x ∈ F, x ∈ box m := by
      intro x hx
      have hb : size x ≤ m := Finset.le_sup hx
      change max x.1 (max x.2.1 x.2.2) ≤ m at hb
      simpa only [mem_box, max_le_iff] using hb
    have upFree : ∀ x : Vertex, x ∉ box m → ∀ t, x.2.2 ≤ t →
        (x.1, x.2.1, t) ∈ (F : Set Vertex)ᶜ := by
      intro x hx t ht hmem
      obtain ⟨hr, hc, hh⟩ := mem_box.mp (hF _ hmem)
      exact hx (mem_box.mpr ⟨hr, hc, ht.trans hh⟩)
    obtain ⟨i, hiN, hi⟩ := ray_escapes r N m
    obtain ⟨j, hjN, hj⟩ := ray_escapes s N m
    exact ⟨i, hiN, j, hjN, join_columns _ _ (upFree _ hi) (upFree _ hj)⟩

private theorem short_walk {x y : Vertex} (p : graph.Walk x y) :
    x.2.2 + p.length < x.1 →
    y.1 = x.1 ∧ y.2.2 ≤ x.2.2 + p.length ∧
    y.2.1 ≤ x.2.1 + p.length ∧ x.2.1 ≤ y.2.1 + p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    intro h
    simp only [Walk.length_cons] at h ⊢
    have ha : ¬ Hub a := by
      unfold Hub
      omega
    have hab' : forest.Adj a b := hab.elim id (fun h => (ha h.1).elim)
    change Up a b ∨ Up b a ∨ Across a b ∨ Across b a at hab'
    simp only [Up, Across] at hab'
    have hstep : b.1 = a.1 ∧ b.2.2 ≤ a.2.2 + 1 ∧
        b.2.1 ≤ a.2.1 + 1 ∧ a.2.1 ≤ b.2.1 + 1 := by
      rcases hab' with h' | h' | h' | h' <;> omega
    obtain ⟨hr, hh, hc, hc'⟩ := hstep
    obtain ⟨hr', hh', hcol, hcol'⟩ := ih (by omega)
    exact ⟨hr'.trans hr, by omega, by omega, by omega⟩

private def rayIndex : Sum Rays.Vertex Rays.Edge → ℕ × ℕ
  | .inl (r, j) => (r, 2*j)
  | .inr (r, j) => (r, 2*j+1)

private theorem ray_index_gap {a b : Sum Rays.Vertex Rays.Edge}
    (hne : a ≠ b) (hni : ¬ Rays.Incident a b)
    (hr : (rayIndex a).1 = (rayIndex b).1) :
    (rayIndex a).2 + 2 ≤ (rayIndex b).2 ∨ (rayIndex b).2 + 2 ≤ (rayIndex a).2 := by
  rcases a with ⟨r, i⟩ | ⟨r, i⟩ <;> rcases b with ⟨s, j⟩ | ⟨s, j⟩ <;>
    change r = s at hr <;> subst s <;>
    simp [rayIndex, Rays, Pattern.Incident] at * <;> omega

private def block (k r j : ℕ) : Set Vertex :=
  (fun t : ℕ => (r, t, 0)) '' Set.Icc (k*j) (k*(j+1))

private theorem block_connected (k r j : ℕ) : WalkConnected graph (block k r j) := by
  intro x y hx hy
  obtain ⟨a, ⟨ha, ha'⟩, rfl⟩ := hx
  obtain ⟨b, ⟨hb, hb'⟩, rfl⟩ := hy
  have hwalk {i t : ℕ} (h : i ≤ t) (hi : k*j ≤ i) (ht : t ≤ k*(j+1)) :
      Within graph (block k r j) (r, i, 0) (r, t, 0) :=
    along_steps (fun c => (r, c, 0)) (across_adj r) h
      (fun c hci hct => ⟨c, ⟨hi.trans hci, hct.trans ht⟩, rfl⟩)
  rcases le_total a b with h | h
  · exact hwalk h ha hb'
  · exact within_symm (hwalk h hb ha')

private theorem block_gap {k i j : ℕ} (h : i+2 ≤ j) :
    k*(i+1) + k ≤ k*j := by
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left k h

private theorem graph_rays : AsymptoticMinor graph Rays := by
  intro k hk
  refine ⟨{
    part := fun a => block k (k + (rayIndex a).1) (rayIndex a).2
    nonempty := ?_
    connected := fun a => block_connected k _ _
    source := ?_
    target := ?_
    separated := ?_ }⟩
  · intro a
    exact ⟨_, _, ⟨le_rfl, Nat.mul_le_mul_left _ (by omega)⟩, rfl⟩
  · rintro ⟨r, j⟩
    let c := k*(2*j+1)
    refine ⟨(k+r, c, 0), ⟨c, ⟨le_rfl, ?_⟩, rfl⟩, ⟨c, ⟨?_, le_rfl⟩, rfl⟩⟩
    · change k*(2*j+1) ≤ k*(2*j+1+1)
      exact Nat.mul_le_mul_left _ (by omega)
    · change k*(2*j) ≤ k*(2*j+1)
      exact Nat.mul_le_mul_left _ (by omega)
  · rintro ⟨r, j⟩
    let c := k*(2*j+1+1)
    have hc : k * (2*(j+1)) = c := by
      unfold c
      congr 1
    refine ⟨(k+r, c, 0), ⟨c, ⟨?_, le_rfl⟩, rfl⟩, ⟨c, ⟨?_, ?_⟩, rfl⟩⟩
    · change k*(2*j+1) ≤ k*(2*j+1+1)
      exact Nat.mul_le_mul_left _ (by omega)
    · exact hc.le
    · change c ≤ k * (2*(j+1)+1)
      rw [← hc]
      exact Nat.mul_le_mul_left _ (by omega)
  · intro a b hne hni x y hx hy w
    obtain ⟨i, ⟨hi, hi'⟩, rfl⟩ := hx
    obtain ⟨j, ⟨hj, hj'⟩, rfl⟩ := hy
    by_contra! hw
    have ⟨hr, _, hc, hc'⟩ := short_walk w (by dsimp; omega)
    dsimp at hr hc hc'
    have hr' : (rayIndex a).1 = (rayIndex b).1 := by omega
    rcases ray_index_gap hne hni hr' with h | h
    · have hh := block_gap (k := k) h
      omega
    · have hh := block_gap (k := k) h
      omega

private def Apart (A B : Set Vertex) : Prop :=
  ∀ ⦃x y⦄, x ∈ A → y ∈ B → x ≠ y ∧ ¬ graph.Adj x y

private theorem part_apart (M : FatModel graph HalfGrid 2)
    {a b : Sum HalfGrid.Vertex HalfGrid.Edge} (hne : a ≠ b)
    (hni : ¬ HalfGrid.Incident a b) : Apart (M.part a) (M.part b) := by
  intro x y hx hy
  have h := M.separated a b hne hni hx hy
  constructor
  · rintro rfl
    have := h Walk.nil
    simp at this
  · intro hadj
    have := h hadj.toWalk
    simp at this

private theorem union_apart {A B C D : Set Vertex}
    (hac : Apart A C) (had : Apart A D) (hbc : Apart B C) (hbd : Apart B D) :
    Apart (A ∪ B) (C ∪ D) := by
  intro x y hx hy
  exact hx.elim (fun h => hy.elim (hac h) (had h)) (fun h => hy.elim (hbc h) (hbd h))

private def corner (M : FatModel graph HalfGrid 2) (v : HalfGrid.Vertex)
    (e : HalfGrid.Edge) : Set Vertex :=
  M.part (.inl v) ∪ M.part (.inr e)

private theorem incident_meets (M : FatModel graph HalfGrid 2)
    {v : HalfGrid.Vertex} {e : HalfGrid.Edge}
    (h : v = HalfGrid.startVertex e ∨ v = HalfGrid.endVertex e) :
    (M.part (.inl v) ∩ M.part (.inr e)).Nonempty := by
  rcases h with rfl | rfl
  · obtain ⟨x, he, hv⟩ := M.source e
    exact ⟨x, hv, he⟩
  · obtain ⟨x, he, hv⟩ := M.target e
    exact ⟨x, hv, he⟩

private theorem next_corner (M : FatModel graph HalfGrid 2)
    {v w : HalfGrid.Vertex} {e f : HalfGrid.Edge}
    (h : w = HalfGrid.startVertex e ∨ w = HalfGrid.endVertex e) :
    (corner M v e ∩ corner M w f).Nonempty := by
  obtain ⟨x, hV, hE⟩ := incident_meets M h
  exact ⟨x, Or.inr hE, Or.inl hV⟩

private def gridCol : Sum HalfGrid.Vertex HalfGrid.Edge → ℕ
  | .inl v => v.2
  | .inr e => e.2.2

private theorem incident_columns {a b : Sum HalfGrid.Vertex HalfGrid.Edge}
    (h : HalfGrid.Incident a b) : gridCol b ≤ gridCol a + 1 := by
  rcases a with v | e <;> rcases b with w | f
  · exact h.elim
  · rcases h with rfl | rfl <;> rcases f with ⟨d, r, c⟩ <;>
      cases d <;> simp [gridCol, HalfGrid] <;> omega
  · rcases h with rfl | rfl <;> rcases e with ⟨d, r, c⟩ <;>
      cases d <;> simp [gridCol, HalfGrid]
  · exact h.elim

private theorem square_uses_hub (M : FatModel graph HalfGrid 2) (n : ℕ)
    (h : ∀ i, n ≤ gridCol i → gridCol i ≤ n+1 → ∀ x ∈ M.part i, ¬ Hub x) :
    False := by
  let A := corner M (0, n) (true, 0, n)
  let B := corner M (1, n) (false, 1, n)
  let C := corner M (1, n+1) (true, 0, n+1)
  let D := corner M (0, n+1) (false, 0, n)
  have cornerConnected (v : HalfGrid.Vertex) (e : HalfGrid.Edge)
      (hve : v = HalfGrid.startVertex e ∨ v = HalfGrid.endVertex e)
      (hv : n ≤ v.2 ∧ v.2 ≤ n+1) (he : n ≤ e.2.2 ∧ e.2.2 ≤ n+1) :
      WalkConnected forest (corner M v e) := by
    intro x y hx hy
    apply within_forest (union_connected (M.connected (.inl v)) (M.connected (.inr e))
      (incident_meets M hve) hx hy)
    intro z hz
    exact hz.elim (h (.inl v) hv.1 hv.2 z) (h (.inr e) he.1 he.2 z)
  have hA : WalkConnected forest A := by
    apply cornerConnected <;> simp [HalfGrid]
  have hB : WalkConnected forest B := by
    apply cornerConnected <;> simp [HalfGrid]
  have hC : WalkConnected forest C := by
    apply cornerConnected <;> simp [HalfGrid]
  have hD : WalkConnected forest D := by
    apply cornerConnected <;> simp [HalfGrid]
  have hAB : (A ∩ B).Nonempty := by
    apply next_corner <;> simp [HalfGrid]
  have hBC : (B ∩ C).Nonempty := by
    apply next_corner <;> simp [HalfGrid]
  have hCD : (C ∩ D).Nonempty := by
    apply next_corner <;> simp [HalfGrid]
  have hDA : (D ∩ A).Nonempty := by
    apply next_corner <;> simp [HalfGrid]
  have hAC : Apart A C := by
    apply union_apart <;> apply part_apart <;> simp [HalfGrid, Pattern.Incident]
  have hBD : Apart B D := by
    apply union_apart <;> apply part_apart <;> simp [HalfGrid, Pattern.Incident]
  apply no_ring_in_forest forest_acyclic hA hB hC hD hAB hBC hCD hDA
  · intro a c ha hc
    exact ⟨(hAC ha hc).1, fun hadj => (hAC ha hc).2 (Or.inl hadj)⟩
  · apply Set.disjoint_left.mpr
    intro x hb hd
    exact (hBD hb hd).1 rfl

private theorem graph_no_grid : ¬ AsymptoticMinor graph HalfGrid := by
  classical
  intro h
  obtain ⟨M⟩ := h 2 (by omega)
  by_cases hfirst : ∃ i, gridCol i ≤ 1 ∧ ∃ x ∈ M.part i, Hub x
  · obtain ⟨i, hi, x, hxi, hx⟩ := hfirst
    apply square_uses_hub M 3
    intro j hj _ y hyj hy
    have hne : i ≠ j := by
      rintro rfl
      omega
    have hni : ¬ HalfGrid.Incident i j := by
      intro hij
      have := incident_columns hij
      omega
    obtain ⟨hn, hnAdj⟩ := part_apart M hne hni hxi hyj
    exact hnAdj (Or.inr ⟨hx, hy, hn⟩)
  · apply square_uses_hub M 0
    intro i _ hi x hxi hx
    exact hfirst ⟨i, hi, x, hxi, hx⟩

end OMA.CoarseGridCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2305_07456.main) := by
  intro h
  open OMA.CoarseGridCounterexample in
  exact graph_no_grid (h Vertex graph graph_oneEnded graph_rays)
