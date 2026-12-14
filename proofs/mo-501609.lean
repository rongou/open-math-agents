import OMAStatements.S_mo_501609

-- Problem: Equivalence of definitions of havens in structural graph theory
-- Upstream: formal-conjectures statements/mo-501609.lean:0 (declaration OMA.S_mo_501609.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
# A type 2 (nested) haven of order k yields a type 1 (touching) haven of order k

This is a known result, not a new one. The implication follows from the Seymour–Thomas
tree-width duality theorem (J. Combin. Theory Ser. B 58, 1993) together with the easy fact that a
type 2 haven of order `k` rules out tree decompositions of width less than `k - 1`. The
MathOverflow question asks for a simpler, direct proof; this file does not give one. It formalizes
the standard route, from scratch, following F. Mazoit, *A simple proof of the tree-width duality
theorem* (arXiv:1309.2266).

1. A type 2 haven of order `k` forces a bag with at least `k` vertices in every tree
   decomposition. Each node points to the side of an edge where its haven component lies. Two
   nodes that point at each other contradict monotonicity at their adhesion. A tree has fewer
   edges than nodes, so by pigeonhole some two nodes do point at each other.
2. Partial (<k)-decompositions and their flaps (Mazoit). Take an inclusion-minimal upward-closed
   family `B` of vertex sets that contains a flap of every partial decomposition.
3. Gluing lemma: let `X`, `Y` be flaps that do not touch, and take a minimum separator `S` of
   `N[X]` and `N[Y]`. Re-bag each decomposition onto the other side of `S` and join the two along
   `S`. The bags do not grow; this follows from the minimality of `S` alone, so no Menger's theorem
   is needed. Hence the members of `B` pairwise touch.
4. The star decomposition at `Z` (|Z| < k) shows that some component of `G - Z` lies in `B`. These
   components form a type 1 haven.
-/

/-! Part 1: walks avoiding a vertex set, connected vertex sets, components. -/

namespace MO501609

open SimpleGraph

section RA

variable {V : Type*} {G : SimpleGraph V}

/-- `RA G D a b`: some walk from `a` to `b` has no vertex in `D`. -/
def RA (G : SimpleGraph V) (D : Set V) (a b : V) : Prop :=
  ∃ p : G.Walk a b, ∀ z ∈ p.support, z ∉ D

theorem RA.left {D : Set V} {a b : V} (h : RA G D a b) : a ∉ D := by
  obtain ⟨p, hp⟩ := h
  exact hp a p.start_mem_support

theorem RA.right {D : Set V} {a b : V} (h : RA G D a b) : b ∉ D := by
  obtain ⟨p, hp⟩ := h
  exact hp b p.end_mem_support

theorem RA.refl {D : Set V} {a : V} (ha : a ∉ D) : RA G D a a :=
  ⟨Walk.nil, fun z hz => by simp at hz; subst hz; exact ha⟩

theorem RA.symm {D : Set V} {a b : V} (h : RA G D a b) : RA G D b a := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, fun z hz => hp z (by simpa using hz)⟩

theorem RA.trans {D : Set V} {a b c : V} (h1 : RA G D a b) (h2 : RA G D b c) :
    RA G D a c := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  refine ⟨p.append q, fun z hz => ?_⟩
  rw [Walk.mem_support_append_iff] at hz
  rcases hz with hz | hz
  · exact hp z hz
  · exact hq z hz

theorem RA.adj {D : Set V} {a b : V} (ha : a ∉ D) (hb : b ∉ D) (h : G.Adj a b) :
    RA G D a b :=
  ⟨Walk.cons h Walk.nil, fun z hz => by
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb⟩

theorem RA.of_eq_or_adj {D : Set V} {a b : V} (ha : a ∉ D) (hb : b ∉ D)
    (h : a = b ∨ G.Adj a b) : RA G D a b := by
  rcases h with rfl | h
  · exact RA.refl ha
  · exact RA.adj ha hb h

theorem RA.mono {D D' : Set V} {a b : V} (hD : D' ⊆ D) (h : RA G D a b) : RA G D' a b := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun z hz hz' => hp z hz (hD hz')⟩

theorem walk_closed {D Z : Set V} (hZ : ∀ z ∈ Z, ∀ w, G.Adj z w → w ∉ D → w ∈ Z) :
    ∀ {a b : V} (p : G.Walk a b), a ∈ Z → (∀ z ∈ p.support, z ∉ D) → b ∈ Z
  | _, _, .nil, ha, _ => ha
  | _, _, .cons hadj q, ha, hp =>
    walk_closed hZ q (hZ _ ha _ hadj (hp _ (by simp)))
      (fun z hz => hp z (by simp [hz]))

/-- Closed-set principle: a set closed under adjacency (outside `D`) contains everything
reachable from it while avoiding `D`. -/
theorem RA.closed {D Z : Set V} {a b : V}
    (hZ : ∀ z ∈ Z, ∀ w, G.Adj z w → w ∉ D → w ∈ Z) (ha : a ∈ Z) (h : RA G D a b) :
    b ∈ Z := by
  obtain ⟨p, hp⟩ := h
  exact walk_closed hZ p ha hp

theorem RA.map {W : Type*} {H : SimpleGraph W} (f : G →g H) {D : Set W} {a b : V}
    (h : RA G (f ⁻¹' D) a b) : RA H D (f a) (f b) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.map f, fun z hz => ?_⟩
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact hp y hy

theorem RA.of_mem_support [DecidableEq V] {D : Set V} {a b z : V} (p : G.Walk a b)
    (hp : ∀ y ∈ p.support, y ∉ D) (hz : z ∈ p.support) : RA G D a z :=
  ⟨p.takeUntil z hz, fun y hy => hp y (p.support_takeUntil_subset_support hz hy)⟩

/-- A vertex set is connected if any two of its vertices are joined by a walk inside it.
(The empty set counts as connected.) -/
def Conn (G : SimpleGraph V) (U : Set V) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, RA G Uᶜ a b

theorem conn_empty : Conn G (∅ : Set V) := fun a ha => absurd ha (Set.notMem_empty a)

theorem Conn.link {U : Set V} {D : Set V} (hUD : D ⊆ Uᶜ) (hU : Conn G U) {a b : V}
    (ha : a ∈ U) (hb : b ∈ U) : RA G D a b :=
  (hU a ha b hb).mono hUD

theorem Conn.union {U W : Set V} (hU : Conn G U) (hW : Conn G W) {a b : V} (ha : a ∈ U)
    (hb : b ∈ W) (hab : a = b ∨ G.Adj a b) : Conn G (U ∪ W) := by
  have hUs : (U ∪ W)ᶜ ⊆ Uᶜ := Set.compl_subset_compl.mpr Set.subset_union_left
  have hWs : (U ∪ W)ᶜ ⊆ Wᶜ := Set.compl_subset_compl.mpr Set.subset_union_right
  have hab' : RA G (U ∪ W)ᶜ a b :=
    RA.of_eq_or_adj (by simp [ha]) (by simp [hb]) hab
  intro p hp q hq
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact hU.link hUs hp hq
  · exact ((hU.link hUs hp ha).trans hab').trans (hW.link hWs hb hq)
  · exact ((hW.link hWs hp hb).trans hab'.symm).trans (hU.link hUs ha hq)
  · exact hW.link hWs hp hq

theorem Conn.image {W : Type*} {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f)
    {U : Set V} (hU : Conn G U) : Conn H (f '' U) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  apply RA.map f
  have : f ⁻¹' (f '' U)ᶜ = Uᶜ := by
    rw [Set.preimage_compl, Set.preimage_image_eq U hf]
  rw [this]
  exact hU a ha b hb

/-- Separation principle: a connected set meeting a set `Z` that is closed under adjacency
inside `U` lies in `Z`. -/
theorem Conn.subset_of_closed {U Z : Set V} (hU : Conn G U) {a : V} (ha : a ∈ U) (haZ : a ∈ Z)
    (hZ : ∀ z ∈ Z, ∀ w, G.Adj z w → w ∈ U → w ∈ Z) : U ⊆ Z := fun b hb =>
  RA.closed (D := Uᶜ) (fun z hz w hzw hw => hZ z hz w hzw (by simpa using hw)) haZ
    (hU a ha b hb)

/-- The component of `a` in `G - D`. -/
def comp (G : SimpleGraph V) (D : Set V) (a : V) : Set V := {b | RA G D a b}

theorem mem_comp {D : Set V} {a b : V} : b ∈ comp G D a ↔ RA G D a b := Iff.rfl

theorem mem_comp_self {D : Set V} {a : V} (ha : a ∉ D) : a ∈ comp G D a := RA.refl ha

theorem not_mem_of_mem_comp {D : Set V} {a b : V} (h : b ∈ comp G D a) : b ∉ D := RA.right h

theorem comp_eq_of_RA {D : Set V} {a b : V} (h : RA G D a b) : comp G D a = comp G D b := by
  ext c
  exact ⟨fun hc => h.symm.trans hc, fun hc => h.trans hc⟩

theorem comp_conn [DecidableEq V] (D : Set V) (a : V) : Conn G (comp G D a) := by
  intro b hb c hc
  obtain ⟨p, hp⟩ := hb
  obtain ⟨q, hq⟩ := hc
  refine ⟨p.reverse.append q, fun z hz => ?_⟩
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
  simp only [Set.mem_compl_iff, not_not]
  rcases hz with hz | hz
  · exact RA.of_mem_support p hp hz
  · exact RA.of_mem_support q hq hz

theorem comp_closed {D : Set V} {a b c : V} (hb : b ∈ comp G D a) (hbc : G.Adj b c)
    (hc : c ∉ D) : c ∈ comp G D a :=
  (show RA G D a b from hb).trans (RA.adj (RA.right hb) hc hbc)

theorem subset_comp {U D : Set V} (hU : Conn G U) (hUD : ∀ u ∈ U, u ∉ D) {a : V} (ha : a ∈ U) :
    U ⊆ comp G D a := fun b hb =>
  (hU a ha b hb).mono (fun z hz => by
    simp only [Set.mem_compl_iff]
    exact fun hzU => hUD z hzU hz)

theorem comp_mono_subset {D D' : Set V} (hD : D' ⊆ D) {a : V} : comp G D a ⊆ comp G D' a :=
  fun _ hb => RA.mono hD hb

end RA

section Bridge

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem reach_induce_iff (X : Finset V) {c v : V} (hc : c ∉ X) (hv : v ∉ X) :
    (G.induce {x | x ∉ X}).Reachable ⟨c, hc⟩ ⟨v, hv⟩ ↔ RA G (↑X : Set V) c v := by
  constructor
  · rintro ⟨W⟩
    have h := RA.map (Embedding.induce {x | x ∉ X}).toHom (D := (↑X : Set V))
      (a := ⟨c, hc⟩) (b := ⟨v, hv⟩) ⟨W, fun z _ => z.2⟩
    exact h
  · rintro ⟨p, hp⟩
    have hw : ∀ z ∈ p.support, z ∈ {x | x ∉ X} := fun z hz => by
      simpa using hp z hz
    exact ⟨p.induce {x | x ∉ X} hw⟩

theorem isComponentOf_iff (X : Finset V) (C : Set V) :
    OMA.S_mo_501609.IsComponentOf G X C ↔ ∃ c, c ∉ X ∧ C = comp G (↑X : Set V) c := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c, hc, ?_⟩
    ext v
    constructor
    · rintro ⟨hv, h⟩
      exact (reach_induce_iff X hc hv).1 h
    · intro h
      have hv : v ∉ X := by simpa using RA.right h
      exact ⟨hv, (reach_induce_iff X hc hv).2 h⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c, hc, ?_⟩
    ext v
    constructor
    · intro h
      have hv : v ∉ X := by simpa using RA.right h
      exact ⟨hv, (reach_induce_iff X hc hv).2 h⟩
    · rintro ⟨hv, h⟩
      exact (reach_induce_iff X hc hv).1 h

end Bridge

end MO501609

/-! Part 2: tree facts and tree decompositions. -/

namespace MO501609

open SimpleGraph

section TreeFacts

variable {I : Type*} {T : SimpleGraph I}

/-- A node with at most one neighbour. -/
def IsLeaf (T : SimpleGraph I) (t : I) : Prop := ∀ u u', T.Adj t u → T.Adj t u' → u = u'

/-- Nodes reachable from `u` without passing through `t`. -/
def Side (T : SimpleGraph I) (t u : I) : Set I := {s | RA T {t} u s}

/-- `t` lies on the path from `a` to `c`. -/
def OnPath (T : SimpleGraph I) (a c t : I) : Prop := ¬ RA T {t} a c

theorem exists_adj_of_mem_support {t : I} :
    ∀ {a c : I} (W : T.Walk a c), t ∈ W.support → t ≠ a → ∃ z ∈ W.support, T.Adj z t
  | _, _, .nil, h, hta => by simp at h; exact absurd h hta
  | a, _, .cons (v := a') hadj W', h, hta => by
    rw [Walk.support_cons, List.mem_cons] at h
    rcases h with h | h
    · exact absurd h hta
    · by_cases hta' : t = a'
      · subst hta'
        exact ⟨a, by simp, hadj⟩
      · obtain ⟨z, hz, hzt⟩ := exists_adj_of_mem_support W' h hta'
        exact ⟨z, by simp [hz], hzt⟩

theorem walk_support_conn [DecidableEq I] {a b : I} (p : T.Walk a b) :
    Conn T {z | z ∈ p.support} := by
  have hp : ∀ y ∈ p.support, y ∉ ({z | z ∈ p.support} : Set I)ᶜ := fun y hy => by simpa using hy
  intro x hx y hy
  exact (RA.of_mem_support p hp hx).symm.trans (RA.of_mem_support p hp hy)

theorem tree_walk_mem_edges (hT : T.IsAcyclic) {u t : I} (h : T.Adj u t) (p : T.Walk u t) :
    s(u, t) ∈ p.edges :=
  (isBridge_iff_forall_walk_mem_edges.1 (isAcyclic_iff_forall_adj_isBridge.1 hT h)) p

theorem side_disjoint (hT : T.IsAcyclic) {t u : I} (h : T.Adj t u) {s : I}
    (h1 : s ∈ Side T t u) (h2 : s ∈ Side T u t) : False := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  have he := tree_walk_mem_edges hT h.symm (p.append q.reverse)
  rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at he
  rcases he with he | he
  · exact hp t (p.snd_mem_support_of_mem_edges he) rfl
  · exact hq u (q.fst_mem_support_of_mem_edges he) rfl

theorem side_cover (hT : T.IsTree) {t u : I} (h : T.Adj t u) (s : I) :
    s ∈ Side T t u ∨ s ∈ Side T u t := by
  classical
  obtain ⟨W⟩ := hT.connected.preconnected s t
  let P := W.bypass
  have hP : P.IsPath := W.bypass_isPath
  by_cases hu : u ∈ P.support
  · left
    have hne : t ≠ u := h.ne
    have hnot := Walk.endpoint_notMem_support_takeUntil hP hu hne
    refine RA.symm ⟨P.takeUntil u hu, fun z hz hzt => ?_⟩
    rw [Set.mem_singleton_iff] at hzt
    subst hzt
    exact hnot hz
  · right
    refine RA.symm ⟨P, fun z hz hzu => ?_⟩
    rw [Set.mem_singleton_iff] at hzu
    subst hzu
    exact hu hz

theorem exists_side (hT : T.IsTree) {t s : I} (hst : s ≠ t) :
    ∃ u, T.Adj t u ∧ s ∈ Side T t u := by
  classical
  obtain ⟨W⟩ := hT.connected.preconnected t s
  have hP : W.bypass.IsPath := W.bypass_isPath
  generalize W.bypass = P at hP
  cases P with
  | nil => exact absurd rfl hst
  | cons hadj Q =>
    rw [Walk.cons_isPath_iff] at hP
    exact ⟨_, hadj, Q, fun z hz hzt => by
      rw [Set.mem_singleton_iff] at hzt
      subst hzt
      exact hP.2 hz⟩

theorem onPath_left {a c : I} : OnPath T a c a := fun h => h.left rfl

theorem onPath_right {a c : I} : OnPath T a c c := fun h => h.right rfl

theorem eq_of_onPath_self {a t : I} (h : OnPath T a a t) : t = a := by
  by_contra hne
  exact h (RA.refl (fun h' => hne (Set.mem_singleton_iff.1 h').symm))

theorem onPath_eq_support (hT : T.IsTree) [DecidableEq I] {a c : I} (P : T.Walk a c)
    (hP : P.IsPath) : {t | OnPath T a c t} = {t | t ∈ P.support} := by
  ext t
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    by_contra ht
    exact h ⟨P, fun z hz hzt => by
      rw [Set.mem_singleton_iff] at hzt
      subst hzt
      exact ht hz⟩
  · intro ht hRA
    obtain ⟨W, hW⟩ := hRA
    have huniq := (hT.isAcyclic.subsingleton_path a c).elim ⟨P, hP⟩ ⟨W.bypass, W.bypass_isPath⟩
    have hPW : P = W.bypass := congrArg Subtype.val huniq
    rw [hPW] at ht
    exact hW t (W.support_bypass_subset_support ht) rfl

theorem onPath_conn (hT : T.IsTree) (a c : I) : Conn T {t | OnPath T a c t} := by
  classical
  obtain ⟨W⟩ := hT.connected.preconnected a c
  rw [onPath_eq_support hT W.bypass W.bypass_isPath]
  exact walk_support_conn _

theorem onPath_leaf {a c t ut : I} (hleaf : IsLeaf T t) (hadj : T.Adj t ut) (hta : t ≠ a)
    (h : OnPath T a c t) : OnPath T a c ut := by
  rintro ⟨W, hW⟩
  have htW : t ∈ W.support := by
    by_contra htW
    exact h ⟨W, fun z hz hzt => by
      rw [Set.mem_singleton_iff] at hzt
      subst hzt
      exact htW hz⟩
  obtain ⟨z, hz, hzt⟩ := exists_adj_of_mem_support W htW hta
  have hzu : z = ut := hleaf z ut hzt.symm hadj
  subst hzu
  exact hW z hz rfl

/-- Removing a leaf whose neighbour stays keeps a connected node set connected. -/
theorem conn_diff_leaf {N : Set I} (hN : Conn T N) {x u : I} (hx : x ∈ N) (hleaf : IsLeaf T x)
    (hxu : T.Adj x u) (huN : u ∈ N) : Conn T (N \ {x}) := by
  intro a ha b hb
  let R : Set I := {z | RA T (N \ {x})ᶜ a z}
  let Z : Set I := R ∪ {z | z = x ∧ u ∈ R}
  have hux : u ≠ x := hxu.ne.symm
  have haR : a ∈ R := RA.refl (by simpa using ha)
  have hZ : ∀ z ∈ Z, ∀ w, T.Adj z w → w ∉ Nᶜ → w ∈ Z := by
    intro z hz w hzw hwN
    rw [Set.notMem_compl_iff] at hwN
    rcases hz with hz | ⟨rfl, huR⟩
    · by_cases hwx : w = x
      · subst hwx
        have hzu : z = u := hleaf z u hzw.symm hxu
        subst hzu
        exact Or.inr ⟨rfl, hz⟩
      · left
        have hwD : w ∉ (N \ {x})ᶜ := by simp [hwN, hwx]
        exact (show RA T (N \ {x})ᶜ a z from hz).trans (RA.adj (RA.right hz) hwD hzw)
    · have hwu : w = u := hleaf w u hzw hxu
      subst hwu
      exact Or.inl huR
  have hbZ : b ∈ Z := RA.closed hZ (Or.inl haR) (hN a ha.1 b hb.1)
  rcases hbZ with hbZ | ⟨rfl, _⟩
  · exact hbZ
  · exact absurd rfl hb.2

end TreeFacts

section TD

variable {V : Type*} {G : SimpleGraph V}

/-- A tree decomposition of `G`, on a finite tree with nodes in `Type`. -/
structure TD (G : SimpleGraph V) where
  I : Type
  [fI : Fintype I]
  T : SimpleGraph I
  tree : T.IsTree
  bag : I → Finset V
  cover : ∀ v, ∃ i, v ∈ bag i
  edge : ∀ v w, G.Adj v w → ∃ i, v ∈ bag i ∧ w ∈ bag i
  ri : ∀ v, Conn T {i | v ∈ bag i}

instance (D : TD G) : Fintype D.I := D.fI

/-- A walk of `G` that avoids the bag at `t` lifts to a walk of the tree avoiding `t`. -/
theorem TD.walk_lift (D : TD G) (t : D.I) :
    ∀ {a b : V} (γ : G.Walk a b), (∀ z ∈ γ.support, z ∉ D.bag t) →
      ∀ {i j : D.I}, a ∈ D.bag i → b ∈ D.bag j → RA D.T {t} i j
  | a, _, .nil, hγ, i, j, hi, hj => by
    have hat : a ∉ D.bag t := hγ a (by simp)
    refine (D.ri a i hi j hj).mono (fun s hs => ?_)
    rw [Set.mem_singleton_iff] at hs
    subst hs
    simpa using hat
  | a, _, .cons (v := a') hadj γ', hγ, i, j, hi, hj => by
    obtain ⟨m, ham, ha'm⟩ := D.edge a a' hadj
    have hat : a ∉ D.bag t := hγ a (by simp)
    have h1 : RA D.T {t} i m := (D.ri a i hi m ham).mono (fun s hs => by
      rw [Set.mem_singleton_iff] at hs
      subst hs
      simpa using hat)
    exact h1.trans (TD.walk_lift D t γ' (fun z hz => hγ z (by simp [hz])) ha'm hj)

/-- Vertices appearing in bags on the `u` side of the edge `tu`. -/
def TD.W (D : TD G) (t u : D.I) : Set V := {v | ∃ s ∈ Side D.T t u, v ∈ D.bag s}

theorem TD.W_inter (D : TD G) {t u : D.I} (h : D.T.Adj t u) {v : V} (h1 : v ∈ D.W t u)
    (h2 : v ∈ D.W u t) : v ∈ D.bag t ∧ v ∈ D.bag u := by
  obtain ⟨s1, hs1, hv1⟩ := h1
  obtain ⟨s2, hs2, hv2⟩ := h2
  constructor
  · by_contra hvt
    have h12 : RA D.T {t} s1 s2 := (D.ri v s1 hv1 s2 hv2).mono (fun s hs => by
      rw [Set.mem_singleton_iff] at hs
      subst hs
      simpa using hvt)
    exact side_disjoint D.tree.isAcyclic h ((show RA D.T {t} u s1 from hs1).trans h12) hs2
  · by_contra hvu
    have h21 : RA D.T {u} s2 s1 := (D.ri v s2 hv2 s1 hv1).mono (fun s hs => by
      rw [Set.mem_singleton_iff] at hs
      subst hs
      simpa using hvu)
    exact side_disjoint D.tree.isAcyclic h hs1 ((show RA D.T {u} t s2 from hs2).trans h21)

theorem TD.W_cover (D : TD G) {t u : D.I} (h : D.T.Adj t u) (v : V) :
    v ∈ D.W t u ∨ v ∈ D.W u t := by
  obtain ⟨s, hs⟩ := D.cover v
  rcases side_cover D.tree h s with h' | h'
  · exact Or.inl ⟨s, h', hs⟩
  · exact Or.inr ⟨s, h', hs⟩

theorem TD.W_adj (D : TD G) {t u : D.I} (h : D.T.Adj t u) {v w : V} (hvw : G.Adj v w)
    (hv : v ∈ D.W t u) (hv' : v ∉ D.W u t) : w ∈ D.W t u := by
  obtain ⟨s, hvs, hws⟩ := D.edge v w hvw
  rcases side_cover D.tree h s with h' | h'
  · exact ⟨s, h', hws⟩
  · exact absurd ⟨s, h', hvs⟩ hv'

/-- Edge separation: a connected set avoiding the adhesion `bag t ∩ bag u` stays on one side. -/
theorem TD.W_sep (D : TD G) {t u : D.I} (h : D.T.Adj t u) {U : Set V} (hU : Conn G U)
    (hUa : ∀ z ∈ U, z ∉ D.bag t ∨ z ∉ D.bag u) {a : V} (ha : a ∈ U) (haW : a ∈ D.W t u)
    (haW' : a ∉ D.W u t) : ∀ z ∈ U, z ∈ D.W t u ∧ z ∉ D.W u t := by
  have hsub := hU.subset_of_closed (Z := {z | z ∈ D.W t u ∧ z ∉ D.W u t}) ha ⟨haW, haW'⟩
    (fun z hz w hzw hwU => by
      have hw : w ∈ D.W t u := D.W_adj h hzw hz.1 hz.2
      refine ⟨hw, fun hw' => ?_⟩
      have := D.W_inter h hw hw'
      rcases hUa w hwU with h1 | h1
      · exact h1 this.1
      · exact h1 this.2)
  exact fun z hz => hsub hz

/-- Vertices of a flap occur only in the bag of its leaf. -/
theorem TD.flap_private (D : TD G) {x u : D.I} (hxu : D.T.Adj x u) (hleaf : IsLeaf D.T x)
    {v : V} (hvx : v ∈ D.bag x) (hvu : v ∉ D.bag u) {i : D.I} (hvi : v ∈ D.bag i) : i = x := by
  by_contra hix
  obtain ⟨W, hW⟩ := D.ri v i hvi x hvx
  obtain ⟨z, hz, hzx⟩ := exists_adj_of_mem_support W W.end_mem_support (Ne.symm hix)
  have hzu : z = u := hleaf z u hzx.symm hxu
  subst hzu
  have := hW z hz
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at this
  exact hvu this

/-- Neighbours of a flap lie in the bag of its leaf. -/
theorem TD.nbr_flap (D : TD G) {x u : D.I} (hxu : D.T.Adj x u) (hleaf : IsLeaf D.T x)
    {v w : V} (hw : w ∈ D.bag x) (hwu : w ∉ D.bag u) (hvw : G.Adj v w) : v ∈ D.bag x := by
  obtain ⟨m, hvm, hwm⟩ := D.edge v w hvw
  have hmx : m = x := D.flap_private hxu hleaf hw hwu hwm
  subst hmx
  exact hvm

end TD

end MO501609

/-! Part 3: a type 2 haven of order `k` forces a bag with at least `k` vertices. -/

namespace MO501609

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem haven2_comp {k : ℕ} {β : Finset V → Set V} (hβ : OMA.S_mo_501609.IsHaven2 G k β)
    {X : Finset V} (hX : X.card < k) : ∃ c, c ∉ X ∧ β X = comp G (↑X : Set V) c :=
  (isComponentOf_iff X (β X)).1 (hβ.1 X hX)

theorem exists_big_bag {k : ℕ} {β : Finset V → Set V} (hβ : OMA.S_mo_501609.IsHaven2 G k β)
    (D : TD G) : ∃ t, k ≤ (D.bag t).card := by
  classical
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  -- each node points to the side of the edge where its haven component lies
  have step1 : ∀ t, ∃ u, D.T.Adj t u ∧ ∀ z ∈ β (D.bag t), z ∈ D.W t u ∧ z ∉ D.W u t := by
    intro t
    obtain ⟨c, hc, hβc⟩ := haven2_comp hβ (hcon t)
    obtain ⟨s, hcs⟩ := D.cover c
    have hst : s ≠ t := by
      rintro rfl
      exact hc hcs
    obtain ⟨u, htu, hsu⟩ := exists_side D.tree hst
    have hcW : c ∈ D.W t u := ⟨s, hsu, hcs⟩
    have hcW' : c ∉ D.W u t := fun h => hc (D.W_inter htu hcW h).1
    refine ⟨u, htu, ?_⟩
    rw [hβc]
    exact D.W_sep htu (comp_conn _ c)
      (fun z hz => Or.inl (by simpa using not_mem_of_mem_comp hz))
      (mem_comp_self (by simpa using hc)) hcW hcW'
  choose f hf using step1
  have step2 : ∀ t, f (f t) ≠ t := by
    intro t hft
    set u := f t with hu
    have htu : D.T.Adj t u := (hf t).1
    have h1 := (hf t).2
    have h2 := (hf u).2
    rw [hft] at h2
    have hJ : (D.bag t ∩ D.bag u).card < k :=
      lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left) (hcon t)
    have hsub1 : β (D.bag t) ⊆ β (D.bag t ∩ D.bag u) :=
      hβ.2 _ _ Finset.inter_subset_left (hcon t)
    have hsub2 : β (D.bag u) ⊆ β (D.bag t ∩ D.bag u) :=
      hβ.2 _ _ Finset.inter_subset_right (hcon u)
    obtain ⟨c, hc, hβc⟩ := haven2_comp hβ hJ
    obtain ⟨a, ha, hβa⟩ := haven2_comp hβ (hcon t)
    obtain ⟨b, hb, hβb⟩ := haven2_comp hβ (hcon u)
    have haJ : a ∈ β (D.bag t ∩ D.bag u) :=
      hsub1 (by rw [hβa]; exact mem_comp_self (by simpa using ha))
    have hbJ : b ∈ β (D.bag t ∩ D.bag u) :=
      hsub2 (by rw [hβb]; exact mem_comp_self (by simpa using hb))
    have haW := h1 a (by rw [hβa]; exact mem_comp_self (by simpa using ha))
    have hbW := h2 b (by rw [hβb]; exact mem_comp_self (by simpa using hb))
    rw [hβc] at haJ hbJ
    have hsep := D.W_sep htu (comp_conn _ c)
      (fun z hz => by
        have := not_mem_of_mem_comp hz
        simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, not_and_or] at this
        exact this)
      haJ haW.1 haW.2
    exact (hsep b hbJ).2 hbW.1
  -- pigeonhole on the edges of the tree
  have hcard : D.T.edgeFinset.card < (Finset.univ : Finset D.I).card := by
    have := D.tree.card_edgeFinset
    rw [Finset.card_univ]
    omega
  have hmaps : Set.MapsTo (fun t => s(t, f t)) ↑(Finset.univ : Finset D.I)
      ↑D.T.edgeFinset := by
    intro t _
    simp only [Finset.mem_coe, mem_edgeFinset, mem_edgeSet]
    exact (hf t).1
  obtain ⟨t, _, t', _, htt', heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact htt' h1
  · apply step2 t
    rw [h2, ← h1]

end MO501609

/-! Part 4: partial decompositions, flaps, separators and the re-bagging lemma. -/

namespace MO501609

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A partial (<k)-decomposition: non-leaf bags are small, and some bag is small. -/
def TD.IsP (D : TD G) (k : ℕ) : Prop :=
  (∀ t, ¬ IsLeaf D.T t → (D.bag t).card < k) ∧ ∃ t, (D.bag t).card < k

/-- `t` is a big leaf with neighbour `u`. -/
def TD.IsFlapAt (D : TD G) (k : ℕ) (t u : D.I) : Prop :=
  D.T.Adj t u ∧ IsLeaf D.T t ∧ k ≤ (D.bag t).card

/-- `F` is a flap of `D`. -/
def TD.Flap (D : TD G) (k : ℕ) (F : Finset V) : Prop :=
  ∃ t u, D.IsFlapAt k t u ∧ F = D.bag t \ D.bag u

/-- The neighbour of a big leaf of a partial decomposition has a small bag. -/
theorem TD.nbr_small (D : TD G) {k : ℕ} (hD : D.IsP k) {x u : D.I} (hf : D.IsFlapAt k x u) :
    (D.bag u).card < k := by
  by_cases hu : IsLeaf D.T u
  · obtain ⟨t', ht'⟩ := hD.2
    have ht'x : t' ≠ x := by
      rintro rfl
      exact absurd hf.2.2 (not_le.2 ht')
    obtain ⟨u', hxu', hside⟩ := exists_side D.tree ht'x
    have hu'u : u' = u := hf.2.1 u' u hxu' hf.1
    subst hu'u
    by_cases ht'u : t' = u'
    · subst ht'u
      exact ht'
    · exfalso
      obtain ⟨W, hW⟩ := hside
      obtain ⟨z, hz, hzu⟩ := exists_adj_of_mem_support W.reverse (by simp) (Ne.symm ht'u)
      have hzx : z = x := hu z x hzu.symm hf.1.symm
      subst hzx
      exact hW z (by simpa using hz) rfl
  · exact hD.1 u hu

/-- Every partial decomposition of a graph with a type 2 haven of order `k` has a flap. -/
theorem TD.has_flap {k : ℕ} {β : Finset V → Set V} (hβ : OMA.S_mo_501609.IsHaven2 G k β)
    (D : TD G) (hD : D.IsP k) : ∃ t u, D.IsFlapAt k t u := by
  obtain ⟨t, ht⟩ := exists_big_bag hβ D
  have hleaf : IsLeaf D.T t := by
    by_contra h
    exact absurd ht (not_le.2 (hD.1 t h))
  obtain ⟨t', ht'⟩ := hD.2
  have hne : t' ≠ t := by
    rintro rfl
    exact absurd ht (not_le.2 ht')
  obtain ⟨u, htu, _⟩ := exists_side D.tree hne
  exact ⟨t, u, htu, hleaf, ht⟩

/-- `S` separates `P` from `Q`. -/
def Sep (G : SimpleGraph V) (P Q S : Finset V) : Prop :=
  ∀ p ∈ P, ∀ q ∈ Q, p ∉ S → q ∉ S → ¬ RA G (↑S : Set V) p q

theorem Sep.symm {P Q S : Finset V} (h : Sep G P Q S) : Sep G Q P S :=
  fun q hq p hp hqS hpS hr => h p hp q hq hpS hqS hr.symm

/-- The re-bagging lemma (Mazoit's Claim 1). -/
theorem rebag (D : TD G) {x u : D.I} (hxu : D.T.Adj x u) (hxl : IsLeaf D.T x)
    (P Q S A : Finset V) (hSA : S ⊆ A) (hPA : P ⊆ A) (hPx : P ⊆ D.bag x)
    (hXP : ∀ w ∈ D.bag x, w ∉ D.bag u → w ∈ P)
    (hNP : ∀ v w, G.Adj v w → w ∈ D.bag x → w ∉ D.bag u → v ∈ P)
    (hQ : ∀ q ∈ Q, q ∈ A → q ∈ S)
    (hcl : ∀ v ∈ A, v ∉ S → ∀ w, G.Adj v w → w ∈ A)
    (hmin : ∀ S' : Finset V, Sep G P Q S' → S.card ≤ S'.card) :
    ∃ nb : D.I → Finset V,
      (∀ t, ∀ v ∈ nb t, v ∉ A ∨ v ∈ S) ∧
      nb x = S ∧
      (∀ v, (v ∉ A ∨ v ∈ S) → ∃ t, v ∈ nb t) ∧
      (∀ v w, (v ∉ A ∨ v ∈ S) → (w ∉ A ∨ w ∈ S) → G.Adj v w → ∃ t, v ∈ nb t ∧ w ∈ nb t) ∧
      (∀ v, Conn D.T {t | v ∈ nb t}) ∧
      (∀ t, t ≠ x → (nb t).card ≤ (D.bag t).card) ∧
      (∀ t ut, t ≠ x → ut ≠ x → IsLeaf D.T t → D.T.Adj t ut →
        nb t \ nb ut ⊆ D.bag t \ D.bag ut) := by
  classical
  -- a node containing each vertex, chosen to be `x` when possible
  let ts : V → D.I := fun s => if s ∈ D.bag x then x else (D.cover s).choose
  have hts1 : ∀ s, s ∈ D.bag (ts s) := by
    intro s
    by_cases h : s ∈ D.bag x
    · simp only [ts, if_pos h]; exact h
    · simp only [ts, if_neg h]; exact (D.cover s).choose_spec
  have hts2 : ∀ s, s ∈ D.bag x → ts s = x := fun s h => by simp only [ts, if_pos h]
  let nb : D.I → Finset V := fun t => if t = x then S else
    (D.bag t).filter (fun v => v ∉ A ∨ v ∈ S) ∪ S.filter (fun s => OnPath D.T x (ts s) t)
  have mem_nb : ∀ t, t ≠ x → ∀ v, v ∈ nb t ↔
      (v ∈ D.bag t ∧ (v ∉ A ∨ v ∈ S)) ∨ (v ∈ S ∧ OnPath D.T x (ts v) t) := by
    intro t ht v
    simp only [nb, if_neg ht, Finset.mem_union, Finset.mem_filter]
  have mem_nbx : ∀ v, v ∈ nb x ↔ v ∈ S := by
    intro v
    simp only [nb, if_pos rfl]
  have hux : u ≠ x := hxu.ne.symm
  -- vertices outside `A` that lie in `bag x` lie in `bag u`
  have hxu_bag : ∀ v, v ∉ A → v ∈ D.bag x → v ∈ D.bag u := by
    intro v hvA hvx
    by_contra hvu
    exact hvA (hPA (hXP v hvx hvu))
  refine ⟨nb, ?R1, ?R2, ?R3, ?R4, ?R5, ?R6, ?R8⟩
  case R1 =>
    intro t v hv
    by_cases ht : t = x
    · subst ht
      exact Or.inr ((mem_nbx v).1 hv)
    · rcases (mem_nb t ht v).1 hv with h | h
      · exact h.2
      · exact Or.inr h.1
  case R2 =>
    simp only [nb, if_pos rfl]
  case R3 =>
    intro v hv
    by_cases hvS : v ∈ S
    · exact ⟨x, (mem_nbx v).2 hvS⟩
    · have hvA : v ∉ A := by
        rcases hv with h | h
        · exact h
        · exact absurd h hvS
      obtain ⟨s, hs⟩ := D.cover v
      by_cases hsx : s = x
      · subst hsx
        exact ⟨u, (mem_nb u hux v).2 (Or.inl ⟨hxu_bag v hvA hs, hv⟩)⟩
      · exact ⟨s, (mem_nb s hsx v).2 (Or.inl ⟨hs, hv⟩)⟩
  case R4 =>
    intro v w hv hw hvw
    obtain ⟨m, hvm, hwm⟩ := D.edge v w hvw
    by_cases hmx : m = x
    · subst hmx
      by_cases hvS : v ∈ S
      · by_cases hwS : w ∈ S
        · exact ⟨m, (mem_nbx v).2 hvS, (mem_nbx w).2 hwS⟩
        · have hwA : w ∉ A := by
            rcases hw with h | h
            · exact h
            · exact absurd h hwS
          have hwu : w ∈ D.bag u := hxu_bag w hwA hwm
          have hvu : v ∈ D.bag u := by
            by_contra hvu
            exact hwA (hPA (hNP w v hvw.symm hvm hvu))
          exact ⟨u, (mem_nb u hux v).2 (Or.inl ⟨hvu, hv⟩),
            (mem_nb u hux w).2 (Or.inl ⟨hwu, hw⟩)⟩
      · have hvA : v ∉ A := by
          rcases hv with h | h
          · exact h
          · exact absurd h hvS
        have hvu : v ∈ D.bag u := hxu_bag v hvA hvm
        have hwu : w ∈ D.bag u := by
          by_contra hwu
          exact hvA (hPA (hNP v w hvw hwm hwu))
        exact ⟨u, (mem_nb u hux v).2 (Or.inl ⟨hvu, hv⟩),
          (mem_nb u hux w).2 (Or.inl ⟨hwu, hw⟩)⟩
    · exact ⟨m, (mem_nb m hmx v).2 (Or.inl ⟨hvm, hv⟩), (mem_nb m hmx w).2 (Or.inl ⟨hwm, hw⟩)⟩
  case R5 =>
    intro v
    by_cases hvS : v ∈ S
    · have hset : {t | v ∈ nb t} = {t | v ∈ D.bag t} ∪ {t | OnPath D.T x (ts v) t} := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_union]
        by_cases ht : t = x
        · subst ht
          simp only [mem_nbx, hvS, true_iff]
          exact Or.inr onPath_left
        · rw [mem_nb t ht v]
          constructor
          · rintro (h | h)
            · exact Or.inl h.1
            · exact Or.inr h.2
          · rintro (h | h)
            · exact Or.inl ⟨h, Or.inr hvS⟩
            · exact Or.inr ⟨hvS, h⟩
      rw [hset]
      exact Conn.union (D.ri v) (onPath_conn D.tree x (ts v)) (hts1 v) onPath_right (Or.inl rfl)
    · by_cases hvA : v ∈ A
      · have hset : {t | v ∈ nb t} = ∅ := by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hv
          by_cases ht : t = x
          · subst ht
            exact hvS ((mem_nbx v).1 hv)
          · rcases (mem_nb t ht v).1 hv with h | h
            · rcases h.2 with h' | h'
              · exact h' hvA
              · exact hvS h'
            · exact hvS h.1
        rw [hset]
        exact conn_empty
      · have hset : {t | v ∈ nb t} = {t | v ∈ D.bag t} \ {x} := by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
          by_cases ht : t = x
          · subst ht
            simp only [mem_nbx, hvS, not_true_eq_false, and_false]
          · rw [mem_nb t ht v]
            simp only [ht, not_false_eq_true, and_true, hvS, false_and, or_false]
            exact ⟨fun h => h.1, fun h => ⟨h, by tauto⟩⟩
        rw [hset]
        by_cases hvx : v ∈ D.bag x
        · exact conn_diff_leaf (D.ri v) hvx hxl hxu (hxu_bag v hvA hvx)
        · have : {t | v ∈ D.bag t} \ {x} = {t | v ∈ D.bag t} := by
            ext t
            simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, and_iff_left_iff_imp]
            rintro h rfl
            exact hvx h
          rw [this]
          exact D.ri v
  case R6 =>
    intro t ht
    -- the vertices of `S` added at `t`, minus those already in `bag t`
    set Z : Finset V := S.filter (fun s => OnPath D.T x (ts s) t ∧ s ∉ D.bag t) with hZdef
    set K : Finset V := (D.bag t).filter (fun v => v ∈ A ∧ v ∉ S) with hKdef
    have hnb_sub : nb t ⊆ (D.bag t).filter (fun v => v ∉ A ∨ v ∈ S) ∪ Z := by
      intro v hv
      rw [mem_nb t ht v] at hv
      rw [Finset.mem_union, Finset.mem_filter, hZdef, Finset.mem_filter]
      rcases hv with h | h
      · exact Or.inl h
      · by_cases hvt : v ∈ D.bag t
        · exact Or.inl ⟨hvt, Or.inr h.1⟩
        · exact Or.inr ⟨h.1, h.2, hvt⟩
    have hZS : Z ⊆ S := Finset.filter_subset _ _
    -- the key claim: `Z` is no bigger than `K`, by minimality of `S`
    have hsep : Sep G P Q ((S \ Z) ∪ K) := by
      intro p hp q hq hpS' hqS' hRA
      set S' : Finset V := (S \ Z) ∪ K with hS'def
      have hpx : p ∈ D.bag x := hPx hp
      have hpS : p ∉ S := by
        intro hpS
        have hpZ : p ∈ Z := by
          by_contra hpZ
          exact hpS' (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hpS, hpZ⟩))
        rw [hZdef, Finset.mem_filter, hts2 p hpx] at hpZ
        exact ht (eq_of_onPath_self hpZ.2.1)
      have hpA : p ∈ A := hPA hp
      let R : Set V := {z | RA G ((↑S : Set V) ∪ ↑S') p z}
      have hR_A : ∀ z ∈ R, z ∈ A ∧ z ∉ S := by
        intro z hz
        have hz' : RA G (↑S : Set V) p z := RA.mono Set.subset_union_left hz
        exact RA.closed (Z := {z | z ∈ A ∧ z ∉ S})
          (fun z hz w hzw hwS => ⟨hcl z hz.1 hz.2 w hzw, by simpa using hwS⟩) ⟨hpA, hpS⟩ hz'
      have hR_t : ∀ z ∈ R, z ∉ D.bag t := by
        intro z hz hzt
        have hzR := hR_A z hz
        have hzS' : z ∉ S' := by
          have := RA.right (show RA G ((↑S : Set V) ∪ ↑S') p z from hz)
          simp only [Set.mem_union, Finset.mem_coe, not_or] at this
          exact this.2
        exact hzS' (Finset.mem_union_right _ (by rw [hKdef, Finset.mem_filter]; exact ⟨hzt, hzR⟩))
      have hnoadj : ∀ r ∈ R, ∀ s ∈ Z, ¬ G.Adj r s := by
        intro r hr s hs hrs
        obtain ⟨γ, hγ⟩ := (show RA G ((↑S : Set V) ∪ ↑S') p r from hr)
        have hsZ := hs
        rw [hZdef, Finset.mem_filter] at hsZ
        apply hsZ.2.1
        refine D.walk_lift t (γ.concat hrs) (fun z hz => ?_) hpx (hts1 s)
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hR_t z (RA.of_mem_support γ hγ hz)
        · exact hsZ.2.2
      have hRcl : ∀ z ∈ R, ∀ w, G.Adj z w → w ∉ (↑S' : Set V) → w ∈ R := by
        intro z hz w hzw hwS'
        by_cases hwS : w ∈ S
        · exfalso
          have hwZ : w ∈ Z := by
            by_contra hwZ
            exact hwS' (by simp [hS'def, hwS, hwZ])
          exact hnoadj z hz w hwZ hzw
        · have hw : w ∉ ((↑S : Set V) ∪ ↑S') := by simp [hwS, show w ∉ S' by simpa using hwS']
          exact (show RA G ((↑S : Set V) ∪ ↑S') p z from hz).trans
            (RA.adj (RA.right hz) hw hzw)
      have hpR : p ∈ R := RA.refl (by simp [hpS, hpS'])
      have hqR : q ∈ R := RA.closed hRcl hpR hRA
      have := hR_A q hqR
      exact this.2 (hQ q hq this.1)
    have hcardS := hmin _ hsep
    have hc1 : ((S \ Z) ∪ K).card ≤ (S \ Z).card + K.card := Finset.card_union_le _ _
    have hc2 : (S \ Z).card = S.card - Z.card := Finset.card_sdiff_of_subset hZS
    have hc3 : Z.card ≤ S.card := Finset.card_le_card hZS
    have hc4 : ((D.bag t).filter (fun v => v ∉ A ∨ v ∈ S)).card + K.card = (D.bag t).card := by
      rw [hKdef]
      have := Finset.card_filter_add_card_filter_not
        (s := D.bag t) (fun v => v ∉ A ∨ v ∈ S)
      convert this using 3
      ext v
      simp only [Finset.mem_filter, not_or, not_not]
    have hc5 := Finset.card_le_card hnb_sub
    have hc6 := Finset.card_union_le ((D.bag t).filter (fun v => v ∉ A ∨ v ∈ S)) Z
    omega
  case R8 =>
    intro t ut ht hut htl htut v hv
    rw [Finset.mem_sdiff] at hv ⊢
    obtain ⟨hv1, hv2⟩ := hv
    rcases (mem_nb t ht v).1 hv1 with h | h
    · refine ⟨h.1, fun hvut => hv2 ?_⟩
      exact (mem_nb ut hut v).2 (Or.inl ⟨hvut, h.2⟩)
    · exfalso
      apply hv2
      exact (mem_nb ut hut v).2 (Or.inr ⟨h.1, onPath_leaf htl htut ht h.2⟩)

end MO501609

/-! Part 5: joining two trees by an edge, gluing decompositions, star decompositions. -/

namespace MO501609

open SimpleGraph

section SumTree

variable {I1 I2 : Type*} {T1 : SimpleGraph I1} {T2 : SimpleGraph I2}

theorem reach_sum_inl {K : SimpleGraph (I1 ⊕ I2)} {H : SimpleGraph I1}
    (hK : ∀ c w, K.Adj (Sum.inl c) w → ∃ d, w = Sum.inl d ∧ H.Adj c d) {a b : I1}
    (h : K.Reachable (Sum.inl a) (Sum.inl b)) : H.Reachable a b := by
  obtain ⟨p⟩ := h
  let Z : Set (I1 ⊕ I2) := {z | ∃ c, z = Sum.inl c ∧ H.Reachable a c}
  have hZ : ∀ z ∈ Z, ∀ w, K.Adj z w → w ∉ (∅ : Set (I1 ⊕ I2)) → w ∈ Z := by
    rintro z ⟨c, rfl, hc⟩ w hw _
    obtain ⟨d, rfl, hcd⟩ := hK c w hw
    exact ⟨d, rfl, hc.trans hcd.reachable⟩
  obtain ⟨c, hc, hac⟩ := RA.closed hZ ⟨a, rfl, Reachable.refl a⟩ ⟨p, fun z _ hz => hz⟩
  obtain rfl := Sum.inl_injective hc
  exact hac

theorem reach_sum_inr {K : SimpleGraph (I1 ⊕ I2)} {H : SimpleGraph I2}
    (hK : ∀ c w, K.Adj (Sum.inr c) w → ∃ d, w = Sum.inr d ∧ H.Adj c d) {a b : I2}
    (h : K.Reachable (Sum.inr a) (Sum.inr b)) : H.Reachable a b := by
  obtain ⟨p⟩ := h
  let Z : Set (I1 ⊕ I2) := {z | ∃ c, z = Sum.inr c ∧ H.Reachable a c}
  have hZ : ∀ z ∈ Z, ∀ w, K.Adj z w → w ∉ (∅ : Set (I1 ⊕ I2)) → w ∈ Z := by
    rintro z ⟨c, rfl, hc⟩ w hw _
    obtain ⟨d, rfl, hcd⟩ := hK c w hw
    exact ⟨d, rfl, hc.trans hcd.reachable⟩
  obtain ⟨c, hc, hac⟩ := RA.closed hZ ⟨a, rfl, Reachable.refl a⟩ ⟨p, fun z _ hz => hz⟩
  obtain rfl := Sum.inr_injective hc
  exact hac

theorem sum_isAcyclic (h1 : T1.IsAcyclic) (h2 : T2.IsAcyclic) : (T1 ⊕g T2).IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  rintro (a | a) (b | b) hab
  · have hab' : T1.Adj a b := by simpa using hab
    have hbr := isAcyclic_iff_forall_adj_isBridge.1 h1 hab'
    rw [isBridge_iff] at hbr ⊢
    intro hr
    apply hbr
    refine reach_sum_inl (fun c w hcw => ?_) hr
    rw [deleteEdges_adj] at hcw
    rcases w with d | d
    · refine ⟨d, rfl, ?_⟩
      rw [deleteEdges_adj]
      refine ⟨by simpa using hcw.1, fun hmem => hcw.2 ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem ⊢
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd hcw.1 (by simp)
  · exact absurd hab (by simp)
  · exact absurd hab (by simp)
  · have hab' : T2.Adj a b := by simpa using hab
    have hbr := isAcyclic_iff_forall_adj_isBridge.1 h2 hab'
    rw [isBridge_iff] at hbr ⊢
    intro hr
    apply hbr
    refine reach_sum_inr (fun c w hcw => ?_) hr
    rw [deleteEdges_adj] at hcw
    rcases w with d | d
    · exact absurd hcw.1 (by simp)
    · refine ⟨d, rfl, ?_⟩
      rw [deleteEdges_adj]
      refine ⟨by simpa using hcw.1, fun hmem => hcw.2 ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem ⊢
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩

/-- Two trees joined by the edge `x y`. -/
def glueT (T1 : SimpleGraph I1) (T2 : SimpleGraph I2) (x : I1) (y : I2) :
    SimpleGraph (I1 ⊕ I2) :=
  (T1 ⊕g T2) ⊔ edge (Sum.inl x) (Sum.inr y)

theorem glueT_isTree (h1 : T1.IsTree) (h2 : T2.IsTree) (x : I1) (y : I2) :
    (glueT T1 T2 x y).IsTree :=
  ⟨h1.connected.sum_sup_edge h2.connected,
    (sum_isAcyclic h1.isAcyclic h2.isAcyclic).sup_edge_of_not_reachable
      (not_reachable_sum_inl_inr x y)⟩

theorem glueT_adj_inl {x : I1} {y : I2} {a b : I1} :
    (glueT T1 T2 x y).Adj (Sum.inl a) (Sum.inl b) ↔ T1.Adj a b := by
  simp [glueT, edge_adj]

theorem glueT_adj_inr {x : I1} {y : I2} {a b : I2} :
    (glueT T1 T2 x y).Adj (Sum.inr a) (Sum.inr b) ↔ T2.Adj a b := by
  simp [glueT, edge_adj]

theorem glueT_adj_inl_inr {x : I1} {y : I2} {a : I1} {b : I2} :
    (glueT T1 T2 x y).Adj (Sum.inl a) (Sum.inr b) ↔ a = x ∧ b = y := by
  simp [glueT, edge_adj]

theorem glueT_adj_inr_inl {x : I1} {y : I2} {a : I2} {b : I1} :
    (glueT T1 T2 x y).Adj (Sum.inr a) (Sum.inl b) ↔ a = y ∧ b = x := by
  simp [glueT, edge_adj]

/-- The left inclusion as a graph homomorphism. -/
def glueInl (T1 : SimpleGraph I1) (T2 : SimpleGraph I2) (x : I1) (y : I2) :
    T1 →g glueT T1 T2 x y where
  toFun := Sum.inl
  map_rel' h := glueT_adj_inl.2 h

/-- The right inclusion as a graph homomorphism. -/
def glueInr (T1 : SimpleGraph I1) (T2 : SimpleGraph I2) (x : I1) (y : I2) :
    T2 →g glueT T1 T2 x y where
  toFun := Sum.inr
  map_rel' h := glueT_adj_inr.2 h

theorem conn_inl {x : I1} {y : I2} {N : Set I1} (h : Conn T1 N) :
    Conn (glueT T1 T2 x y) (Sum.inl '' N) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  have h' : RA T1 (glueInl T1 T2 x y ⁻¹' (Sum.inl '' N)ᶜ) a b :=
    (h a ha b hb).mono (fun z hz hzN => hz ⟨z, hzN, rfl⟩)
  exact RA.map (glueInl T1 T2 x y) h'

theorem conn_inr {x : I1} {y : I2} {N : Set I2} (h : Conn T2 N) :
    Conn (glueT T1 T2 x y) (Sum.inr '' N) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  have h' : RA T2 (glueInr T1 T2 x y ⁻¹' (Sum.inr '' N)ᶜ) a b :=
    (h a ha b hb).mono (fun z hz hzN => hz ⟨z, hzN, rfl⟩)
  exact RA.map (glueInr T1 T2 x y) h'

end SumTree

section Glue

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A tree decomposition of the subgraph induced on `L`. -/
structure STD (G : SimpleGraph V) (L : Finset V) where
  I : Type
  [fI : Fintype I]
  T : SimpleGraph I
  tree : T.IsTree
  bag : I → Finset V
  sub : ∀ i, ∀ v ∈ bag i, v ∈ L
  cover : ∀ v ∈ L, ∃ i, v ∈ bag i
  edge : ∀ v w, v ∈ L → w ∈ L → G.Adj v w → ∃ i, v ∈ bag i ∧ w ∈ bag i
  ri : ∀ v, Conn T {i | v ∈ bag i}

instance {L : Finset V} (E : STD G L) : Fintype E.I := E.fI

/-- Gluing decompositions of the two sides of a separation along a common bag `S`. -/
def glueTD {L R : Finset V} (E1 : STD G L) (E2 : STD G R) (x : E1.I) (y : E2.I)
    (S : Finset V) (hx : E1.bag x = S) (hy : E2.bag y = S) (hLR : ∀ v, v ∈ L ∨ v ∈ R)
    (hS : ∀ v, v ∈ L → v ∈ R → v ∈ S) (hSL : ∀ v ∈ S, v ∈ L) (hSR : ∀ v ∈ S, v ∈ R)
    (hedge : ∀ v w, G.Adj v w → v ∈ L → w ∈ R → v ∈ S ∨ w ∈ S) : TD G where
  I := E1.I ⊕ E2.I
  T := glueT E1.T E2.T x y
  tree := glueT_isTree E1.tree E2.tree x y
  bag := Sum.elim E1.bag E2.bag
  cover v := by
    rcases hLR v with h | h
    · obtain ⟨i, hi⟩ := E1.cover v h
      exact ⟨Sum.inl i, hi⟩
    · obtain ⟨i, hi⟩ := E2.cover v h
      exact ⟨Sum.inr i, hi⟩
  edge v w hvw := by
    by_cases hvL : v ∈ L
    · by_cases hwL : w ∈ L
      · obtain ⟨i, hi⟩ := E1.edge v w hvL hwL hvw
        exact ⟨Sum.inl i, hi⟩
      · have hwR : w ∈ R := (hLR w).resolve_left hwL
        have hvS : v ∈ S := (hedge v w hvw hvL hwR).resolve_right (fun h => hwL (hSL w h))
        obtain ⟨i, hi⟩ := E2.edge v w (hSR v hvS) hwR hvw
        exact ⟨Sum.inr i, hi⟩
    · have hvR : v ∈ R := (hLR v).resolve_left hvL
      by_cases hwL : w ∈ L
      · have hwS : w ∈ S := (hedge w v hvw.symm hwL hvR).resolve_right (fun h => hvL (hSL v h))
        obtain ⟨i, hi⟩ := E2.edge v w hvR (hSR w hwS) hvw
        exact ⟨Sum.inr i, hi⟩
      · obtain ⟨i, hi⟩ := E2.edge v w hvR ((hLR w).resolve_left hwL) hvw
        exact ⟨Sum.inr i, hi⟩
  ri v := by
    have hset : {i | v ∈ Sum.elim E1.bag E2.bag i} =
        Sum.inl '' {i | v ∈ E1.bag i} ∪ Sum.inr '' {i | v ∈ E2.bag i} := by
      ext i
      rcases i with i | i <;> simp
    rw [hset]
    by_cases hvS : v ∈ S
    · refine Conn.union (conn_inl (E1.ri v)) (conn_inr (E2.ri v)) (a := Sum.inl x)
        (b := Sum.inr y) ⟨x, by rw [Set.mem_setOf_eq, hx]; exact hvS, rfl⟩
        ⟨y, by rw [Set.mem_setOf_eq, hy]; exact hvS, rfl⟩ (Or.inr ?_)
      exact glueT_adj_inl_inr.2 ⟨rfl, rfl⟩
    · by_cases hvL : v ∈ L
      · have hvR : v ∉ R := fun h => hvS (hS v hvL h)
        have h2 : {i | v ∈ E2.bag i} = ∅ := by
          ext i
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hvR (E2.sub i v h)
        rw [h2, Set.image_empty, Set.union_empty]
        exact conn_inl (E1.ri v)
      · have h1 : {i | v ∈ E1.bag i} = ∅ := by
          ext i
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hvL (E1.sub i v h)
        rw [h1, Set.image_empty, Set.empty_union]
        exact conn_inr (E2.ri v)

end Glue

section Star

variable {α : Type*}

/-- Adjacency of the star with centre `none`. -/
def starAdj : Option α → Option α → Prop
  | none, some _ => True
  | some _, none => True
  | _, _ => False

/-- The star with centre `none` and leaves `some a`. -/
def starG (α : Type*) : SimpleGraph (Option α) where
  Adj := starAdj
  symm := ⟨fun a b h => by cases a <;> cases b <;> simp_all [starAdj]⟩
  loopless := ⟨fun a h => by cases a <;> simp_all [starAdj]⟩

theorem starG_adj_some {a : α} {w : Option α} : (starG α).Adj (some a) w ↔ w = none := by
  cases w <;> simp [starG, starAdj]

theorem starG_adj_none_some {a : α} : (starG α).Adj none (some a) := by
  simp [starG, starAdj]

theorem starG_walk_some {c : α} :
    ∀ {w : Option α} (p : (starG α).Walk (some c) w), w ≠ some c → s(some c, none) ∈ p.edges
  | _, .nil, h => absurd rfl h
  | _, .cons hadj q, _ => by
    have := starG_adj_some.1 hadj
    subst this
    simp

theorem starG_isTree (α : Type*) : (starG α).IsTree := by
  refine ⟨⟨fun a b => ?_⟩, ?_⟩
  · have hnone : ∀ c : Option α, (starG α).Reachable none c := by
      intro c
      cases c with
      | none => exact Reachable.refl _
      | some c => exact starG_adj_none_some.reachable
    exact (hnone a).symm.trans (hnone b)
  · rw [isAcyclic_iff_forall_adj_isBridge]
    intro a b hab
    rw [isBridge_iff_forall_walk_mem_edges]
    intro p
    cases a with
    | none =>
      cases b with
      | none => exact absurd rfl hab.ne
      | some c =>
        have := starG_walk_some p.reverse (by simp)
        rw [Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap] at this
        exact this
    | some c =>
      have hb : b = none := starG_adj_some.1 hab
      subst hb
      exact starG_walk_some p (by simp)

end Star

section StarTD

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

open Classical in
/-- The component of `v` in `G - S`, as a finset. -/
noncomputable def compF (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V :=
  Finset.univ.filter (fun w => RA G (↑S : Set V) v w)

theorem mem_compF {S : Finset V} {v w : V} : w ∈ compF G S v ↔ RA G (↑S : Set V) v w := by
  simp [compF]

theorem coe_compF (S : Finset V) (v : V) : (↑(compF G S v) : Set V) = comp G (↑S : Set V) v := by
  ext w
  simp [mem_compF, mem_comp]

theorem compF_eq {S : Finset V} {a b : V} (h : RA G (↑S : Set V) a b) :
    compF G S a = compF G S b := by
  ext w
  rw [mem_compF, mem_compF]
  exact ⟨fun hw => h.symm.trans hw, fun hw => h.trans hw⟩

/-- The components of `G - S`. -/
noncomputable def comps (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) :=
  (Finset.univ.filter (fun v => v ∉ S)).image (compF G S)

/-- Bags of the star decomposition. -/
def starBag (S : Finset V) : Option (Finset V) → Finset V
  | none => S
  | some C => C ∪ S

theorem conn_univ {I : Type*} {T : SimpleGraph I} (hT : T.Preconnected) :
    Conn T (Set.univ : Set I) := by
  intro a _ b _
  obtain ⟨p⟩ := hT a b
  exact ⟨p, fun z _ hz => hz (Set.mem_univ z)⟩

/-- The star decomposition at `S`: centre `S`, one leaf `C ∪ S` per component `C` of `G - S`. -/
noncomputable def starTD (G : SimpleGraph V) (S : Finset V) : TD G where
  I := Option {C : Finset V // C ∈ comps G S}
  T := starG _
  tree := starG_isTree _
  bag i := starBag S (i.map Subtype.val)
  cover v := by
    by_cases hv : v ∈ S
    · exact ⟨none, hv⟩
    · refine ⟨some ⟨compF G S v, Finset.mem_image_of_mem _ (by simp [hv])⟩, ?_⟩
      simp only [Option.map_some, starBag, Finset.mem_union]
      exact Or.inl (mem_compF.2 (RA.refl (by simpa using hv)))
  edge v w hvw := by
    by_cases hv : v ∈ S
    · by_cases hw : w ∈ S
      · exact ⟨none, hv, hw⟩
      · refine ⟨some ⟨compF G S w, Finset.mem_image_of_mem _ (by simp [hw])⟩, ?_, ?_⟩
        · simp only [Option.map_some, starBag, Finset.mem_union]
          exact Or.inr hv
        · simp only [Option.map_some, starBag, Finset.mem_union]
          exact Or.inl (mem_compF.2 (RA.refl (by simpa using hw)))
    · refine ⟨some ⟨compF G S v, Finset.mem_image_of_mem _ (by simp [hv])⟩, ?_, ?_⟩
      · simp only [Option.map_some, starBag, Finset.mem_union]
        exact Or.inl (mem_compF.2 (RA.refl (by simpa using hv)))
      · simp only [Option.map_some, starBag, Finset.mem_union]
        by_cases hw : w ∈ S
        · exact Or.inr hw
        · exact Or.inl (mem_compF.2 (RA.adj (by simpa using hv) (by simpa using hw) hvw))
  ri v := by
    by_cases hv : v ∈ S
    · have : {i : Option {C : Finset V // C ∈ comps G S} | v ∈ starBag S (i.map Subtype.val)} =
          Set.univ := by
        ext i
        cases i <;> simp [starBag, hv]
      rw [this]
      exact conn_univ (starG_isTree _).connected.preconnected
    · intro i hi j hj
      have key : ∀ i : Option {C : Finset V // C ∈ comps G S},
          v ∈ starBag S (i.map Subtype.val) → i = some ⟨compF G S v, Finset.mem_image_of_mem _
            (by simp [hv])⟩ := by
        intro i hi
        cases i with
        | none => exact absurd hi hv
        | some C =>
          obtain ⟨C, hC⟩ := C
          simp only [Option.map_some, starBag, Finset.mem_union] at hi
          have hvC : v ∈ C := hi.resolve_right hv
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hC
          have : compF G S c = compF G S v := compF_eq (mem_compF.1 hvC)
          simp only [Option.some.injEq]
          exact Subtype.ext this
      have hij : i = j := (key i hi).trans (key j hj).symm
      subst hij
      exact RA.refl (by simpa using hi)

theorem starTD_bag_none (S : Finset V) : (starTD G S).bag none = S := rfl

theorem starTD_isP {k : ℕ} {S : Finset V} (hS : S.card < k) : (starTD G S).IsP k := by
  refine ⟨fun t ht => ?_, ⟨(none : Option {C : Finset V // C ∈ comps G S}), hS⟩⟩
  change Option {C : Finset V // C ∈ comps G S} at t
  cases t with
  | none => exact hS
  | some C =>
    exfalso
    apply ht
    intro u u' hu hu'
    have h1 : u = none := starG_adj_some.1 hu
    have h2 : u' = none := starG_adj_some.1 hu'
    rw [h1, h2]

theorem starTD_flap {k : ℕ} {S : Finset V} (hS : S.card < k) {F : Finset V}
    (hF : (starTD G S).Flap k F) : ∃ v, v ∉ S ∧ F = compF G S v := by
  obtain ⟨t, u, ⟨htu, _, hbig⟩, rfl⟩ := hF
  change Option {C : Finset V // C ∈ comps G S} at t u
  cases t with
  | none => exact absurd hbig (not_le.2 hS)
  | some C =>
    have hu : u = none := starG_adj_some.1 htu
    subst hu
    obtain ⟨C, hC⟩ := C
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hC
    refine ⟨c, by simpa using hc, ?_⟩
    show starBag S (some (compF G S c)) \ starBag S none = compF G S c
    simp only [starBag]
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h1 h2
    · intro hw
      refine ⟨Or.inl hw, fun hwS => ?_⟩
      have := RA.right (mem_compF.1 hw)
      exact this (by simpa using hwS)

end StarTD

end MO501609

/-! Part 6: Mazoit's gluing lemma. -/

namespace MO501609

open SimpleGraph

section GlueMain

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem glueT_leaf_inl {I1 I2 : Type*} {T1 : SimpleGraph I1} {T2 : SimpleGraph I2} {x : I1}
    {y : I2} {t : I1} (ht : IsLeaf T1 t) (htx : t ≠ x) : IsLeaf (glueT T1 T2 x y) (Sum.inl t) := by
  intro a b ha hb
  rcases a with a | a
  · rcases b with b | b
    · rw [glueT_adj_inl] at ha hb
      rw [ht a b ha hb]
    · exact absurd (glueT_adj_inl_inr.1 hb).1 htx
  · exact absurd (glueT_adj_inl_inr.1 ha).1 htx

theorem glueT_leaf_inr {I1 I2 : Type*} {T1 : SimpleGraph I1} {T2 : SimpleGraph I2} {x : I1}
    {y : I2} {t : I2} (ht : IsLeaf T2 t) (hty : t ≠ y) : IsLeaf (glueT T1 T2 x y) (Sum.inr t) := by
  intro a b ha hb
  rcases a with a | a
  · exact absurd (glueT_adj_inr_inl.1 ha).1 hty
  · rcases b with b | b
    · exact absurd (glueT_adj_inr_inl.1 hb).1 hty
    · rw [glueT_adj_inr] at ha hb
      rw [ht a b ha hb]

theorem leaf_of_glueT_inl {I1 I2 : Type*} {T1 : SimpleGraph I1} {T2 : SimpleGraph I2} {x : I1}
    {y : I2} {t : I1} (ht : IsLeaf (glueT T1 T2 x y) (Sum.inl t)) : IsLeaf T1 t := by
  intro a b ha hb
  exact Sum.inl_injective (ht _ _ (glueT_adj_inl.2 ha) (glueT_adj_inl.2 hb))

theorem leaf_of_glueT_inr {I1 I2 : Type*} {T1 : SimpleGraph I1} {T2 : SimpleGraph I2} {x : I1}
    {y : I2} {t : I2} (ht : IsLeaf (glueT T1 T2 x y) (Sum.inr t)) : IsLeaf T2 t := by
  intro a b ha hb
  exact Sum.inr_injective (ht _ _ (glueT_adj_inr.2 ha) (glueT_adj_inr.2 hb))

/-- Neighbourhood of a vertex set. -/
noncomputable def nbr (G : SimpleGraph V) (Z : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => v ∉ Z ∧ ∃ z ∈ Z, G.Adj v z)

theorem mem_nbr {Z : Finset V} {v : V} : v ∈ nbr G Z ↔ v ∉ Z ∧ ∃ z ∈ Z, G.Adj v z := by
  classical
  simp [nbr]

theorem TD.flap_nonempty (D : TD G) {k : ℕ} (hD : D.IsP k) {x u : D.I} (hf : D.IsFlapAt k x u) :
    (D.bag x \ D.bag u).Nonempty := by
  have h1 := D.nbr_small hD hf
  have h2 := hf.2.2
  rw [← Finset.card_pos]
  have := Finset.le_card_sdiff (D.bag u) (D.bag x)
  omega

/-- Mazoit's gluing lemma: two partial decompositions whose flaps `X` and `Y` do not touch
combine into a partial decomposition whose flaps lie inside other flaps of the two. -/
theorem glue_main {k : ℕ} (D1 D2 : TD G) (hP1 : D1.IsP k) (hP2 : D2.IsP k) {x u : D1.I}
    (hf1 : D1.IsFlapAt k x u) {y w : D2.I} (hf2 : D2.IsFlapAt k y w)
    (hnt : ∀ a ∈ D1.bag x \ D1.bag u, ∀ b ∈ D2.bag y \ D2.bag w, a ≠ b ∧ ¬ G.Adj a b) :
    ∃ D : TD G, D.IsP k ∧ ∀ F, D.Flap k F →
      (∃ t ut, t ≠ x ∧ D1.IsFlapAt k t ut ∧ F ⊆ D1.bag t \ D1.bag ut) ∨
      (∃ t ut, t ≠ y ∧ D2.IsFlapAt k t ut ∧ F ⊆ D2.bag t \ D2.bag ut) := by
  classical
  set X := D1.bag x \ D1.bag u with hXdef
  set Y := D2.bag y \ D2.bag w with hYdef
  set P := X ∪ nbr G X with hPdef
  set Q := Y ∪ nbr G Y with hQdef
  have hux : u ≠ x := hf1.1.ne.symm
  have hwy : w ≠ y := hf2.1.ne.symm
  have hu_small := D1.nbr_small hP1 hf1
  have hw_small := D2.nbr_small hP2 hf2
  -- neighbourhoods of the flaps
  have hnX : ∀ v, v ∈ nbr G X → v ∈ D1.bag x ∧ v ∈ D1.bag u := by
    intro v hv
    obtain ⟨hvX, z, hz, hvz⟩ := mem_nbr.1 hv
    rw [hXdef, Finset.mem_sdiff] at hz
    have hvx := D1.nbr_flap hf1.1 hf1.2.1 hz.1 hz.2 hvz
    refine ⟨hvx, ?_⟩
    by_contra hvu
    exact hvX (by rw [hXdef, Finset.mem_sdiff]; exact ⟨hvx, hvu⟩)
  have hnY : ∀ v, v ∈ nbr G Y → v ∈ D2.bag y ∧ v ∈ D2.bag w := by
    intro v hv
    obtain ⟨hvY, z, hz, hvz⟩ := mem_nbr.1 hv
    rw [hYdef, Finset.mem_sdiff] at hz
    have hvy := D2.nbr_flap hf2.1 hf2.2.1 hz.1 hz.2 hvz
    refine ⟨hvy, ?_⟩
    by_contra hvw
    exact hvY (by rw [hYdef, Finset.mem_sdiff]; exact ⟨hvy, hvw⟩)
  have hPx : P ⊆ D1.bag x := by
    intro v hv
    rw [hPdef, Finset.mem_union] at hv
    rcases hv with hv | hv
    · exact (Finset.mem_sdiff.1 hv).1
    · exact (hnX v hv).1
  have hQy : Q ⊆ D2.bag y := by
    intro v hv
    rw [hQdef, Finset.mem_union] at hv
    rcases hv with hv | hv
    · exact (Finset.mem_sdiff.1 hv).1
    · exact (hnY v hv).1
  have hXP : ∀ z ∈ D1.bag x, z ∉ D1.bag u → z ∈ P := fun z h1 h2 =>
    Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨h1, h2⟩)
  have hYQ : ∀ z ∈ D2.bag y, z ∉ D2.bag w → z ∈ Q := fun z h1 h2 =>
    Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨h1, h2⟩)
  have hNP : ∀ v z, G.Adj v z → z ∈ D1.bag x → z ∉ D1.bag u → v ∈ P := by
    intro v z hvz h1 h2
    by_cases hvX : v ∈ X
    · exact Finset.mem_union_left _ hvX
    · exact Finset.mem_union_right _ (mem_nbr.2 ⟨hvX, z, Finset.mem_sdiff.2 ⟨h1, h2⟩, hvz⟩)
  have hNQ : ∀ v z, G.Adj v z → z ∈ D2.bag y → z ∉ D2.bag w → v ∈ Q := by
    intro v z hvz h1 h2
    by_cases hvY : v ∈ Y
    · exact Finset.mem_union_left _ hvY
    · exact Finset.mem_union_right _ (mem_nbr.2 ⟨hvY, z, Finset.mem_sdiff.2 ⟨h1, h2⟩, hvz⟩)
  -- the neighbourhood of `X` separates `P` from `Q`
  have hsepN : Sep G P Q (nbr G X) := by
    intro p hp q hq hpN hqN hRA
    have hpX : p ∈ X := by
      rw [hPdef, Finset.mem_union] at hp
      exact hp.resolve_right hpN
    have hqX : q ∈ X := by
      refine RA.closed (Z := {z | z ∈ X}) (fun z hz v hzv hvN => ?_) hpX hRA
      by_contra hvX
      exact hvN (mem_nbr.2 ⟨hvX, z, hz, hzv.symm⟩)
    rw [hQdef, Finset.mem_union] at hq
    rcases hq with hq | hq
    · exact (hnt q hqX q hq).1 rfl
    · obtain ⟨_, b, hb, hqb⟩ := mem_nbr.1 hq
      exact (hnt q hqX b hb).2 hqb
  -- a minimum separator
  obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun S' => Sep G P Q S')) Finset.card
    ⟨nbr G X, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsepN⟩⟩
  have hSsep : Sep G P Q S := (Finset.mem_filter.1 hSmem).2
  have hmin : ∀ S' : Finset V, Sep G P Q S' → S.card ≤ S'.card := fun S' h =>
    hSmin S' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hS_small : S.card < k := by
    have h1 := hmin _ hsepN
    have h2 : (nbr G X).card ≤ (D1.bag u).card :=
      Finset.card_le_card (fun v hv => (hnX v hv).2)
    omega
  -- the side of `X`
  set A : Finset V := Finset.univ.filter
    (fun v => v ∈ S ∨ ∃ p ∈ P, p ∉ S ∧ RA G (↑S : Set V) p v) with hAdef
  have hSA : S ⊆ A := fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl hv⟩
  have hPA : P ⊆ A := by
    intro p hp
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_cases hpS : p ∈ S
    · exact Or.inl hpS
    · exact Or.inr ⟨p, hp, hpS, RA.refl (by simpa using hpS)⟩
  have hQA : ∀ q ∈ Q, q ∈ A → q ∈ S := by
    intro q hq hqA
    by_contra hqS
    rcases (Finset.mem_filter.1 hqA).2 with h | ⟨p, hp, hpS, hpq⟩
    · exact hqS h
    · exact hSsep p hp q hq hpS hqS hpq
  have hcl : ∀ v ∈ A, v ∉ S → ∀ z, G.Adj v z → z ∈ A := by
    intro v hvA hvS z hvz
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_cases hzS : z ∈ S
    · exact Or.inl hzS
    · rcases (Finset.mem_filter.1 hvA).2 with h | ⟨p, hp, hpS, hpv⟩
      · exact absurd h hvS
      · exact Or.inr ⟨p, hp, hpS, hpv.trans (RA.adj (by simpa using hvS) (by simpa using hzS) hvz)⟩
  set B : Finset V := Finset.univ.filter (fun v => v ∉ A ∨ v ∈ S) with hBdef
  have mem_B : ∀ v, v ∈ B ↔ (v ∉ A ∨ v ∈ S) := fun v => by simp [hBdef]
  have hSB : S ⊆ B := fun v hv => (mem_B v).2 (Or.inr hv)
  have hQB : Q ⊆ B := fun q hq => (mem_B q).2 (by
    by_cases hqA : q ∈ A
    · exact Or.inr (hQA q hq hqA)
    · exact Or.inl hqA)
  have hPB : ∀ p ∈ P, p ∈ B → p ∈ S := by
    intro p hp hpB
    rcases (mem_B p).1 hpB with h | h
    · exact absurd (hPA hp) h
    · exact h
  have hclB : ∀ v ∈ B, v ∉ S → ∀ z, G.Adj v z → z ∈ B := by
    intro v hvB hvS z hvz
    have hvA : v ∉ A := ((mem_B v).1 hvB).resolve_right hvS
    rw [mem_B]
    by_contra hz
    simp only [not_or, not_not] at hz
    exact hvA (hcl z hz.1 hz.2 v hvz.symm)
  have hnotB : ∀ v, (v ∉ B ∨ v ∈ S) ↔ v ∈ A := by
    intro v
    rw [mem_B]
    constructor
    · rintro (h | h)
      · simp only [not_or, not_not] at h
        exact h.1
      · exact hSA h
    · intro h
      by_cases hvS : v ∈ S
      · exact Or.inr hvS
      · left
        simp only [not_or, not_not]
        exact ⟨h, hvS⟩
  -- re-bag both decompositions
  obtain ⟨nb1, L1, L2, L3, L4, L5, L6, L7⟩ :=
    rebag D1 hf1.1 hf1.2.1 P Q S A hSA hPA hPx hXP hNP hQA hcl hmin
  obtain ⟨nb2, R1, R2, R3, R4, R5, R6, R7⟩ :=
    rebag D2 hf2.1 hf2.2.1 Q P S B hSB hQB hQy hYQ hNQ hPB hclB
      (fun S' h => hmin S' h.symm)
  let E1 : STD G B :=
    { I := D1.I, T := D1.T, tree := D1.tree, bag := nb1,
      sub := fun t v hv => (mem_B v).2 (L1 t v hv),
      cover := fun v hv => L3 v ((mem_B v).1 hv),
      edge := fun v z hv hz hvz => L4 v z ((mem_B v).1 hv) ((mem_B z).1 hz) hvz,
      ri := L5 }
  let E2 : STD G A :=
    { I := D2.I, T := D2.T, tree := D2.tree, bag := nb2,
      sub := fun t v hv => (hnotB v).1 (R1 t v hv),
      cover := fun v hv => R3 v ((hnotB v).2 hv),
      edge := fun v z hv hz hvz => R4 v z ((hnotB v).2 hv) ((hnotB z).2 hz) hvz,
      ri := R5 }
  have hLR : ∀ v, v ∈ B ∨ v ∈ A := by
    intro v
    by_cases hvA : v ∈ A
    · exact Or.inr hvA
    · exact Or.inl ((mem_B v).2 (Or.inl hvA))
  have hBAS : ∀ v, v ∈ B → v ∈ A → v ∈ S := fun v hvB hvA =>
    ((mem_B v).1 hvB).resolve_left (fun h => h hvA)
  have hedge : ∀ v z, G.Adj v z → v ∈ B → z ∈ A → v ∈ S ∨ z ∈ S := by
    intro v z hvz hvB hzA
    by_cases hzS : z ∈ S
    · exact Or.inr hzS
    · exact Or.inl (hBAS v hvB (hcl z hzA hzS v hvz.symm))
  let D := glueTD E1 E2 x y S L2 R2 hLR hBAS hSB hSA hedge
  have hDT : D.T = glueT D1.T D2.T x y := rfl
  have hDl : ∀ t, D.bag (Sum.inl t) = nb1 t := fun t => rfl
  have hDr : ∀ t, D.bag (Sum.inr t) = nb2 t := fun t => rfl
  refine ⟨D, ⟨?_, ⟨Sum.inl x, by rw [hDl, L2]; exact hS_small⟩⟩, ?_⟩
  · -- non-leaf bags are small
    intro i hi
    rcases i with t | t
    · rw [hDl]
      by_cases htx : t = x
      · rw [htx, L2]; exact hS_small
      · have hnl : ¬ IsLeaf D1.T t := fun h => hi (by rw [hDT]; exact glueT_leaf_inl h htx)
        exact lt_of_le_of_lt (L6 t htx) (hP1.1 t hnl)
    · rw [hDr]
      by_cases hty : t = y
      · rw [hty, R2]; exact hS_small
      · have hnl : ¬ IsLeaf D2.T t := fun h => hi (by rw [hDT]; exact glueT_leaf_inr h hty)
        exact lt_of_le_of_lt (R6 t hty) (hP2.1 t hnl)
  · -- flaps of the glued decomposition
    rintro F ⟨i, j, ⟨hij, hleaf, hbig⟩, rfl⟩
    rw [hDT] at hij hleaf
    rcases i with t | t
    · rw [hDl] at hbig
      have htx : t ≠ x := by
        intro h
        rw [h, L2] at hbig
        exact absurd hbig (not_le.2 hS_small)
      rcases j with ut | ut
      · rw [glueT_adj_inl] at hij
        have htl : IsLeaf D1.T t := leaf_of_glueT_inl hleaf
        have hbig1 : k ≤ (D1.bag t).card := le_trans hbig (L6 t htx)
        have hutx : ut ≠ x := by
          intro h
          rw [h] at hij
          have htu : t = u := hf1.2.1 t u hij.symm hf1.1
          rw [htu] at hbig1
          exact absurd hbig1 (not_le.2 hu_small)
        left
        refine ⟨t, ut, htx, ⟨hij, htl, hbig1⟩, ?_⟩
        rw [hDl, hDl]
        exact L7 t ut htx hutx htl hij
      · exact absurd (glueT_adj_inl_inr.1 hij).1 htx
    · rw [hDr] at hbig
      have hty : t ≠ y := by
        intro h
        rw [h, R2] at hbig
        exact absurd hbig (not_le.2 hS_small)
      rcases j with ut | ut
      · exact absurd (glueT_adj_inr_inl.1 hij).1 hty
      · rw [glueT_adj_inr] at hij
        have htl : IsLeaf D2.T t := leaf_of_glueT_inr hleaf
        have hbig2 : k ≤ (D2.bag t).card := le_trans hbig (R6 t hty)
        have huty : ut ≠ y := by
          intro h
          rw [h] at hij
          have htw : t = w := hf2.2.1 t w hij.symm hf2.1
          rw [htw] at hbig2
          exact absurd hbig2 (not_le.2 hw_small)
        right
        refine ⟨t, ut, hty, ⟨hij, htl, hbig2⟩, ?_⟩
        rw [hDr, hDr]
        exact R7 t ut hty huty htl hij

end GlueMain

end MO501609

/-! Part 7: the minimal family of flaps (Mazoit) and the type 1 haven. -/

namespace MO501609

open SimpleGraph

section Final

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Every partial (<k)-decomposition has a flap in `B`. -/
def Hit (G : SimpleGraph V) (k : ℕ) (B : Finset (Finset V)) : Prop :=
  ∀ D : TD G, D.IsP k → ∃ F ∈ B, D.Flap k F

/-- `B` is closed upwards. -/
def Up (B : Finset (Finset V)) : Prop := ∀ F ∈ B, ∀ F' : Finset V, F ⊆ F' → F' ∈ B

theorem exists_min_family {k : ℕ} {β : Finset V → Set V}
    (hβ : OMA.S_mo_501609.IsHaven2 G k β) :
    ∃ B : Finset (Finset V), Hit G k B ∧ Up B ∧
      ∀ C : Finset (Finset V), Hit G k C → Up C → B.card ≤ C.card := by
  classical
  have hu : Hit G k Finset.univ ∧ Up (Finset.univ : Finset (Finset V)) := by
    refine ⟨fun D hD => ?_, fun _ _ _ _ => Finset.mem_univ _⟩
    obtain ⟨t, u, hf⟩ := D.has_flap hβ hD
    exact ⟨_, Finset.mem_univ _, t, u, hf, rfl⟩
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun B : Finset (Finset V) => Hit G k B ∧ Up B)) Finset.card
    ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩⟩
  rw [Finset.mem_filter] at hB
  exact ⟨B, hB.2.1, hB.2.2, fun C h1 h2 =>
    hmin C (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)⟩

/-- Below every member of a minimal family sits a member that is the only flap in the family of
some partial decomposition. -/
theorem witness {k : ℕ} {B : Finset (Finset V)} (hHit : Hit G k B) (hUp : Up B)
    (hmin : ∀ C : Finset (Finset V), Hit G k C → Up C → B.card ≤ C.card) {X : Finset V}
    (hX : X ∈ B) :
    ∃ X0 ∈ B, X0 ⊆ X ∧ ∃ D : TD G, D.IsP k ∧ ∃ x u, D.IsFlapAt k x u ∧
      X0 = D.bag x \ D.bag u ∧ ∀ F, D.Flap k F → F ∈ B → F = X0 := by
  classical
  obtain ⟨X0, hX0, hX0min⟩ := Finset.exists_min_image (B.filter (· ⊆ X)) Finset.card
    ⟨X, Finset.mem_filter.2 ⟨hX, subset_refl X⟩⟩
  rw [Finset.mem_filter] at hX0
  have hUp' : Up (B.erase X0) := by
    intro F hF F' hFF'
    rw [Finset.mem_erase] at hF ⊢
    refine ⟨fun hF'eq => ?_, hUp F hF.2 F' hFF'⟩
    rw [hF'eq] at hFF'
    have hlt : F.card < X0.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hFF', hF.1⟩)
    have hle := hX0min F (Finset.mem_filter.2 ⟨hF.2, hFF'.trans hX0.2⟩)
    omega
  have hnHit : ¬ Hit G k (B.erase X0) := by
    intro h
    have h1 := hmin _ h hUp'
    rw [Finset.card_erase_of_mem hX0.1] at h1
    have h2 : 0 < B.card := Finset.card_pos.2 ⟨X0, hX0.1⟩
    omega
  simp only [Hit, not_forall, not_exists, not_and] at hnHit
  obtain ⟨D, hD, hno⟩ := hnHit
  obtain ⟨F1, hF1, t, u, hf, hF1eq⟩ := hHit D hD
  have hF1X0 : F1 = X0 := by
    by_contra hne
    exact hno F1 (Finset.mem_erase.2 ⟨hne, hF1⟩) ⟨t, u, hf, hF1eq⟩
  refine ⟨X0, hX0.1, hX0.2, D, hD, t, u, hf, hF1X0 ▸ hF1eq, fun F hF hFB => ?_⟩
  by_contra hne
  exact hno F (Finset.mem_erase.2 ⟨hne, hFB⟩) hF

/-- Members of a minimal family pairwise touch. -/
theorem touching {k : ℕ} {B : Finset (Finset V)} (hHit : Hit G k B) (hUp : Up B)
    (hmin : ∀ C : Finset (Finset V), Hit G k C → Up C → B.card ≤ C.card) {X Y : Finset V}
    (hX : X ∈ B) (hY : Y ∈ B) : ∃ a ∈ X, ∃ b ∈ Y, a = b ∨ G.Adj a b := by
  classical
  by_contra hcon
  simp only [not_exists, not_and, not_or] at hcon
  obtain ⟨X0, hX0B, hX0X, D1, hP1, x, u, hf1, hX0eq, hD1only⟩ := witness hHit hUp hmin hX
  obtain ⟨Y0, hY0B, hY0Y, D2, hP2, y, w, hf2, hY0eq, hD2only⟩ := witness hHit hUp hmin hY
  have hnt : ∀ a ∈ D1.bag x \ D1.bag u, ∀ b ∈ D2.bag y \ D2.bag w, a ≠ b ∧ ¬ G.Adj a b := by
    intro a ha b hb
    rw [← hX0eq] at ha
    rw [← hY0eq] at hb
    exact hcon a (hX0X ha) b (hY0Y hb)
  obtain ⟨D, hP, hflaps⟩ := glue_main D1 D2 hP1 hP2 hf1 hf2 hnt
  obtain ⟨F, hFB, hF⟩ := hHit D hP
  rcases hflaps F hF with ⟨t, ut, htx, hft, hFsub⟩ | ⟨t, ut, hty, hft, hFsub⟩
  · have hF'B : D1.bag t \ D1.bag ut ∈ B := hUp F hFB _ hFsub
    have hF'eq := hD1only _ ⟨t, ut, hft, rfl⟩ hF'B
    obtain ⟨v, hv⟩ := D1.flap_nonempty hP1 hf1
    have hv' : v ∈ D1.bag t \ D1.bag ut := by rw [hF'eq, hX0eq]; exact hv
    rw [Finset.mem_sdiff] at hv hv'
    exact htx (D1.flap_private hf1.1 hf1.2.1 hv.1 hv.2 hv'.1)
  · have hF'B : D2.bag t \ D2.bag ut ∈ B := hUp F hFB _ hFsub
    have hF'eq := hD2only _ ⟨t, ut, hft, rfl⟩ hF'B
    obtain ⟨v, hv⟩ := D2.flap_nonempty hP2 hf2
    have hv' : v ∈ D2.bag t \ D2.bag ut := by rw [hF'eq, hY0eq]; exact hv
    rw [Finset.mem_sdiff] at hv hv'
    exact hty (D2.flap_private hf2.1 hf2.2.1 hv.1 hv.2 hv'.1)

theorem haven1_of_haven2 (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (h : ∃ β, OMA.S_mo_501609.IsHaven2 G k β) : ∃ β, OMA.S_mo_501609.IsHaven1 G k β := by
  classical
  obtain ⟨β, hβ⟩ := h
  obtain ⟨B, hHit, hUp, hmin⟩ := exists_min_family hβ
  have hcomp : ∀ Z : Finset V, Z.card < k → ∃ v, v ∉ Z ∧ compF G Z v ∈ B := by
    intro Z hZ
    obtain ⟨F, hF, hflap⟩ := hHit (starTD G Z) (starTD_isP hZ)
    obtain ⟨v, hv, rfl⟩ := starTD_flap hZ hflap
    exact ⟨v, hv, hF⟩
  let β1 : Finset V → Set V := fun Z =>
    if h : Z.card < k then ↑(compF G Z (hcomp Z h).choose) else ∅
  refine ⟨β1, fun Z hZ => ?_, fun Z1 Z2 h1 h2 => ?_⟩
  · simp only [β1, dif_pos hZ]
    rw [isComponentOf_iff]
    exact ⟨_, (hcomp Z hZ).choose_spec.1, coe_compF _ _⟩
  · simp only [β1, dif_pos h1, dif_pos h2]
    obtain ⟨a, ha, b, hb, hab⟩ :=
      touching hHit hUp hmin (hcomp Z1 h1).choose_spec.2 (hcomp Z2 h2).choose_spec.2
    exact ⟨a, ha, b, hb, hab⟩

end Final

end MO501609

theorem OMA.solution : type_of% @OMA.S_mo_501609.main := by
  intro V _ _ G k h
  exact MO501609.haven1_of_haven2 V G k h
