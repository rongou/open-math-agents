import OMAStatements.S_opg_circular_chromatic_number_of_triangle_free_planar_graphs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Positivity

/-!
Reduction R1 for the Ghebleh–Zhu circular chromatic number conjecture on triangle-free subcubic
planar graphs (`opg-circular-chromatic-number-of-triangle-free-planar-graphs`).

In `main`, we prove:
* `circularChromaticNumber_le_of_coloring`: any `(20, 7)`-circular coloring immediately yields
  `circularChromaticNumber G ≤ 20 / 7`.
* `isPlanar_comap_equiv`, `cliqueFree_comap_equiv`, `degree_comap_equiv`,
  `isPlanar_induce`, `cliqueFree_induce`, `degree_induce_le`: planarity, triangle-freeness,
  and the degree bound `≤ 3` are inherited by induced subgraphs on connected components and
  preserved under vertex relabelings onto `Fin n`.
* `bipartite_circular_20_7`: every bipartite graph admits a `(20, 7)`-circular coloring
  (using colors `0` and `10`), eliminating all bipartite components.
* Gluing `(20, 7)`-circular colorings across connected components reduces arbitrary finite
  graphs on any `V : Type` to *connected*, *non-bipartite* graphs on `Fin n`.

This reduces `opg-circular-chromatic-number-of-triangle-free-planar-graphs` to connected,
non-bipartite, triangle-free subcubic planar graphs on `Fin n`, split into two structural
regimes:
* `H1`: 3-regular (cubic) graphs (`∀ v, G.degree v = 3`, the extremal class containing the
  dodecahedron);
* `H2`: non-cubic subcubic graphs (`∃ v, G.degree v ≤ 2`).
-/

namespace OMA.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1

open SimpleGraph
open OMA.S_opg_circular_chromatic_number_of_triangle_free_planar_graphs

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (¬ ∃ f : Fin n → Bool, ∀ u v, G.Adj u v → f u ≠ f v) →
    IsPlanar G → G.CliqueFree 3 → (∀ v, G.degree v = 3) →
    ∃ c, IsCircularColoring G 20 7 c

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (¬ ∃ f : Fin n → Bool, ∀ u v, G.Adj u v → f u ≠ f v) →
    IsPlanar G → G.CliqueFree 3 → (∀ v, G.degree v ≤ 3) → (∃ v, G.degree v ≤ 2) →
    ∃ c, IsCircularColoring G 20 7 c

lemma circularChromaticNumber_le_of_coloring {V : Type} {G : SimpleGraph V} {k d : ℕ}
    (hd : 1 ≤ d) (hdk : d ≤ k) (hc : ∃ c, IsCircularColoring G k d c) :
    circularChromaticNumber G ≤ (k : ℝ) / d := by
  unfold circularChromaticNumber
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨k', d', _, _, _, rfl⟩
    positivity
  · exact ⟨k, d, hd, hdk, hc, rfl⟩

lemma bipartite_circular_20_7 {V : Type} {G : SimpleGraph V}
    (hbip : ∃ f : V → Bool, ∀ u v, G.Adj u v → f u ≠ f v) :
    ∃ c, IsCircularColoring G 20 7 c := by
  obtain ⟨f, hf⟩ := hbip
  refine ⟨fun v => if f v then 0 else 10, ?_, ?_⟩
  · intro v
    dsimp only
    cases f v <;> simp
  · intro u v hadj
    have hne := hf u v hadj
    cases hu : f u <;> cases hv : f v <;> simp [hu, hv] at hne ⊢

lemma isPlanar_comap {V W : Type} {G : SimpleGraph V} {f : W → V}
    (hf : Function.Injective f) (hP : IsPlanar G) : IsPlanar (G.comap f) := by
  obtain ⟨pos, arc, hpos_inj, harc_inj, harc_end, harc_v, harc_disj⟩ := hP
  have hmem : ∀ e : (G.comap f).edgeSet, Sym2.map f e.1 ∈ G.edgeSet := by
    intro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      simpa [SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj] using he
  let liftE : (G.comap f).edgeSet → G.edgeSet := fun e => ⟨Sym2.map f e.1, hmem e⟩
  have hliftE_inj : Function.Injective liftE := by
    intro ⟨e1, _⟩ ⟨e2, _⟩ h
    apply Subtype.ext
    have h1 : Sym2.map f e1 = Sym2.map f e2 := congrArg Subtype.val h
    exact Sym2.map.injective hf h1
  refine ⟨pos ∘ f, fun e => arc (liftE e), hpos_inj.comp hf, fun e => harc_inj (liftE e), ?_, ?_, ?_⟩
  · intro e
    have h := harc_end (liftE e)
    simpa [liftE, Sym2.map_map] using h
  · intro e t ht w
    exact harc_v (liftE e) t ht (f w)
  · intro e1 e2 hne s t hs ht
    exact harc_disj (liftE e1) (liftE e2) (fun h => hne (hliftE_inj h)) s t hs ht

lemma cliqueFree_comap {V W : Type} {G : SimpleGraph V} {f : W → V}
    (hf : Function.Injective f) (hcf : G.CliqueFree 3) : (G.comap f).CliqueFree 3 := by
  intro s hs
  apply hcf (s.map ⟨f, hf⟩)
  refine ⟨?_, ?_⟩
  · intro x hx y hy hne
    simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hs.1 ha hb (fun h => hne (congrArg f h))
  · simpa [Finset.card_map] using hs.2

lemma degree_comap_le {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : W → V} [DecidableRel (G.comap f).Adj]
    (hf : Function.Injective f) (w : W) :
    (G.comap f).degree w ≤ G.degree (f w) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : ((G.comap f).neighborFinset w).map ⟨f, hf⟩ ⊆ G.neighborFinset (f w) := by
    intro x hx
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk] at hx ⊢
    obtain ⟨u, hu, rfl⟩ := hx
    exact hu
  simpa [Finset.card_map] using Finset.card_le_card hsub

lemma isCircularColoring_comap_equiv {V W : Type} {G : SimpleGraph V} (e : W ≃ V) {k d : ℕ}
    {c : W → ℕ} (hc : IsCircularColoring (G.comap e) k d c) :
    IsCircularColoring G k d (fun v => c (e.symm v)) := by
  refine ⟨fun v => hc.1 (e.symm v), fun u v hadj => ?_⟩
  apply hc.2 (e.symm u) (e.symm v)
  simpa [SimpleGraph.comap_adj] using hadj

lemma component_coloring {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h1 : H1) (h2 : H2) (hP : IsPlanar G) (hcf : G.CliqueFree 3) (hdeg : ∀ v, G.degree v ≤ 3)
    (C : G.ConnectedComponent) :
    ∃ c : {v : V // v ∈ C.supp} → ℕ, IsCircularColoring (G.induce C.supp) 20 7 c := by
  classical
  let e : Fin (Fintype.card {v : V // v ∈ C.supp}) ≃ {v : V // v ∈ C.supp} :=
    (Fintype.equivFin {v : V // v ∈ C.supp}).symm
  let H : SimpleGraph (Fin (Fintype.card {v : V // v ∈ C.supp})) := (G.induce C.supp).comap e
  have hinj : Function.Injective (Subtype.val ∘ e) := Subtype.val_injective.comp e.injective
  have hH_eq : H = G.comap (Subtype.val ∘ e) := by
    ext u v
    rfl
  have hH_conn : H.Connected := by
    have hne : Nonempty (Fin (Fintype.card {v : V // v ∈ C.supp})) :=
      ⟨e.symm ⟨C.nonempty_supp.some, C.nonempty_supp.some_mem⟩⟩
    refine ⟨fun u v => ?_⟩
    have hreach : G.Reachable (e u).1 (e v).1 :=
      SimpleGraph.ConnectedComponent.eq.mp ((e u).2.trans (e v).2.symm)
    obtain ⟨w⟩ := hreach
    have hw_mem : ∀ x ∈ w.support, x ∈ C.supp := by
      intro x hx
      have hrx : G.Reachable (e u).1 x := ⟨w.takeUntil x hx⟩
      exact (SimpleGraph.ConnectedComponent.eq.mpr hrx.symm).trans (e u).2
    let fHom : G.induce C.supp →g H :=
      { toFun := e.symm
        map_rel' := fun {a b} hab => by
          simpa [H, SimpleGraph.comap_adj] using hab }
    have hw' : H.Walk (fHom (e u)) (fHom (e v)) := (w.induce C.supp hw_mem).map fHom
    have hreach' : H.Reachable (fHom (e u)) (fHom (e v)) := ⟨hw'⟩
    simpa [fHom] using hreach'
  have hH_P : IsPlanar H := hH_eq ▸ isPlanar_comap hinj hP
  have hH_cf : H.CliqueFree 3 := hH_eq ▸ cliqueFree_comap hinj hcf
  have hH_deg : ∀ v, H.degree v ≤ 3 := by
    intro v
    have hle : (G.comap (Subtype.val ∘ e)).degree v ≤ G.degree (Subtype.val (e v)) :=
      degree_comap_le hinj v
    have heq : H.degree v = (G.comap (Subtype.val ∘ e)).degree v := by
      congr 1
    have hdv := hdeg (Subtype.val (e v))
    omega
  have hH_col : ∃ c, IsCircularColoring H 20 7 c := by
    by_cases hbip : ∃ f : Fin (Fintype.card {v : V // v ∈ C.supp}) → Bool,
        ∀ u v, H.Adj u v → f u ≠ f v
    · exact bipartite_circular_20_7 hbip
    · by_cases hcub : ∀ v, H.degree v = 3
      · exact h1 _ H hH_conn hbip hH_P hH_cf hcub
      · push Not at hcub
        obtain ⟨v, hv⟩ := hcub
        have hv2 : H.degree v ≤ 2 := by
          have := hH_deg v
          omega
        exact h2 _ H hH_conn hbip hH_P hH_cf hH_deg ⟨v, hv2⟩
  obtain ⟨c, hc⟩ := hH_col
  exact ⟨fun v => c (e.symm v), isCircularColoring_comap_equiv e hc⟩

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_circular_chromatic_number_of_triangle_free_planar_graphs.main := by
  intro h1 h2 V _ G _ hP hcf hdeg
  have hcol : ∃ c, IsCircularColoring G 20 7 c := by
    choose cC hcC using fun C : G.ConnectedComponent => component_coloring h1 h2 hP hcf hdeg C
    refine ⟨fun v => cC (G.connectedComponentMk v) ⟨v, rfl⟩, ?_, ?_⟩
    · intro v
      exact (hcC (G.connectedComponentMk v)).1 ⟨v, rfl⟩
    · intro u v hadj
      have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
        SimpleGraph.ConnectedComponent.eq.mpr ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
      have hmem_v : v ∈ (G.connectedComponentMk u).supp := hcomp.symm
      have hsub := (hcC (G.connectedComponentMk u)).2 ⟨u, rfl⟩ ⟨v, hmem_v⟩ hadj
      have color_eq (A B : G.ConnectedComponent) (hAB : A = B)
          (hvA : v ∈ A.supp) (hvB : v ∈ B.supp) :
          cC A ⟨v, hvA⟩ = cC B ⟨v, hvB⟩ := by
        subst B
        rfl
      have hv_eq : cC (G.connectedComponentMk u) ⟨v, hmem_v⟩ =
          cC (G.connectedComponentMk v) ⟨v, rfl⟩ :=
        color_eq _ _ hcomp hmem_v rfl
      simpa [hv_eq] using hsub
  have hle := circularChromaticNumber_le_of_coloring (k := 20) (d := 7) (by omega) (by omega) hcol
  norm_num at hle
  exact hle

end OMA.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1
