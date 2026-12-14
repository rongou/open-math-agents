import OMAStatements.S_mo_346399
import Mathlib.Data.Fin.VecNotation
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! A 12-vertex counterexample to Question 2 at https://mathoverflow.net/questions/346399.
The original disproof is in PR #33037.
Any Hamiltonian cycle containing the first matching would have an involutive second neighbor.
Each of the three possible second neighbors of vertex 4 forces a closed set omitting vertex 2. -/

open SimpleGraph Walk

private def m : Fin 12 → Fin 12 := ![3,7,8,0,11,10,9,1,2,6,5,4]
private def n : Fin 12 → Fin 12 := ![2,3,0,1,6,8,4,10,5,11,7,9]

private def matchingGraph (f : Fin 12 → Fin 12) (hi : Function.Involutive f)
    (hne : ∀ v, f v ≠ v) : SimpleGraph (Fin 12) where
  Adj v w := f v = w
  symm := ⟨fun v w h => by subst w; exact hi v⟩
  loopless := ⟨hne⟩

private theorem mInv : Function.Involutive m := by change ∀ v, m (m v) = v; decide
private theorem nInv : Function.Involutive n := by change ∀ v, n (n v) = v; decide
private abbrev MG := matchingGraph m mInv (by decide)
private abbrev NG := matchingGraph n nInv (by decide)
private abbrev G := cycleGraph 12 ⊔ (MG ⊔ NG)

private def M : G.Subgraph := SimpleGraph.toSubgraph (G := G) MG (le_sup_left.trans le_sup_right)
private def N : G.Subgraph := SimpleGraph.toSubgraph (G := G) NG (le_sup_right.trans le_sup_right)

private theorem mPerfect : M.IsPerfectMatching := ⟨fun v _ => ⟨m v, rfl, fun w h => (show m v = w from h).symm⟩, fun _ => Set.mem_univ _⟩
private theorem nPerfect : N.IsPerfectMatching := ⟨fun v _ => ⟨n v, rfl, fun w h => (show n v = w from h).symm⟩, fun _ => Set.mem_univ _⟩

private abbrev C : G.Walk 0 0 := (cycleGraph.cycle 9).mapLe le_sup_left

-- Check the support, edges and length directly on the mapped walk.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c9629e0795124f9b80be6239d42bf7e285a05fa2/proofs/mo-346399.lean (via LTS Wiki)
private theorem cHam : C.IsHamiltonianCycle := by
  rw [isHamiltonianCycle_iff_isCycle_and_length_eq, isCycle_def, isTrail_def]
  refine ⟨⟨by decide +kernel, ?_, by decide +kernel⟩, by decide +kernel⟩
  intro h
  exact (show C.length ≠ (Walk.nil : G.Walk 0 0).length by decide +kernel) (congrArg Walk.length h)

private theorem m_n_disjoint : Disjoint M.edgeSet N.edgeSet := by
  apply Set.disjoint_left.mpr
  intro e
  induction e using Sym2.ind with | h a b =>
    exact (by decide +kernel : ∀ a b : Fin 12, m a = b → n a ≠ b) a b

private theorem all_chords : M.edgeSet ∪ N.edgeSet = G.edgeSet \ {e | e ∈ C.edges} := by
  ext e
  induction e using Sym2.ind with
  | h a b =>
    exact (by decide +kernel : ∀ i j : Fin 12, (m i = j ∨ n i = j) ↔
      ((cycleGraph 12).Adj i j ∨ m i = j ∨ n i = j) ∧ s(i, j) ∉ C.edges) a b

private theorem findCut (r : Fin 12 → Fin 12) (hr : Function.Involutive r)
    (ha : ∀ x, (cycleGraph 12).Adj x (r x) ∨ n x = r x) :
    ∃ S : Finset (Fin 12), 4 ∈ S ∧ 2 ∉ S ∧ ∀ x ∈ S, m x ∈ S ∧ r x ∈ S := by
  have nb (i : Fin 12) : r i = i - 1 ∨ r i = i + 1 ∨ r i = n i :=
    (by decide +kernel : ∀ i j : Fin 12, (cycleGraph 12).Adj i j ∨ n i = j →
      j = i - 1 ∨ j = i + 1 ∨ j = n i) i _ (ha i)
  have h4 : r 4 = 3 ∨ r 4 = 5 ∨ r 4 = 6 := nb 4
  have hinj := hr.injective
  have rev {i j : Fin 12} (h : r i = j) : r j = i := (congrArg r h).symm.trans (hr i)
  rcases h4 with h4 | h4 | h4
  · have h3 : r 3 = 4 := rev h4
    have h0 : r 0 = 11 := by
      have q0 : r 0 = 11 ∨ r 0 = 1 ∨ r 0 = 2 := nb 0
      have q1 : r 1 = 0 ∨ r 1 = 2 ∨ r 1 = 3 := nb 1
      have q2 : r 2 = 1 ∨ r 2 = 3 ∨ r 2 = 0 := nb 2
      grind [Function.Involutive, Function.Injective]
    have h11 : r 11 = 0 := rev h0
    refine ⟨{0,3,4,11}, by decide, by decide, fun x hx => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp only [h0,h3,h4,h11] <;> decide
  · have h5 : r 5 = 4 := rev h4
    have h6 : r 6 = 7 := by
      have q : r 6 = 5 ∨ r 6 = 7 ∨ r 6 = 4 := nb 6
      grind [Function.Injective]
    have h8 : r 8 = 9 := by
      have q : r 8 = 7 ∨ r 8 = 9 ∨ r 8 = 5 := nb 8
      grind [Function.Injective]
    have h10 : r 10 = 11 := by
      have q : r 10 = 9 ∨ r 10 = 11 ∨ r 10 = 7 := nb 10
      grind [Function.Injective]
    have h11 : r 11 = 10 := rev h10
    refine ⟨{4,5,10,11}, by decide, by decide, fun x hx => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp only [h4,h5,h10,h11] <;> decide
  · have h6 : r 6 = 4 := rev h4
    have h5 : r 5 = 8 := by
      have q : r 5 = 4 ∨ r 5 = 6 ∨ r 5 = 8 := nb 5
      grind [Function.Injective]
    have h7 : r 7 = 10 := by
      have q : r 7 = 6 ∨ r 7 = 8 ∨ r 7 = 10 := nb 7
      grind [Function.Injective]
    have h9 : r 9 = 11 := by
      have q : r 9 = 8 ∨ r 9 = 10 ∨ r 9 = 11 := nb 9
      grind [Function.Injective]
    have h11 : r 11 = 9 := rev h9
    refine ⟨{4,6,9,11}, by decide, by decide, fun x hx => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp only [h4,h6,h9,h11] <;> decide

private theorem noHam {a : Fin 12} (D : G.Walk a a) (hD : D.IsHamiltonianCycle)
    (hm : M.edgeSet ⊆ {e | e ∈ D.edges}) : False := by
  classical
  let K := D.toSubgraph
  have pair (v : Fin 12) : ∃ w, w ≠ m v ∧ K.neighborSet v = {m v,w} := by
    obtain ⟨x,y,hxy,hs⟩ := Set.ncard_eq_two.mp (hD.isCycle.ncard_neighborSet_toSubgraph_eq_two
      (hD.mem_support v))
    have hmK : m v ∈ K.neighborSet v := adj_toSubgraph_iff_mem_edges.mpr
      (hm (by change m v = m v; rfl))
    rw [hs, Set.mem_insert_iff, Set.mem_singleton_iff] at hmK
    rcases hmK with rfl | rfl
    · exact ⟨y, hxy.symm, hs⟩
    · exact ⟨x, hxy, hs.trans (Set.pair_comm x (m v))⟩
  choose r hrNe hrK using pair
  have hAdj (v w : Fin 12) : K.Adj v w ↔ w = m v ∨ w = r v := by
    change w ∈ K.neighborSet v ↔ _
    rw [hrK]
    simp
  have rAdj (v : Fin 12) : K.Adj v (r v) := (hAdj _ _).mpr (Or.inr rfl)
  have hr : Function.Involutive r := by
    intro v
    rcases (hAdj _ _).mp (rAdj v).symm with h | h
    · exact (hrNe v ((congrArg m h).trans (mInv (r v))).symm).elim
    · exact h.symm
  have ha (v : Fin 12) : (cycleGraph 12).Adj v (r v) ∨ n v = r v := by
    have h := K.adj_sub (rAdj v)
    change (cycleGraph 12).Adj v (r v) ∨ m v = r v ∨ n v = r v at h
    exact h.elim Or.inl (fun h => Or.inr (h.resolve_left (hrNe v).symm))
  obtain ⟨S, h4, h2, hS⟩ := findCut r hr ha
  let vert (i : Fin 12) : K.verts := ⟨i, D.mem_verts_toSubgraph.mpr (hD.mem_support i)⟩
  have closedWalk {x y : K.verts} (w : K.coe.Walk x y) : x.1 ∈ S → y.1 ∈ S := by
    induction w with
    | nil => exact id
    | @cons x y z h p ih =>
      intro hx
      apply ih
      rcases (hAdj x.1 y.1).mp h with e | e
      · rw [e]
        exact (hS _ hx).1
      · rw [e]
        exact (hS _ hx).2
  obtain ⟨p⟩ := D.toSubgraph_connected (vert 4) (vert 2)
  exact h2 (closedWalk p h4)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346399.main) := by
  intro h
  obtain ⟨_, D, hD, hm⟩ :=
    h (Fin 12) G 0 C M N cHam mPerfect nPerfect m_n_disjoint all_chords
  exact noHam D hD hm
