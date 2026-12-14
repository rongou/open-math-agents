import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Minimal
import Mathlib.Tactic
import Mathlib.Tactic.Push

/-! The finite certificate for a pair of marked vertices at distance 8. -/

namespace W402.BitParallelReach

private def units : Nat := 0x100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001

private def highBits : Nat := 0x20000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000

private def lowBits : Nat := 0x1fffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff

private def gather : Nat := 0x1000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001

/-- Bit u is set exactly when row u meets the frontier, for graphs on at most 21 vertices. -/
def step (packed frontier : Nat) : Nat :=
  let hits := packed &&& ((frontier &&& 2097151) * units)
  let flags := ((hits + lowBits) &&& highBits) >>> 21
  ((flags * gather) >>> 420) &&& 2097151

/-- Each 21-bit field records the previous recurrence at one exact path length. -/
def extend (packed allowed : Nat) : Nat → Nat → Nat
  | 0, frontier => frontier
  | remaining+1, frontier =>
    frontier ||| (extend packed allowed remaining (step packed frontier &&& allowed) <<< 21)

def layers (packed pivot depth : Nat) : Nat :=
  let origin := 1 <<< pivot
  extend packed (2097151 ^^^ origin) depth origin

def layer (table depth : Nat) : Nat :=
  (table >>> (21 * depth)) &&& 2097151

/-- Visit selected vertices in increasing order, returning the first witness. -/
private def firstVertex (visit : Nat → Option (List Nat)) : Nat → Nat → Option (List Nat)
  | 0, _ => none
  | fuel+1, candidates =>
    if candidates = 0 then none
    else
      let rest := candidates &&& (candidates-1)
      let vertex := (candidates-rest).log2
      match visit vertex with
      | some answer => some answer
      | none => firstVertex visit fuel rest

structure Cache where
  rows : Nat
  reach : Nat

/-- Search through admissible unvisited neighbors in increasing order. The list in
the accumulator is already oriented from the latest vertex toward the start. -/
def seek (cache : Cache) (pivot : Nat) : Nat → Nat → Nat → List Nat → Option (List Nat)
  | 0, u, _, reversed =>
    if ((cache.rows >>> (22*u)) &&& 2097151).testBit pivot then some (pivot::reversed) else none
  | remaining+1, u, used, reversed =>
    let neighbors := (cache.rows >>> (22*u)) &&& 2097151
    let candidates := neighbors &&& layer cache.reach (remaining+1) &&& (2097151 ^^^ used)
    firstVertex (fun v => seek cache pivot remaining v (used ||| (1 <<< v)) (v::reversed))
      21 candidates

def search (cache : Cache) (pivot neighbor steps : Nat) : Option (List Nat) :=
  seek cache pivot steps neighbor (1 <<< neighbor) [neighbor]

end W402.BitParallelReach

namespace W402.BitTriangle

private def units : Nat := 0x100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001

private def copies : Nat := 0x1000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001

/-- Reflect the triangular edge field into its full symmetric adjacency matrix. -/
def adjacency (graph : Nat) : Nat → Nat
  | 0 => 0
  | u+1 =>
    let row := (graph >>> (u*(u-1)/2)) &&& ((1 <<< u)-1)
    let column := (row * copies) &&& units
    adjacency graph u ||| (row <<< (22*u)) ||| (column <<< u)

/-- List the selected bits in increasing order. The graph representation uses at
most 21 bits in each row, so 21 steps suffice. -/
def vertices : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, mask =>
    if mask = 0 then []
    else
      let rest := mask &&& (mask-1)
      (mask-rest).log2 :: vertices fuel rest

def neighbors (rows u : Nat) : List Nat :=
  vertices 21 ((rows >>> (22*u)) &&& 2097151)

def neighborhoods (order rows : Nat) : Array (List Nat) :=
  ((List.range order).map (neighbors rows)).toArray

def cache (rows pivot depth : Nat) : BitParallelReach.Cache :=
  ⟨rows,BitParallelReach.layers rows pivot depth⟩

end W402.BitTriangle

namespace Erdos64BoundedCycles

open SimpleGraph

abbrev EdgeList := List (ℕ × ℕ)

def name {V : Type*} (xs : List V) (fallback : V) (i : ℕ) : V := (xs[i]?).getD fallback

theorem name_at {V : Type*} (xs : List V) (a : V) {i : ℕ} (hi : i < xs.length) :
    name xs a i = xs[i] := by
  have eq : xs[i]? = some xs[i] := List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
  exact congrArg (fun o : Option V => o.getD a) eq

theorem index_of_mem {V : Type*} (xs : List V) (a : V) {w : V} (hw : w ∈ xs) :
    ∃ i < xs.length, name xs a i = w := by
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem hw
  exact ⟨i, hi, (name_at xs a hi).trans eq⟩

def required (i : ℕ) : ℕ := if i < 2 then 2 else 3

structure Placement {V : Type*} (G : SimpleGraph V) (a b : V) (xs : List V)
    (n : ℕ) (edges : EdgeList) : Prop where
  size : xs.length = n
  distinct : xs.Nodup
  pair : xs.take 2 = [a,b]
  edges_hold : ∀ e ∈ edges, e.1 < n ∧ e.2 < n ∧ G.Adj (name xs a e.1) (name xs a e.2)

theorem placement_degree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (floor : ∀ x, 2 ≤ G.degree x) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    {xs : List V} {n : ℕ} {E : EdgeList} (s : Placement G a b xs n E) (i : ℕ) (hi : i < n) :
    required i ≤ G.degree (name xs a i) := by
  by_cases small : i < 2
  · simpa [required, small] using floor (name xs a i)
  · rw [required, if_neg small]
    cases xs with
    | nil => have bad := s.pair; simp at bad
    | cons u us =>
      cases us with
      | nil => have bad := s.pair; simp at bad
      | cons v rest =>
        have pair := s.pair
        simp at pair
        have inRange : i < (u :: v :: rest).length := s.size.symm ▸ hi
        let f := (u :: v :: rest).get
        have injective := s.distinct.injective_get
        have left (j : Fin (u :: v :: rest).length) (h : i ≠ j.val) :
            name (u :: v :: rest) a i ≠ f j := by
          intro eq
          have eq' : f ⟨i, inRange⟩ = f j := by
            simpa only [f, name_at _ _ inRange, List.get_eq_getElem] using eq
          exact h (congrArg Fin.val (injective eq'))
        apply ordinary
        · exact fun eq => left ⟨0, by simp⟩ (by change i ≠ 0; omega) (eq.trans pair.1.symm)
        · exact fun eq => left ⟨1, by simp⟩ (by change i ≠ 1; omega) (eq.trans pair.2.symm)

theorem name_append {V : Type*} (xs : List V) (a w : V) {j : ℕ} (hj : j < xs.length) :
    name (xs ++ [w]) a j = name xs a j := by simp only [name, List.getElem?_append_left hj]

theorem name_fresh {V : Type*} (xs : List V) (a w : V) :
    name (xs ++ [w]) a xs.length = w := by simp [name]

theorem resolve_row {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (floor : ∀ x, 2 ≤ G.degree x) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    {bound n i : ℕ} (cap : Fintype.card V ≤ bound) {E : EdgeList} {xs : List V}
    (s : Placement G a b xs n E) (hi : i < n) (seen : List ℕ) (few : seen.length < required i)
    (old : ∀ j < n, j ≠ i → j ∉ seen → Placement G a b xs n ((i,j)::E) → False)
    (fresh : n < bound → ∀ ys, Placement G a b ys (n+1) ((i,n)::E) → False) : False := by
  let f := name xs a
  have short : (seen.map f).length < G.degree (f i) := by
    rw [List.length_map]
    exact lt_of_lt_of_le few (placement_degree G floor ordinary s i hi)
  rcases grow_one G (f i) xs (seen.map f) s.distinct short with
    ⟨w, member, edge, unused⟩ | ⟨w, _, edge, _, distinct, space⟩
  · obtain ⟨j, hj, hjw⟩ := index_of_mem xs a member
    have valid : j < n := s.size ▸ hj
    have adj : G.Adj (f i) (f j) := by
      rw [show f j = w from hjw]
      exact edge
    have diff : j ≠ i := by rintro rfl; exact adj.ne rfl
    have unseen : j ∉ seen := fun h => unused (List.mem_map.mpr ⟨j, h, hjw⟩)
    apply old j valid diff unseen
    refine ⟨s.size, s.distinct, s.pair, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | earlier
    · exact ⟨hi, valid, adj⟩
    · exact s.edges_hold e earlier
  · have sz := s.size
    apply fresh (by omega) (xs ++ [w])
    have enough : 2 ≤ xs.length := by
      have eq := congrArg List.length s.pair
      simp only [List.length_take, List.length_cons, List.length_nil] at eq
      omega
    have keep (j : ℕ) (hj : j < n) := name_append xs a w (s.size.symm ▸ hj)
    refine ⟨by simp [s.size], distinct, ?_, ?_⟩
    · simpa [List.take_append, Nat.sub_eq_zero_of_le enough] using s.pair
    · intro e he
      rcases List.mem_cons.mp he with rfl | earlier
      · refine ⟨by omega, by omega, ?_⟩
        change G.Adj (name (xs ++ [w]) a i) (name (xs ++ [w]) a n)
        rw [keep i hi, ← s.size, name_fresh]
        exact edge
      · obtain ⟨h₁,h₂,h⟩ := s.edges_hold e earlier
        exact ⟨by omega, by omega, by rwa [keep e.1 h₁, keep e.2 h₂]⟩

theorem placement_copy {V : Type*} {G : SimpleGraph V} {a b : V} {xs : List V}
    {k : ℕ} {E : EdgeList} (s : Placement G a b xs k E)
    (names : List ℕ) (distinct : names.Nodup) (bound : ∀ i ∈ names, i < k)
    (marks : names.take 2 = [0,1]) (target : EdgeList)
    (edges : ∀ e ∈ target, e.1 < names.length ∧ e.2 < names.length ∧
      G.Adj (name xs a (name names 0 e.1)) (name xs a (name names 0 e.2))) :
    Placement G a b (names.map (name xs a)) names.length target := by
  let f := name xs a
  have at_index (j : ℕ) (hj : j < names.length) :
      name (names.map f) a j = f (name names 0 j) := by
    have hr : j < (names.map f).length := by simpa using hj
    rw [name_at (names.map f) a hr, name_at names 0 hj, List.getElem_map]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ distinct
    intro u v hu hv diff eq
    have ub : u < xs.length := s.size.symm ▸ bound u hu
    have vb : v < xs.length := s.size.symm ▸ bound v hv
    have same : xs.get ⟨u,ub⟩ = xs.get ⟨v,vb⟩ := by
      simpa only [f, name_at xs a ub, name_at xs a vb, List.get_eq_getElem] using eq
    exact diff (congrArg Fin.val (s.distinct.injective_get same))
  · have pair := s.pair
    have takes (ys : List ℕ) : (ys.map f).take 2 = (ys.take 2).map f := by
      cases ys with
      | nil => rfl
      | cons u tail => cases tail <;> rfl
    rw [takes, marks]
    cases xs with
    | nil => simp at pair
    | cons u tail =>
      cases tail with
      | nil => simp at pair
      | cons v tail => simpa [f, name] using pair
  · intro e he
    obtain ⟨u,v,adj⟩ := edges e he
    exact ⟨u,v, by rwa [at_index e.1 u, at_index e.2 v]⟩

def edgeBit (E : EdgeList) (i j : ℕ) : Bool := E.contains (i,j) || E.contains (j,i)

theorem edgeBit_sound {V : Type*} {G : SimpleGraph V} {a b : V} {xs : List V} {k : ℕ}
    {E : EdgeList} (s : Placement G a b xs k E) {i j : ℕ} (h : edgeBit E i j) :
    G.Adj (name xs a i) (name xs a j) := by
  have e : (i,j) ∈ E ∨ (j,i) ∈ E := by simpa [edgeBit] using h
  rcases e with e | e
  · exact (s.edges_hold _ e).2.2
  · exact (s.edges_hold _ e).2.2.symm

def closed (k : ℕ) (E : EdgeList) (i j : ℕ) (p : List ℕ) : Bool :=
  decide (p.length = 4 ∨ p.length = 8 ∨ p.length = 16) && decide p.Nodup &&
  p.all (fun t => decide (t < k)) && decide (p.IsChain (fun u v => edgeBit E u v = true)) &&
  decide (p.head? = some i) && decide (p.getLast? = some j) && edgeBit E j i

abbrev Dyadic {V : Type*} (G : SimpleGraph V) := ∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G

theorem closed_sound {V : Type*} {G : SimpleGraph V} {a b : V} {xs : List V} {k : ℕ}
    {E : EdgeList} (s : Placement G a b xs k E) {i j : ℕ} (p : List ℕ) (h : closed k E i j p) :
    Dyadic G := by
  simp only [closed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨len, distinct⟩, bound⟩, chain⟩, first⟩, last⟩, endEdge⟩ := h
  have nonempty : p ≠ [] := by intro eq; simp [eq] at len
  have hfirst : p.head nonempty = i := by simpa [List.head?_eq_some_head nonempty] using first
  have hlast : p.getLast nonempty = j := by simpa [List.getLast?_eq_some_getLast nonempty] using last
  let f := name xs a
  have mapped : (p.map f).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ distinct
    intro u v hu hv different eq
    have ub : u < xs.length := s.size.symm ▸ bound u hu
    have vb : v < xs.length := s.size.symm ▸ bound v hv
    have same : xs.get ⟨u, ub⟩ = xs.get ⟨v, vb⟩ := by
      simpa only [f, name_at xs a ub, name_at xs a vb, List.get_eq_getElem] using eq
    exact different (congrArg Fin.val (s.distinct.injective_get same))
  have ring := cycle_of_ring G (p.map f) (by rw [List.length_map]; omega) mapped
    ((List.isChain_map f).mpr (chain.imp (fun _ _ e => edgeBit_sound s e)))
    (fun hne => by
      simpa only [List.getLast_map, List.head_map, hfirst, hlast] using edgeBit_sound s endEdge)
  rw [List.length_map] at ring
  rcases len with L | L | L
  · rw [L] at ring
    exact ⟨2, by decide, ring⟩
  · rw [L] at ring
    exact ⟨3, by decide, ring⟩
  · rw [L] at ring
    exact ⟨4, by decide, ring⟩

inductive Outcome where
  | ring (first last : ℕ) (vertices : List ℕ)
  | previous (index : ℕ)
  | copy (index : ℕ) (names : List ℕ)
  deriving Inhabited

structure SearchRow where
  order : ℕ
  edges : EdgeList
  pivot : ℕ
  seen : List ℕ
  outcomes : List Outcome
  deriving Inhabited

def checkedCopy (k : ℕ) (E : EdgeList) (child : SearchRow) (names : List ℕ) : Bool :=
  decide (names.length = child.order ∧ names.take 2 = [0,1] ∧ names.Nodup) &&
  names.all (fun i => decide (i < k)) && child.edges.all fun e =>
    decide (e.1 < names.length ∧ e.2 < names.length) &&
      edgeBit E (name names 0 e.1) (name names 0 e.2)

theorem checkedCopy_sound {V : Type*} {G : SimpleGraph V} {a b : V} {xs : List V}
    {k : ℕ} {E : EdgeList} (s : Placement G a b xs k E) (child : SearchRow)
    (names : List ℕ) (pass : checkedCopy k E child names) :
    ∃ ys, Placement G a b ys child.order child.edges := by
  simp only [checkedCopy, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at pass
  obtain ⟨⟨⟨size,marks,distinct⟩,bound⟩,links⟩ := pass
  refine ⟨names.map (name xs a), ?_⟩
  rw [← size]
  apply placement_copy s names distinct bound marks child.edges
  intro e he
  obtain ⟨⟨u,v⟩,linked⟩ := links e he
  exact ⟨u,v,edgeBit_sound s linked⟩

def actionValid (db : ℕ → SearchRow) (idx k : ℕ) (E : EdgeList) : Outcome → Bool
  | .ring i j p => closed k E i j p
  | .copy c names => decide (c < idx) && checkedCopy k E (db c) names
  | .previous c =>
    decide (c < idx ∧ (db c).order = k) && (db c).edges.all fun e =>
      decide (e.1 < k ∧ e.2 < k) && edgeBit E e.1 e.2

def SearchRow.action (r : SearchRow) (j : ℕ) : Outcome := r.outcomes[j]?.getD (.ring 0 0 [])

def pathLabel (d j : ℕ) : ℕ :=
  if j = 0 then 0 else if j = d then 1 else j+1

def pathPosition (d name : ℕ) : ℕ :=
  if name = 0 then 0 else if name = 1 then d else name-1

theorem position_label (d j : ℕ) :
    pathPosition d (pathLabel d j) = j := by
  by_cases start : j = 0
  · simp [pathLabel,pathPosition,start]
  by_cases finish : j = d
  · subst j
    simp [pathLabel,pathPosition,start]
  · simp [pathLabel,pathPosition,start,finish]

theorem label_position {d name : ℕ} (positive : 0 < d) (bound : name ≤ d) :
    pathLabel d (pathPosition d name) = name := by
  by_cases start : name = 0
  · simp [pathLabel,pathPosition,start]
  by_cases last : name = 1
  · simp [pathLabel,pathPosition,last,positive.ne']
  · have first : name-1 ≠ 0 := by omega
    have final : name-1 ≠ d := by omega
    simp [pathLabel,pathPosition,start,last,first,final]
    omega

theorem position_le {d name : ℕ} (bound : name ≤ d) : pathPosition d name ≤ d := by
  unfold pathPosition
  split <;> first | omega | split <;> omega

def namedPathEdges (d : ℕ) : EdgeList :=
  (List.range d).map fun j => (pathLabel d j,pathLabel d (j+1))

theorem named_path_embedding {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (geod : p.length = G.dist a b) (positive : 0 < p.length) :
    Function.Injective (fun i : Fin (p.length+1) => p.getVert (pathPosition p.length i.val)) := by
  intro i j eq
  have hi : i.val ≤ p.length := by have := i.isLt; omega
  have hj : j.val ≤ p.length := by have := j.isLt; omega
  have ranks := congrArg (G.dist a) eq
  rw [geodesic_position p geod _ (position_le hi),geodesic_position p geod _ (position_le hj)] at ranks
  have labels := congrArg (pathLabel p.length) ranks
  rw [label_position positive hi,label_position positive hj] at labels
  exact Fin.ext labels

def followsTo (E : EdgeList) (last : ℕ) : ℕ → List ℕ → Bool
  | u, [] => u == last
  | u, v :: tail => edgeBit E u v && followsTo E last v tail

def shortcutOK (E : EdgeList) (d : ℕ) (tail : List ℕ) : Bool :=
  decide (tail.length < d) && followsTo E 1 0 tail

theorem follows_walk {V : Type*} (G : SimpleGraph V) (f : ℕ → V) (E : EdgeList)
    (edges : ∀ u v, edgeBit E u v = true → G.Adj (f u) (f v)) (last : ℕ) (tail : List ℕ)
    (u : ℕ) (ok : followsTo E last u tail = true) :
    ∃ w : G.Walk (f u) (f last), w.length = tail.length := by
  induction tail generalizing u with
  | nil =>
    have eq : u = last := by simpa [followsTo] using ok
    subst u
    exact ⟨.nil,rfl⟩
  | cons v tail ih =>
    simp only [followsTo, Bool.and_eq_true] at ok
    obtain ⟨w,length⟩ := ih v ok.2
    refine ⟨.cons (edges _ _ ok.1) w,?_⟩
    simp [length]

theorem shortcut_impossible {V : Type*} (G : SimpleGraph V) (f : ℕ → V) (E : EdgeList)
    (d : ℕ) (tail : List ℕ) (distance : d ≤ G.dist (f 0) (f 1))
    (edges : ∀ u v, edgeBit E u v = true → G.Adj (f u) (f v))
    (ok : shortcutOK E d tail = true) : False := by
  simp only [shortcutOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  have less := ok.1
  obtain ⟨w,length⟩ := follows_walk G f E edges 1 tail 0 ok.2
  have bound := SimpleGraph.dist_le (G := G) w
  rw [length] at bound
  omega

theorem placement_names {V : Type*} {G : SimpleGraph V} {a b : V} {xs : List V}
    {k : ℕ} {E : EdgeList} (s : Placement G a b xs k E) :
    name xs a 0 = a ∧ name xs a 1 = b := by
  have marks := s.pair
  cases xs with
  | nil => simp at marks
  | cons u tail =>
    cases tail with
    | nil => simp at marks
    | cons v rest => simpa [name] using marks

def guardedRowValid (db : ℕ → SearchRow) (guard : ℕ → ℕ → ℕ → EdgeList → Bool) (bound idx : ℕ) : Bool :=
  let r := db idx
  decide (r.pivot < r.order ∧ r.seen.length < required r.pivot) &&
  (List.range r.order).all (fun j => decide (j = r.pivot ∨ j ∈ r.seen) ||
    (guard idx j r.order ((r.pivot,j)::r.edges) || actionValid db idx r.order ((r.pivot,j)::r.edges) (r.action j))) &&
  (decide (bound ≤ r.order) ||
    (guard idx r.order (r.order+1) ((r.pivot,r.order)::r.edges) || actionValid db idx (r.order+1) ((r.pivot,r.order)::r.edges) (r.action r.order)))

theorem guarded_row_sound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (floor : ∀ x, 2 ≤ G.degree x) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    {bound : ℕ} (cap : Fintype.card V ≤ bound) (db : ℕ → SearchRow) (guard : ℕ → ℕ → ℕ → EdgeList → Bool) (total : ℕ)
    (impossible : ∀ i j k E xs, Placement G a b xs k E → guard i j k E = true → False)
    (checked : ∀ i : Fin total, guardedRowValid db guard bound i = true) (none : ¬ Dyadic G) :
    ∀ i < total, ∀ xs, Placement G a b xs (db i).order (db i).edges → False := by
  intro i
  refine Nat.strong_induction_on i ?_
  intro i ih hi xs place
  let r := db i
  have good := checked ⟨i,hi⟩
  change ((decide (r.pivot < r.order ∧ r.seen.length < required r.pivot) &&
    (List.range r.order).all (fun j => decide (j = r.pivot ∨ j ∈ r.seen) ||
      (guard i j r.order ((r.pivot,j)::r.edges) || actionValid db i r.order ((r.pivot,j)::r.edges) (r.action j)))) &&
    (decide (bound ≤ r.order) ||
      (guard i r.order (r.order+1) ((r.pivot,r.order)::r.edges) || actionValid db i (r.order+1) ((r.pivot,r.order)::r.edges) (r.action r.order)))) = true at good
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at good
  obtain ⟨⟨⟨hp,hfew⟩,old⟩,fresh⟩ := good
  have act {k : ℕ} {E : EdgeList} {ys : List V} (s : Placement G a b ys k E)
      (out : Outcome) (pass : actionValid db i k E out = true) : False := by
    cases out with
    | ring u v p => exact none (closed_sound s p pass)
    | copy child names =>
      simp only [actionValid, Bool.and_eq_true, decide_eq_true_eq] at pass
      obtain ⟨ys, childPlace⟩ := checkedCopy_sound s (db child) names pass.2
      exact ih child pass.1 (lt_trans pass.1 hi) ys childPlace
    | previous child =>
      simp only [actionValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at pass
      obtain ⟨⟨lt, size⟩, links⟩ := pass
      apply ih child lt (lt_trans lt hi) ys
      rw [size]
      refine ⟨s.size, s.distinct, s.pair, ?_⟩
      intro e he
      obtain ⟨⟨u,v⟩,adj⟩ := links e he
      exact ⟨u, v, edgeBit_sound s adj⟩
  apply resolve_row G floor ordinary cap place hp r.seen hfew
  · intro j hj diff unused next
    have checkedOld := old j (List.mem_range.mpr hj)
    rcases checkedOld.resolve_left (by simp [diff,unused]) with excluded | pass
    · exact impossible i j _ _ _ next excluded
    · exact act next _ pass
  · intro room ys next
    rcases fresh.resolve_left (Nat.not_le_of_lt room) with excluded | pass
    · exact impossible i r.order _ _ _ next excluded
    · exact act next _ pass

theorem route_guard_sound {V : Type*} {G : SimpleGraph V} {a b : V}
    {xs : List V} {k d : ℕ} {E : EdgeList} (place : Placement G a b xs k E)
    (geodesic : d ≤ G.dist a b) (tail : List ℕ) (ok : shortcutOK E d tail = true) : False := by
  let f := name xs a
  have names := placement_names place
  have bound : d ≤ G.dist (f 0) (f 1) := by simpa only [f,names.1,names.2] using geodesic
  exact shortcut_impossible G f E d tail bound (fun _ _ => edgeBit_sound place) ok

theorem pathLabel_le {d j : ℕ} (bound : j ≤ d) : pathLabel d j ≤ d := by
  unfold pathLabel
  split <;> first | omega | split <;> omega

theorem geodesic_placement {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (geod : p.length = G.dist a b) (positive : 0 < p.length) :
    ∃ xs, Placement G a b xs (p.length+1) (namedPathEdges p.length) := by
  let f : Fin (p.length+1) → V := fun i => p.getVert (pathPosition p.length i.val)
  let xs := List.ofFn f
  have size : xs.length = p.length+1 := by simp [xs]
  have atName (i : ℕ) (hi : i ≤ p.length) :
      name xs a i = p.getVert (pathPosition p.length i) := by
    have room : i < xs.length := by omega
    rw [name_at xs a room]
    simp only [xs,List.getElem_ofFn,f]
  refine ⟨xs,size,?_,?_,?_⟩
  · apply List.nodup_iff_injective_getElem.mpr
    intro i j eq
    have hi : i.val < p.length+1 := size ▸ i.isLt
    have hj : j.val < p.length+1 := size ▸ j.isLt
    have step : f ⟨i.val,hi⟩ = f ⟨j.val,hj⟩ := by simpa only [xs,List.getElem_ofFn] using eq
    have equal := named_path_embedding p geod positive step
    exact Fin.ext (congrArg (fun t : Fin (p.length+1) => t.val) equal)
  · apply List.ext_getElem
    · simp [size]
      omega
    · intro i h₁ h₂
      have range : i < 2 := by simpa using h₂
      have ends := walk_end_positions p
      have h : i = 0 ∨ i = 1 := by omega
      rcases h with rfl | rfl <;> simp [xs,f,pathPosition,ends.1,ends.2]
  · intro e he
    obtain ⟨i,inRange,eq⟩ := List.mem_map.mp he
    have hi := List.mem_range.mp inRange
    subst e
    have lo := pathLabel_le hi.le
    have up := pathLabel_le (show i+1 ≤ p.length by omega)
    refine ⟨by simpa using Nat.lt_succ_of_le lo,by simpa using Nat.lt_succ_of_le up,?_⟩
    change G.Adj (name xs a (pathLabel p.length i)) (name xs a (pathLabel p.length (i+1)))
    rw [atName _ lo,atName _ up,position_label,position_label]
    exact p.adj_getVert_succ hi

inductive MetricWitness where
  | none
  | route (tail : List ℕ)
  | crowd (mark u v w : ℕ)
  deriving Inhabited

def crowdOK (E : EdgeList) (k m u v w : ℕ) : Bool :=
  decide (m < 2 ∧ u < k ∧ v < k ∧ w < k ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w) &&
    edgeBit E m u && edgeBit E m v && edgeBit E m w

def metricOK (d k : ℕ) (E : EdgeList) : MetricWitness → Bool
  | .none => false
  | .route tail => shortcutOK E d tail
  | .crowd m u v w => crowdOK E k m u v w

theorem placement_name_injective {V : Type*} {G : SimpleGraph V} {a b : V} {xs : List V}
    {k : ℕ} {E : EdgeList} (s : Placement G a b xs k E) {i j : ℕ} (hi : i < k) (hj : j < k)
    (eq : name xs a i = name xs a j) : i = j := by
  have ib : i < xs.length := s.size.symm ▸ hi
  have jb : j < xs.length := s.size.symm ▸ hj
  have same : xs.get ⟨i,ib⟩ = xs.get ⟨j,jb⟩ := by
    simpa only [name_at xs a ib,name_at xs a jb,List.get_eq_getElem] using eq
  exact congrArg Fin.val (s.distinct.injective_get same)

theorem crowded_mark_impossible {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {k : ℕ} {E : EdgeList} (s : Placement G a b xs k E)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2) {m u v w : ℕ}
    (good : crowdOK E k m u v w = true) : False := by
  classical
  simp only [crowdOK,Bool.and_eq_true,decide_eq_true_eq] at good
  obtain ⟨⟨⟨⟨mark,hu,hv,hw,uv,uw,vw⟩,mu⟩,mv⟩,mw⟩ := good
  let f := name xs a
  have names := placement_names s
  have thin : G.degree (f m) ≤ 2 := by
    have which : m = 0 ∨ m = 1 := by omega
    rcases which with rfl | rfl
    · change G.degree (name xs a 0) ≤ 2
      rw [names.1]
      exact atA
    · change G.degree (name xs a 1) ≤ 2
      rw [names.2]
      exact atB
  have uv' : f u ≠ f v := fun eq => uv (placement_name_injective s hu hv eq)
  have uw' : f u ≠ f w := fun eq => uw (placement_name_injective s hu hw eq)
  have vw' : f v ≠ f w := fun eq => vw (placement_name_injective s hv hw eq)
  let T : Finset V := {f u,f v,f w}
  have count : T.card = 3 := by simp [T,uv',uw',vw']
  have incl : T ⊆ G.neighborFinset (f m) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | other
    · exact (G.mem_neighborFinset _ _).mpr (edgeBit_sound s mu)
    rcases Finset.mem_insert.mp other with rfl | last
    · exact (G.mem_neighborFinset _ _).mpr (edgeBit_sound s mv)
    · rw [Finset.mem_singleton.mp last]
      exact (G.mem_neighborFinset _ _).mpr (edgeBit_sound s mw)
  have bound := Finset.card_le_card incl
  rw [count,SimpleGraph.card_neighborFinset_eq_degree] at bound
  omega

def fullNeighborOK (E : EdgeList) (k m center u v w z : ℕ) : Bool :=
  decide (m < 2 ∧ center < k ∧ u < v ∧ v < w ∧ w < z ∧ z < k) &&
    edgeBit E m center && edgeBit E center u && edgeBit E center v &&
    edgeBit E center w && edgeBit E center z

theorem full_neighbor_impossible {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {k : ℕ} {E : EdgeList} (s : Placement G a b xs k E)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) {m center u v w z : ℕ}
    (valid : fullNeighborOK E k m center u v w z = true) : False := by
  classical
  simp only [fullNeighborOK,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨⟨⟨hm,hc,hu,hv,hw,hz⟩,touch⟩,atU⟩,atV⟩,atW⟩,atZ⟩ := valid
  let f := name xs a
  have names := placement_names s
  have edge : G.Adj (name xs a m) (f center) := edgeBit_sound s touch
  have thin : G.degree (f center) = 3 := by
    apply near
    have casesM : m = 0 ∨ m = 1 := by omega
    rcases casesM with rfl | rfl
    · rw [names.1] at edge
      exact Or.inl edge
    · rw [names.2] at edge
      exact Or.inr edge
  have differ {i j : ℕ} (hi : i < k) (hj : j < k) (ij : i < j) : f i ≠ f j :=
    fun eq => ij.ne (placement_name_injective s hi hj eq)
  have uv := differ (by omega : u < k) (by omega : v < k) hu
  have uw := differ (by omega : u < k) (by omega : w < k) (by omega : u < w)
  have uz := differ (by omega : u < k) hz (by omega : u < z)
  have vw := differ (by omega : v < k) (by omega : w < k) hv
  have vz := differ (by omega : v < k) hz (by omega : v < z)
  have wz := differ (by omega : w < k) hz hw
  let T : Finset V := {f u,f v,f w,f z}
  have count : T.card = 4 := by simp [T,uv,uw,uz,vw,vz,wz]
  have all : T ⊆ G.neighborFinset (f center) := by
    intro y hy
    have member : y = f u ∨ y = f v ∨ y = f w ∨ y = f z := by simpa [T] using hy
    rcases member with rfl | rfl | rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr (edgeBit_sound s atU)
    · exact (G.mem_neighborFinset _ _).mpr (edgeBit_sound s atV)
    · exact (G.mem_neighborFinset _ _).mpr (edgeBit_sound s atW)
    · exact (G.mem_neighborFinset _ _).mpr (edgeBit_sound s atZ)
  have bound := Finset.card_le_card all
  rw [count,SimpleGraph.card_neighborFinset_eq_degree,thin] at bound
  omega

inductive LocalWitness where
  | ordinary (check : MetricWitness)
  | full (m center u v w z : ℕ)
  deriving Inhabited

def localOK (d k : ℕ) (E : EdgeList) : LocalWitness → Bool
  | .ordinary w => metricOK d k E w
  | .full m c u v w z => fullNeighborOK E k m c u v w z

theorem local_search_conclude {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {d bound total root : ℕ} (connected : G.Connected) (positive : 0 < d)
    (distance : G.dist a b = d) (cap : Fintype.card V ≤ bound)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (db : ℕ → SearchRow) (advice : ℕ → ℕ → LocalWitness) (labels : List ℕ) (within : root < total)
    (start : checkedCopy (d+1) (namedPathEdges d) (db root) labels = true)
    (verified : ∀ i : Fin total, guardedRowValid db
      (fun row j k E => localOK d k E (advice row j)) bound i = true) : Dyadic G := by
  obtain ⟨p,_,geod⟩ := connected.exists_path_of_dist a b
  have len := geod.trans distance
  obtain ⟨xs,placed⟩ := geodesic_placement p geod (by omega)
  rw [len] at placed
  obtain ⟨ys,ready⟩ := checkedCopy_sound placed (db root) labels start
  by_contra none
  apply guarded_row_sound G floor ordinary cap db _ total _ verified none root within ys ready
  intro i j k E zs state pass
  cases thing : advice i j with
  | full m c u v w z =>
    rw [thing] at pass
    exact full_neighbor_impossible G state near pass
  | ordinary w =>
    rw [thing] at pass
    cases w with
    | none => simp [localOK,metricOK] at pass
    | route route => exact route_guard_sound state distance.ge route pass
    | crowd m u v w => exact crowded_mark_impossible G state atA atB pass

def belowMask (mask n : ℕ) : List ℕ :=
  (List.range n).filter fun j => mask.testBit j

def triangularIndex (a b : ℕ) : ℕ := a*(a-1)/2+b

def unpackEdges (mask n : ℕ) : EdgeList :=
  (List.range n).flatMap fun a =>
    ((List.range a).filter fun b => mask.testBit (triangularIndex a b)).map fun b => (a,b)

def unpackImages : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | left+1, j, mask, digits =>
    if mask % 2 = 0 then j :: unpackImages left (j+1) (mask/2) digits
    else digits%32 :: unpackImages left (j+1) (mask/2) (digits/32)

def leadingZeroBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, bits => if bits%2 = 0 then 1+leadingZeroBits fuel (bits/2) else 0

def variableField (bits : ℕ) : ℕ × ℕ :=
  let width := leadingZeroBits 64 bits
  let scale := 2^width
  let data := bits/(2*scale)
  (scale + data%scale - 1,data/scale)

def insertNeighbor (j : ℕ) : List ℕ → List ℕ
  | [] => [j]
  | x::xs =>
    if j < x then j::x::xs else if j = x then x::xs else x::insertNeighbor j xs

def saturatedMark (m : ℕ) (neighbors : List ℕ) : Option (Outcome × LocalWitness) :=
  if m < 2 then
    match neighbors with
    | x::y::z::_ => some (.previous 0,.ordinary (.crowd m x y z))
    | _ => none
  else none

def saturatedNeighbor (c : ℕ) (neighbors : List ℕ) : Option (Outcome × LocalWitness) :=
  match neighbors with
  | x::y::z::w::_ =>
    if x < 2 then some (.previous 0,.full x c x y z w) else none
  | _ => none

def squareAcross (old : Array (List ℕ)) (u v : ℕ) : Option (Outcome × LocalWitness) :=
  let nu := old[u]?.getD []
  let nv := old[v]?.getD []
  nu.findSome? fun a =>
    if a = v then none else
    (nv.find? fun b => decide (b ≠ u) && (old[a]?.getD []).contains b).map fun b =>
      (.ring u v [u,a,b,v],.ordinary .none)

def forcedLocal (old : Array (List ℕ)) (u v : ℕ) : Option (Outcome × LocalWitness) :=
  let nu := insertNeighbor v (old[u]?.getD [])
  let nv := insertNeighbor u (old[v]?.getD [])
  saturatedMark u nu <|> saturatedMark v nv <|>
    saturatedNeighbor u nu <|> saturatedNeighbor v nv <|> squareAcross old u v

def maskAdj (n mask u v : ℕ) : Bool :=
  if u < v then decide (v < n) && mask.testBit (triangularIndex v u)
  else if v < u then decide (u < n) && mask.testBit (triangularIndex u v)
  else false

def rankedNeighborPath (neighbors : ℕ → List ℕ) (last : ℕ) :
    ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, reversed => reversed.reverse ++ [last]
  | steps+1, rank, u, reversed =>
    let choices := (neighbors u).filter fun v => decide (v ≠ last ∧ v ∉ reversed)
    let next := choices[rank % choices.length]?.getD 0
    rankedNeighborPath neighbors last steps (rank / choices.length) next (next::reversed)

def extendedNeighbors (old : ℕ → List ℕ) (u v w : ℕ) : List ℕ :=
  if w = u then insertNeighbor v (old w)
  else if w = v then insertNeighbor u (old w)
  else old w

def neighborResidual (idx pivot j : ℕ) (old : ℕ → List ℕ) (bits : ℕ) :
    (Outcome × LocalWitness) × ℕ :=
  if bits%2 = 0 then
    let (rank, rest) := variableField (bits/2)
    ((.ring pivot j (rankedNeighborPath old j 6 rank pivot [pivot]),.ordinary .none),rest)
  else
    let payload := bits/8
    if bits%8 = 3 then
      let (rank, rest) := variableField payload
      ((.ring pivot j (rankedNeighborPath old j 14 rank pivot [pivot]),.ordinary .none),rest)
    else if bits%8 = 7 then
      let length := payload%32
      let (rank, rest) := variableField (payload/32)
      let route := rankedNeighborPath (extendedNeighbors old pivot j) 1 (length-2) rank 0 [0]
      ((.previous 0,.ordinary (.route route.tail)),rest)
    else
      let (delta, rest) := variableField payload
      let child := idx-1-delta
      if bits%8 = 5 then ((.previous child,.ordinary .none),rest)
      else
        let count := rest%32
        let changes := (rest/32)%(2^count)
        let digits := (rest/32)/(2^count)
        let names := unpackImages count 0 changes digits
        let used := (belowMask changes count).length
        ((.copy child names,.ordinary .none),digits/(2^(5*used)))

def widthFor (choices : ℕ) : ℕ :=
  if choices ≤ 1 then 0 else (choices-1).log2 + 1

/-- Packed bit lengths give random access to the sixteen rows in one block. -/
def finiteRowWord (block : ℕ × ℕ) (target : ℕ) : ℕ :=
  let width := block.1%16
  let sizes := block.1/16
  let count := fun i => (sizes/2^(width*i))%2^width
  let offset := (List.range target).foldl (fun pos i => pos + count i) 0
  (block.2/2^offset)%2^(count target)

structure DecodedGraph where
  order : ℕ
  edgeMask : ℕ
  pivot : ℕ
  seen : List ℕ
  neighborhoods : Array (List ℕ)
  residual : ℕ
  matrix : ℕ

def explicitChanges : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count+1, fields => (1 <<< (fields &&& 255)) ||| explicitChanges count (fields >>> 8)

def subsetRowFields (bound basis bits : ℕ) : DecodedGraph :=
  let gap := leadingZeroBits 22 bits
  let n := bound-gap
  let (changes,tail) := variableField (bits/2^(gap+1))
  let width := n*(n-1)/2
  let modulus := 1 <<< (8*changes)
  let delta := explicitChanges changes tail
  let mask := Nat.xor (basis%2^width) delta
  let matrix := W402.BitTriangle.adjacency mask n
  let old := W402.BitTriangle.neighborhoods n matrix
  let eligible := (List.range n).filter fun v =>
    (old[v]?.getD []).length < (if v < 2 then 2 else 3)
  let radix := 2^(widthFor eligible.length)
  let pivot := eligible[(tail/modulus)%radix]?.getD 0
  let rest := (tail/modulus)/radix
  let known := old[pivot]?.getD []
  let slots := if pivot < 2 then 0 else 2-known.length
  let extras := (List.range slots).map fun i => (rest/2^(5*i))%32
  let seen := (List.range n).filter fun v => known.contains v || extras.contains v
  ⟨n,mask,pivot,seen,old,rest/2^(5*slots),matrix⟩

/-- Search from the proposed neighbor toward the fixed pivot. In an undirected
graph the reversed result goes from the pivot to the neighbor, as the cycle
checker requires. All extensions of the current row use the same layers. -/
def reversedClosingPath (layers : W402.BitParallelReach.Cache)
    (pivot neighbor steps : ℕ) : Option (List ℕ) :=
  W402.BitParallelReach.search layers pivot neighbor steps

def sharedRanklessResidual (idx pivot neighbor : ℕ) (old : Array (List ℕ))
    (layers : W402.BitParallelReach.Cache) (bits : ℕ) : (Outcome × LocalWitness) × ℕ :=
  if bits%2 = 0 then
    ((.ring pivot neighbor ((reversedClosingPath layers pivot neighbor 6).getD []),.ordinary .none),bits/2)
  else if bits%8 = 3 then
    ((.ring pivot neighbor ((reversedClosingPath layers pivot neighbor 14).getD []),.ordinary .none),bits/8)
  else neighborResidual idx pivot neighbor (fun u => old[u]?.getD []) bits

def actionsWithResidual (old : Array (List ℕ)) (pivot : ℕ) (seen : List ℕ)
    (residual : ℕ → ℕ → (Outcome × LocalWitness) × ℕ) : ℕ → ℕ → ℕ → List (Outcome × LocalWitness)
  | 0, _, _ => []
  | count+1, j, bits =>
    if j = pivot ∨ j ∈ seen then
      (.previous 0,.ordinary .none)::actionsWithResidual old pivot seen residual count (j+1) bits
    else
      match forcedLocal old pivot j with
      | some action => action::actionsWithResidual old pivot seen residual count (j+1) bits
      | none =>
        let (action,rest) := residual j bits
        action::actionsWithResidual old pivot seen residual count (j+1) rest

def sharedRanklessActions (idx pivot : ℕ) (old : Array (List ℕ))
    (matrix : ℕ) (seen : List ℕ) (count bits : ℕ) : List (Outcome × LocalWitness) :=
  let layers := W402.BitTriangle.cache matrix pivot (if old.size < 16 then 6 else 14)
  actionsWithResidual old pivot seen (fun j => sharedRanklessResidual idx pivot j old layers) count 0 bits

theorem mem_unpacked_edges (mask n a b : ℕ) :
    (a,b) ∈ unpackEdges mask n ↔ a < n ∧ b < a ∧ mask.testBit (triangularIndex a b) = true := by
  unfold unpackEdges
  constructor
  · intro h
    obtain ⟨x,hx,inner⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,equal⟩ := List.mem_map.mp inner
    cases equal
    obtain ⟨range,bit⟩ := List.mem_filter.mp hy
    exact ⟨List.mem_range.mp hx,List.mem_range.mp range,bit⟩
  · rintro ⟨upper,lower,bit⟩
    exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr upper,
      List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨List.mem_range.mpr lower,bit⟩,rfl⟩⟩

theorem edgeBit_unpacked (n mask u v : ℕ) :
    edgeBit (unpackEdges mask n) u v = maskAdj n mask u v := by
  apply sameBool
  by_cases uv : u < v
  · have vu : ¬ v < u := by omega
    simp [edgeBit,maskAdj,mem_unpacked_edges,uv,vu]
  · by_cases vu : v < u
    · simp [edgeBit,maskAdj,mem_unpacked_edges,uv,vu]
    · simp [edgeBit,maskAdj,mem_unpacked_edges,uv,vu]

def augmentedMask (n mask p q u v : ℕ) : Bool :=
  decide ((u,v) = (p,q) ∨ (v,u) = (p,q)) || maskAdj n mask u v

theorem augmentedMask_edges (n mask p q : ℕ) :
    augmentedMask n mask p q = edgeBit ((p,q)::unpackEdges mask n) := by
  funext u v
  apply sameBool
  rw [augmentedMask,← edgeBit_unpacked]
  simp [edgeBit,or_assoc,or_left_comm,or_comm]

def closedWith (k : ℕ) (adj : ℕ → ℕ → Bool) (i j : ℕ) (p : List ℕ) : Bool :=
  decide (p.length = 4 ∨ p.length = 8 ∨ p.length = 16) && decide p.Nodup &&
  p.all (fun t => decide (t < k)) && decide (p.IsChain (fun u v => adj u v = true)) &&
  decide (p.head? = some i) && decide (p.getLast? = some j) && adj j i

def copyWith (k : ℕ) (adj : ℕ → ℕ → Bool) (child : SearchRow) (names : List ℕ) : Bool :=
  decide (names.length = child.order ∧ names.take 2 = [0,1] ∧ names.Nodup) &&
  names.all (fun i => decide (i < k)) && child.edges.all fun e =>
    decide (e.1 < names.length ∧ e.2 < names.length) &&
      adj (name names 0 e.1) (name names 0 e.2)

def actionWith (db : ℕ → SearchRow) (idx k : ℕ) (adj : ℕ → ℕ → Bool) : Outcome → Bool
  | .ring i j p => closedWith k adj i j p
  | .copy c names => decide (c < idx) && copyWith k adj (db c) names
  | .previous c =>
    decide (c < idx ∧ (db c).order = k) && (db c).edges.all fun e =>
      decide (e.1 < k ∧ e.2 < k) && adj e.1 e.2

def crowdWith (adj : ℕ → ℕ → Bool) (k m u v w : ℕ) : Bool :=
  decide (m < 2 ∧ u < k ∧ v < k ∧ w < k ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w) &&
    adj m u && adj m v && adj m w

def followsWith (adj : ℕ → ℕ → Bool) (last : ℕ) : ℕ → List ℕ → Bool
  | u, [] => u == last
  | u, v :: tail => adj u v && followsWith adj last v tail

def shortcutWith (adj : ℕ → ℕ → Bool) (d : ℕ) (tail : List ℕ) : Bool :=
  decide (tail.length < d) && followsWith adj 1 0 tail

def metricWith (d k : ℕ) (adj : ℕ → ℕ → Bool) : MetricWitness → Bool
  | .none => false
  | .route tail => shortcutWith adj d tail
  | .crowd m u v w => crowdWith adj k m u v w

def fullWith (adj : ℕ → ℕ → Bool) (k m center u v w z : ℕ) : Bool :=
  decide (m < 2 ∧ center < k ∧ u < v ∧ v < w ∧ w < z ∧ z < k) &&
    adj m center && adj center u && adj center v &&
    adj center w && adj center z

def localWith (d k : ℕ) (adj : ℕ → ℕ → Bool) : LocalWitness → Bool
  | .ordinary w => metricWith d k adj w
  | .full m c u v w z => fullWith adj k m c u v w z

theorem actionWith_edges (db : ℕ → SearchRow) (idx k : ℕ) (E : EdgeList) (action : Outcome) :
    actionWith db idx k (edgeBit E) action = actionValid db idx k E action := by
  cases action <;> rfl

theorem followsWith_edges (E : EdgeList) (last start : ℕ) (tail : List ℕ) :
    followsWith (edgeBit E) last start tail = followsTo E last start tail := by
  induction tail generalizing start with
  | nil => rfl
  | cons v vs ih => simp only [followsWith,followsTo,ih]

theorem metricWith_edges (d k : ℕ) (E : EdgeList) (w : MetricWitness) :
    metricWith d k (edgeBit E) w = metricOK d k E w := by
  cases w with
  | none => rfl
  | crowd => rfl
  | route tail => simp only [metricWith,metricOK,shortcutWith,shortcutOK,followsWith_edges]

theorem localWith_edges (d k : ℕ) (E : EdgeList) (w : LocalWitness) :
    localWith d k (edgeBit E) w = localOK d k E w := by
  cases w with
  | ordinary w => exact metricWith_edges d k E w
  | full => rfl

private theorem triangularBase_succ (a : ℕ) :
    triangularIndex (a+1) 0 = triangularIndex a 0 + a := by
  simp only [triangularIndex,Nat.add_zero,← Nat.choose_two_right]
  change (a+1).choose (1+1) = a.choose 2 + a
  rw [Nat.choose_succ_succ]
  simp [Nat.add_comm]

private theorem triangularBase_mono {a b : ℕ} (h : a ≤ b) :
    triangularIndex a 0 ≤ triangularIndex b 0 := by
  have product := Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  simp only [triangularIndex,Nat.add_zero]
  omega

private theorem edge_index_lt {a b c : ℕ} (d : ℕ) (lower : b < a) (upper : a < c) :
    triangularIndex a b < triangularIndex c d := by
  have bound := triangularBase_mono (show a+1 ≤ c by omega)
  rw [triangularBase_succ] at bound
  simp only [triangularIndex,Nat.add_zero] at bound ⊢
  omega

theorem edge_index_injective {a b c d : ℕ} (left : b < a) (right : d < c)
    (eq : triangularIndex a b = triangularIndex c d) : a = c ∧ b = d := by
  have first : a = c := by
    rcases lt_trichotomy a c with ac | same | ca
    · exact ((Nat.ne_of_lt (edge_index_lt d left ac)) eq).elim
    · exact same
    · exact ((Nat.ne_of_lt (edge_index_lt b right ca)) eq.symm).elim
  exact ⟨first,by simpa [triangularIndex,first] using eq⟩

def extendedEdgeMask (n mask p q : ℕ) : ℕ :=
  (mask % 2^(triangularIndex n 0)) ||| 2^(triangularIndex (max p q) (min p q))

theorem edge_subset_in_extension {n source child k p q a b : ℕ} (different : p ≠ q)
    (subset : child &&& extendedEdgeMask n source p q = child)
    (edge : (a,b) ∈ unpackEdges child k) :
    edgeBit ((p,q)::unpackEdges source n) a b = true := by
  obtain ⟨_,lower,selected⟩ := (mem_unpacked_edges _ _ _ _).mp edge
  have present : (extendedEdgeMask n source p q).testBit (triangularIndex a b) = true := by
    have point := congrArg (fun w : ℕ => w.testBit (triangularIndex a b)) subset
    simpa only [Nat.testBit_and,selected,Bool.true_and] using point
  have choice : (triangularIndex a b < triangularIndex n 0 ∧
      source.testBit (triangularIndex a b) = true) ∨
      triangularIndex (max p q) (min p q) = triangularIndex a b := by
    simpa [extendedEdgeMask,Nat.testBit_two_pow] using present
  rcases choice with ⟨range,bit⟩ | added
  · have original : a < n := by
      by_contra h
      have cmp := triangularBase_mono (show n ≤ a by omega)
      have step : triangularIndex a 0 ≤ triangularIndex a b := by simp [triangularIndex]
      omega
    have mem := (mem_unpacked_edges source n a b).mpr ⟨original,lower,bit⟩
    simp [edgeBit,mem]
  · by_cases pq : p < q
    · have same := edge_index_injective pq lower (by
        simpa only [max_eq_right pq.le,min_eq_left pq.le] using added)
      rcases same with ⟨rfl,rfl⟩
      simp [edgeBit]
    · have qp : q < p := by omega
      have same := edge_index_injective qp lower (by
        simpa only [max_eq_left qp.le,min_eq_right qp.le] using added)
      rcases same with ⟨rfl,rfl⟩
      simp [edgeBit]

theorem previous_valid_of_masks {db : ℕ → SearchRow} {idx k n source child p q c : ℕ}
    (earlier : c < idx) (order : (db c).order = k) (edges : (db c).edges = unpackEdges child k)
    (different : p ≠ q) (subset : child &&& extendedEdgeMask n source p q = child) :
    actionValid db idx k ((p,q)::unpackEdges source n) (.previous c) = true := by
  simp only [actionValid,decide_eq_true_eq,Bool.and_eq_true,List.all_eq_true]
  refine ⟨⟨earlier,order⟩,?_⟩
  rintro ⟨a,b⟩ edge
  rw [edges] at edge
  obtain ⟨upper,lower,_⟩ := (mem_unpacked_edges _ _ _ _).mp edge
  exact ⟨⟨upper,by omega⟩,edge_subset_in_extension different subset edge⟩

/-- Visit exactly the remaining set bits, from largest to smallest. At zero
fuel the check succeeds only when the mask is already empty. -/
def allSelected (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, mask => decide (mask = 0)
  | fuel+1, mask =>
    if mask = 0 then true
    else test mask.log2 && allSelected test fuel (mask % 2^mask.log2)

theorem allSelected_sound (test : ℕ → Bool) (fuel mask i : ℕ)
    (checked : allSelected test fuel mask = true) (bit : mask.testBit i = true) : test i = true := by
  induction fuel generalizing mask with
  | zero =>
    have empty : mask = 0 := by simpa only [allSelected,decide_eq_true_eq] using checked
    simp [empty] at bit
  | succ fuel ih =>
    by_cases empty : mask = 0
    · simp [empty] at bit
    have valid : test mask.log2 = true ∧ allSelected test fuel (mask % 2^mask.log2) = true := by
      simpa only [allSelected,if_neg empty,Bool.and_eq_true] using checked
    by_cases highest : i = mask.log2
    · simpa only [highest] using valid.1
    have below : i < mask.log2 := by
      have le := (Nat.le_log2 empty).mpr (Nat.ge_two_pow_of_testBit bit)
      omega
    exact ih _ valid.2 (by simp [Nat.testBit_mod_two_pow,below,bit])

def edgeCoordinateWord : ℕ := 0xa4e92a4690a3e8ea368ca2e8aa2688a1e86a1684a0e82a06809ca719c26f9ba6d9b26b9aa699a26799a659926398a61982519424f93a4d9324b92a499224791a459124390a41902308be2e8b62c8ae2a8a62889e268962488e228862083e0e8360c82e0a8260881e068160480e02806007b9ed7b1eb7a9e97a1e7799e5791e3789e1781cd731cb729c9721c7719c5711c3709c1701ac6adaa6a5a869da6695a468da2685a062d8a6258861d866158460d82605805a9695a16759965591635896158149521475194551143509415012849d264952448d224852041d064150440d0240500398e5390e3388e1380c5310c3308c1300a428ca2284a020c8220480188611804110020

def edgeAt (i : ℕ) : ℕ × ℕ :=
  let entry := (edgeCoordinateWord >>> (10*i)) &&& 1023
  (entry >>> 5,entry &&& 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coordinates_at_index : ∀ a : Fin 21, ∀ b : Fin a.val,
    edgeAt (triangularIndex a b) = (a.val,b.val) := by
  decide +kernel

def sparseCopy (k : ℕ) (adj : ℕ → ℕ → Bool) (order mask : ℕ) (names : List ℕ) : Bool :=
  decide (order ≤ 21 ∧ names.length = order ∧ names.take 2 = [0,1] ∧ names.Nodup) &&
  names.all (fun v => decide (v < k)) &&
  allSelected (fun i =>
    let e := edgeAt i
    decide (e.1 < names.length ∧ e.2 < names.length) &&
      adj (name names 0 e.1) (name names 0 e.2)) 210 mask

theorem sparseCopy_sound (k mask : ℕ) (adj : ℕ → ℕ → Bool) (child : SearchRow) (names : List ℕ)
    (encoded : child.edges = unpackEdges mask child.order)
    (checked : sparseCopy k adj child.order mask names = true) :
    copyWith k adj child names = true := by
  simp only [sparseCopy,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨size,length,marks,distinct⟩,inside⟩,selected⟩ := checked
  simp only [copyWith,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨length,marks,distinct⟩,?_⟩,?_⟩
  · simpa only [List.all_eq_true,decide_eq_true_eq] using inside
  · rintro ⟨a,b⟩ member
    rw [encoded] at member
    obtain ⟨bound,ordered,bit⟩ := (mem_unpacked_edges _ _ _ _).mp member
    have coordinate : edgeAt (triangularIndex a b) = (a,b) :=
      coordinates_at_index ⟨a,by omega⟩ ⟨b,ordered⟩
    have atEdge := allSelected_sound _ _ _ _ selected bit
    simpa only [coordinate,Bool.and_eq_true,decide_eq_true_eq] using atEdge

/-- Identity copies use one subset operation. Other witnesses use the existing
checks with direct access to the extended graph's adjacency relation. -/
def maskedAction (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (idx current k parent pivot neighbor : ℕ) : Outcome → Bool
  | .previous c =>
    decide (c < idx ∧ (db c).order = k ∧ pivot ≠ neighbor) &&
      decide ((masks c &&& extendedEdgeMask current parent pivot neighbor) = masks c)
  | .copy c labels =>
    decide (c < idx) && sparseCopy k (augmentedMask current parent pivot neighbor) (db c).order (masks c) labels
  | action => actionWith db idx k (augmentedMask current parent pivot neighbor) action

theorem maskedAction_sound (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (encoded : ∀ i, (db i).edges = unpackEdges (masks i) (db i).order)
    (idx current k parent pivot neighbor : ℕ) (action : Outcome)
    (checked : maskedAction db masks idx current k parent pivot neighbor action = true) :
    actionValid db idx k ((pivot,neighbor)::unpackEdges parent current) action = true := by
  cases action with
  | previous c =>
    simp only [maskedAction,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨earlier,order,different⟩,subset⟩ := checked
    refine previous_valid_of_masks earlier order ?_ different subset
    simpa only [order] using encoded c
  | ring u v path =>
    simpa only [maskedAction,augmentedMask_edges,actionWith_edges] using checked
  | copy c labels =>
    simp only [maskedAction,Bool.and_eq_true,decide_eq_true_eq] at checked
    simp only [actionValid,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨checked.1,?_⟩
    have copied := sparseCopy_sound k (masks c) _ (db c) labels (encoded c) checked.2
    simpa only [augmentedMask_edges,copyWith,checkedCopy] using copied

/-- The row shape and the full range of old- and fresh-neighbor extensions do
not depend on how the positive tests for one extension are evaluated. -/
def rowSatisfied (row : SearchRow) (bound : ℕ) (branch : ℕ → ℕ → Bool) : Bool :=
  decide (row.pivot < row.order ∧ row.seen.length < required row.pivot) &&
  (List.range row.order).all (fun j => decide (j = row.pivot ∨ j ∈ row.seen) || branch j row.order) &&
  (decide (bound ≤ row.order) || branch row.order (row.order+1))

theorem rowSatisfied_mono (row : SearchRow) (bound : ℕ) {first second : ℕ → ℕ → Bool}
    (step : ∀ j k, first j k = true → second j k = true) :
    rowSatisfied row bound first = true → rowSatisfied row bound second = true := by
  simp only [rowSatisfied,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true]
  rintro ⟨⟨shape,old⟩,fresh⟩
  refine ⟨⟨shape,?_⟩,fresh.imp id (step _ _)⟩
  intro j member
  exact (old j member).imp id (step _ _)

def maskedRow (db : ℕ → SearchRow) (masks : ℕ → ℕ) (witness : ℕ → ℕ → LocalWitness)
    (distance bound idx : ℕ) : Bool :=
  let row := db idx
  rowSatisfied row bound fun j k =>
    localWith distance k (augmentedMask row.order (masks idx) row.pivot j) (witness idx j) ||
      maskedAction db masks idx row.order k (masks idx) row.pivot j (row.action j)

theorem maskedRow_sound (db : ℕ → SearchRow) (masks : ℕ → ℕ) (witness : ℕ → ℕ → LocalWitness)
    (encoded : ∀ i, (db i).edges = unpackEdges (masks i) (db i).order)
    (distance bound idx : ℕ) (checked : maskedRow db masks witness distance bound idx = true) :
    guardedRowValid db (fun i j k E => localOK distance k E (witness i j)) bound idx = true := by
  change rowSatisfied (db idx) bound (fun j k =>
    localOK distance k (((db idx).pivot,j)::(db idx).edges) (witness idx j) ||
      actionValid db idx k (((db idx).pivot,j)::(db idx).edges) ((db idx).action j)) = true
  dsimp only [maskedRow] at checked
  refine rowSatisfied_mono _ _ ?_ checked
  intro j k
  rw [encoded idx]
  simp only [Bool.or_eq_true]
  rintro (localTest | actionTest)
  · exact Or.inl (by simpa only [augmentedMask_edges,localWith_edges] using localTest)
  · exact Or.inr (maskedAction_sound db masks encoded _ _ _ _ _ _ _ actionTest)

/-- Check entries in their list order without looking each entry up again. -/
def indexedAll {α : Type*} (test : ℕ → α → Bool) : ℕ → List α → Bool
  | _, [] => true
  | first, value::tail => test first value && indexedAll test (first+1) tail

theorem indexedAll_get {α : Type*} (test : ℕ → α → Bool) (first : ℕ)
    (values : List α) (checked : indexedAll test first values = true)
    {j : ℕ} {value : α} (atIndex : values[j]? = some value) :
    test (first+j) value = true := by
  induction values generalizing first j with
  | nil => simp at atIndex
  | cons head tail ih =>
    simp only [indexedAll,Bool.and_eq_true] at checked
    cases j with
    | zero =>
      change some head = some value at atIndex
      have same : head = value := Option.some.inj atIndex
      simpa only [Nat.add_zero,same] using checked.1
    | succ j =>
      change tail[j]? = some value at atIndex
      have next := ih (first := first+1) (j := j) checked.2 atIndex
      simpa only [Nat.add_assoc,Nat.add_comm 1 j] using next

def pairedBranch (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (distance idx current parent pivot neighbor order : ℕ)
    (entry : Outcome × LocalWitness) : Bool :=
  localWith distance order (augmentedMask current parent pivot neighbor) entry.2 ||
    maskedAction db masks idx current order parent pivot neighbor entry.1

def pairedRow (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (distance bound idx : ℕ) (entries : List (Outcome × LocalWitness)) : Bool :=
  let row := db idx
  decide (row.pivot < row.order ∧ row.seen.length < required row.pivot) &&
  decide (row.order+(if row.order < bound then 1 else 0) ≤ entries.length) &&
  indexedAll (fun j entry =>
    if j < row.order then
      decide (j = row.pivot ∨ j ∈ row.seen) ||
        pairedBranch db masks distance idx row.order (masks idx) row.pivot j row.order entry
    else if j = row.order then
      pairedBranch db masks distance idx row.order (masks idx) row.pivot j (row.order+1) entry
    else true) 0 entries

theorem pairedRow_sound (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (witness : ℕ → ℕ → LocalWitness) (distance bound idx : ℕ)
    (entries : List (Outcome × LocalWitness))
    (outcomes : (db idx).outcomes = entries.map Prod.fst)
    (witnesses : ∀ j, witness idx j = ((entries.map Prod.snd)[j]?).getD (.ordinary .none))
    (checked : pairedRow db masks distance bound idx entries = true) :
    maskedRow db masks witness distance bound idx = true := by
  have components {j : ℕ} {entry : Outcome × LocalWitness}
      (atIndex : entries[j]? = some entry) :
      witness idx j = entry.2 ∧ (db idx).action j = entry.1 := by
    constructor
    · rw [witnesses j]
      simp only [List.getElem?_map,atIndex,Option.map_some,Option.getD_some]
    · simp only [SearchRow.action,outcomes,List.getElem?_map,atIndex,
        Option.map_some,Option.getD_some]
  simp only [pairedRow,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨shape,count⟩,verified⟩ := checked
  simp only [maskedRow,rowSatisfied,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine ⟨⟨shape,?_⟩,?_⟩
  · intro j member
    have old : j < (db idx).order := List.mem_range.mp member
    have inside : j < entries.length := by omega
    have atIndex : entries[j]? = some entries[j] :=
      List.getElem?_eq_some_iff.mpr ⟨inside,rfl⟩
    have branch := indexedAll_get _ _ _ verified atIndex
    have equalities := components atIndex
    simpa only [Nat.zero_add,if_pos old,pairedBranch,equalities.1,equalities.2] using branch
  · simp only [Bool.or_eq_true,decide_eq_true_eq]
    by_cases full : bound ≤ (db idx).order
    · exact Or.inl full
    · have smaller : (db idx).order < bound := by omega
      have inside : (db idx).order < entries.length := by
        rw [if_pos smaller] at count
        omega
      have atIndex : entries[(db idx).order]? = some entries[(db idx).order] :=
        List.getElem?_eq_some_iff.mpr ⟨inside,rfl⟩
      have branch := indexedAll_get _ _ _ verified atIndex
      have equalities := components atIndex
      right
      simpa only [Nat.zero_add,if_neg (Nat.lt_irrefl _),if_pos rfl,if_pos True.intro,pairedBranch,
        equalities.1,equalities.2,Bool.or_eq_true] using branch

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles.LocalDistance8

open SimpleGraph

private def blockSizes : ℕ := 0x5e4d516969768aa8a79ca0bfb784e20510d25ba28feaf8b209026a28b5d08a795e1d4be6b3f9a1087940297248a7fa4982cc90000f5a7727b75659c6893f7c97cba6a867383f9ad028c39235c2ea85b618cbe3d1d5b8a19301e98b1e742259abd339e98d207528d74bf93ba191c8c6a2a53a74bb2a59cb1652d17282900009e7cd887f26b46bf93999880737591748581bc754613a0166dd5692130ae54aa1508c93192cf7423dadd38f03ab84e2a23b9f0d4a79499d8b8723b28544cd744665f4d9a4a26f07993b59c6d0aaa3934916e281b8ad6ab9d42aa96729ce68343ddcd27c4626562ca452c52cb790000c6a384938d7a99a1b99da2848d84996c8000077817799c9705d798a876673745d6c7883ea8d2ea8672bddc7e32a36626f389c10c9890000aba6b5778cbc6df98fbdbdcac7c796ac8000084908f87a5a9394d713b7e6b5f84365c85294962ab5920522775239630a050a0544a198826978c9451e94c4c30155328434a0dac7b90000c8a0ee736d6f946e717ac4b0aa71747480000707695687685b5acda7fbf8fb67c8388800007db8778d60deb5bab89f9291b196d2908241bcc08f1ea3d86b44392094641e2b602a797732e289b38259789a4da419ebb37a79489f93d921007c262c4d8c380a6638a72eb0176bb94a9dd669a78b1e529255a15ae783fa5d36a593d1cca6cd3929242d859a1e2e8758a011a78939155730b593095abb3c2e1a4d45b2d908b190000acfca8bd86ff92a2d2a8adb4cbae967d8512cd62df59ae5047a359f9065a3c2b9333794f265265735a2dd13645b159cc63b1fd726490000827080ab718f7f8f7187b673ce7a5fcd8411a9809b57214bacb5324526917fa55553a970b151f32351f968ea4e93548bb63a819a6f96c1e9a70968b74ec73472a95e905b2451ea79000075949c8a84818d988954d1ebd7845c938000094a4f2a3a6a0989f7b9c8531a085839284c9ccb49c662f0e8ac51274c883583299d08900007ba794a7cf9ab4abb5986a75aab2b0c080000c064746284d6adb77e84837b77956d808

private def blockOffsets : ℕ := 0x32cb38f8ac2e75ee42e47b67a9ae12544a290393e869a7849df23565103c8374bfccdeab4ea8c71c236541a038c7135ef82cf9d57e0a1274ba6232ad050277a3363b189b4b0844f8222868e8d05ef6263f0e7704b3811620000

private def blockData : ℕ := 0x1a87c84e42f21b911e2e18006a1fa3cde5f278f8600371b911f1bf11f88e5801b8fd13b11d87f8df17e2743e00d623c4c02b0fc87f611f88e5806988e447623b5000d88801e239a701aa23a2f44e89c85e43721f911e4c055ae069b80ae11f17e270000f9100713f0bf86fc470ca506e2f45e308ec3f44eac0a3047307ec37617a8fcad0dc5e8bef05308ec3f44e304761bb0bcef3e5048d21790bca11d17dc2d0be86f43fa239bb79f2864d484000956028200040bc010c56a001b05002b2bb79f28a507ec8884002b3c3fa1f800005041d18238db2bb79f28e7486eae3746ed588f4a3047307ec3773da1744261bb1ba372ac4765307ec3771ed0ba2330df1ba373588e3047307ec3770558ba233a437571ba374647429861580ae2c470c11cc1fb0ddcf6bf2e88cc3763746e8c8e8530c2b0154588e307ec37726d7e5d12986f8dd1b8c470c11cc1fb0dd8157f9744a60ddc37a1bac2386047b06e5bb52e88ce90dd5c6e8dd96420004990162388a3047307ec3764686e0000149c6e8dc000028432100024b80b224200149623800005384608e60fd86f48f486f8dd1bea623d28c11cc1fb0de2a8a83700000a30f0de86fb611ec1b8cbaa6c3fc7e8fc0308ec3f8c16042613a20fdc3fa1f960fd278a86ec8884002b38dd1bc8400091a03ac4700000a2260fd86ef2679b06e000014970de86f611ec1b8920cb013a20dd9121000a30f0de86fab2d847581fd8377822a0ff787f43f501000288a54180024380ac11ec1fb22fc13607fe0ff41f836047d81fc02e81013a103f783fd07e6c0fd8d826a08e7847d08e2c2392091b6826ce90dd5c6e8dc6239847307ec3742609a87f8fd1f80c23b0fe5c9120809d21be3746e311c3047307ec37a4af481287f8fd1f828ec3f5ccc4dc20f64e88ec8400095c08042b5000d6880154e05a6aa43721b92886f4a20dc41f8847915cc3fe4e08cbe0312d23141949c6f8dc0000298b9f098c4b4ce5065258ddf01896918a0ca383c37e1ff11df01896918a0ca30d1c7fc9c119d21b90dc21b92c837907ea2b063fe4e094b1be3731bbe0312d231419430786fc3fe23be0312d2314194c5cd2863fe4e09ce841b8837086eac837907f211d87652a704a5c37e1b98ddc1bb83f708ef80c4b48c506525a91d94a9c139d571be37256377c0625a462832943c37e1ff11ce61ff7f38252a4e37c6e000014c5d384000a4b1bbe0312d231419461e1bf0ff88ea307696ee37c6e6377c0625a462832842e0ddc1f9851ca412837106e041bc837907eb28a3948675c37e1b98ddc1bb83f708e5852d20970ff87e387fe0ffc23838ae14b48675437a1b9437d06fa11c8bacb5d34200056441b8837d0837081b840fd215c641303f081f841fc40fc3841156433a43721b9208e43725106e20fc42388b05525358df1b8e08f8ddf018969314193e1e1bf0ff88ef80c4b498a0c9e2f69652d43721be8902390dc00004d1906f20fe423800009d0ace58a4260fc41f8107e103f08238379e54aa46771be371c11f1bbe0312d262832643c37e1ff11cfafd4b4dc7f8fc63fe1ff11c5c1a7f484a0dc41be910238837906f20fd2b34fe919e1ff0fc70ffc1ff84729a74bfd233a20dc41b910238837081b840fe2f52d3686f437286fa0df42396cbe90941f883f020fc207e10470e1d6cbc19ca7485e8be86e8bec5a17d0de87f44738a05a3441fb87f43f1143047107b0a0464d107ee1fd0fc000027c2b0474741ec28129511e88fa8dd546f43f46f437a1fd11e4f220024a0eab5cdd07b0a04e7423e84746fa8dd41fa372837507ea11e4f22002460aab34561d8281011847108e43721b883f21b841b883f108f202002420be448000acbe26e86638502023a11f423ed0de86fa0fe86fa0df41fc9e44004b8526e8522250202304708238837d21bc83f21ba41bc83f908ed34561488940818f11fc23e37c6f8ff1b9c1bb83fc8ee63c6c6401794303523a20ddc37a1bac23d837107b3b38252690dd8dd1b988ec3737c1ecece09ca74399cdc3060567486f8dd1b8c470c23983f61bc4a6f8763a7040461be3746e311c1823983f61bb1524fc3b1d382063ae1f883f1143047174281091ae1f883f000012e15823a32e85023268847108e43721b883f21baa20dc41f88472582e2cba14094b88fc47c6f8df87f8ddf01896918a0ca63c37e1ff11df01896918a0ca4bda9c597428139de23f11f1be37e1fe377c0625a46283288f0df87fc473d7167b8450272c7ec7fc47c7fc3fe238b95a2cec1140808e884708238837106e20fc41b840dc207e211de2cac8fca18e98a88fa11e86ea1bd0fe86fa0df41fd11cd28b2b23f2863aa3ae1b88376837b06e5d3b38232358dc86ea1b983f61bab6e9d06504e4d21f883f21b90dc87e4375441b883f108e4b06c5b74fca09cb1ff0ff1be37c7f8ddf01896918a0ca63c37e1ff11df01896918a0ca4bdce8b7d3e50404771ff0ff1be37c7f8ddf01896918a0ca23c37e1ff11cf68b7b05f282022c8fc47c7ec7f91f1ff0ff88e2e928b7b05f282063a20fc207e20dc41b883f106e1037081fac5b591f9410114238411c41f841f8847107e103f0823872745b591f941031dc6e8dc623a2f308e60fd86e65d6a1a437284745e90b42fa1bd0fe88e6f5af4690df1ba37188e30a611cc1fb0dd1bf4ac49a20800100a01295a800696c00a52dfa566519a80002b220ff787f43f00000a30800009f82304719e96fd2b53d48200056487ec7e8ff5a8c23b0fd713d2d97895b9a883770de86fb611c3023d837118696d7102c08c1ff0fe87e2c1fc18696d77322c18d2728bdbd500140cc00641fb83f507ee9ca347b7ba002819800973945edea800a0660021811d607ee727fb5c40b023b19d0000528441bd2f0de86f611ec1b8d2dfef6b52e1fe3f7c89000159c7fa3823e37e1bf0ff88eaad1ba5bfded6e7c1ff0ff87e1c08f8dce0ddc1fb847d4da5bc9474b023e0ff87ef9120002b3c3fd1e047e1bf837f07ef696e269d2c08e83fa1fed0fc2811d1b941ba83f508eb696f3769d2c18c0fc41f883f1204721ba41bc83f908e7beaf79bb4e96147487f8fd1f8d4611d87f1f4b64eaf6b7287fb8fd1f800000a22308ec3f79862955070404623e4748e0a3925248c52aa025344dc69194dedea800a03e00320fdc1fa83f03023ac0feaee52aa0e0808b441bf0de86eb08e1811ec1b88b987823252727e440053a044100021180a727c88009aa02d4003472004991730f04a5b8dc86e50dee14c23983f61ba6341a2b5000d1a8014cd8c98000282088bc3f107e0000276080001298118238f115aae3f21fa87f4a000014e1184761fb98bf13771f90fd43f464c00014a1184761fb9cf1f1013d3420005671f90ff543f250c23b0fd976d5013a6bc37106ed06e1811ec1b8aedcf6833b8fc87f43f0611d87f415db9ed0a7c1f840fce81fec0ff02692dcf68738fc87e50fe3260000a48c23b0fe2cba27c09d558fc87ea1f928c23b0fdcf4ce9aa4b1f90fdd384000a4a87e000014c4611d87f47a674dd63f21fa87ea984761fb9299d025b31c4e52533a0cd1f15b6aa0029fd002f8ada550014fe801707f20fdcf8cd6dae800a7f4009a07e1811d607faf8dd025a0651b52534000002642f80c4b498a0c9909c9296a1f90fc904721be90bc85e20dc41f8847560b2923dacce3fc7e3823e377c0625a43141959c5f8bf86fc3fe239eb2927fed6a60fc41fa208e20dc417882f081b840fda564bc1eeb73ba11f423a87e91a969a21f90fd208e43725106e20fc423a0a523a4250fc87fa4811c86e000014c641bc83f908e53ca4748cc238847020fc41b8837081f8411cd9c4f18147ed6e6c23d847187ec3761bac0fd608e9bbc6020c1d960c758ff1f8e08f8dd8bf17f0df87fc473d491b8fdad4b23e4718ff1be37e1ff11c5e5248dcbdd6e7786e20dda0dc3023d8373dd46858ad40037fc015dd4d549787e20fd43f116c23d83f737115191d0a630ac05240000298f0fc41fba3299d0a672ac052687f191d0a630ac05386c23d83f6bade26eaae0fe41f941fd2ac11d607ec1f89aa4f0fc41f943f8c8e8531856028c3611ec1fb1a51f1013ae9c2000511707f20fd5283f5823ac0fd8dd535d194ce85339560292e0fe41fc6474298c2b0149283f5823ac0fdad6d5013a707f20fca0fd608eb03fcdcf6812f04788239a08e299f29aced42991777ef053a2005b023a5edce783b4eabc3f107ea1fac23d83f73d33a6a92e0fe41fba70800149283f2c11d607ef7a67409d707f20fca0fcb047581fb9299d025e0fc207ed07f611f607ef2929bf0ed3bc3f107ea1f92d847b07f2ca4a6b87e20fd43f8c8e85330ac04f1b08f60fe2f3ca5ad707f20fca0fc00004d15823ac0fda73c5213c23c8470a11c611c8f3c758584a7cef83f081fe83fd81fee6a5a6b87e20fd43fb08f60fcd9b66a425c1fc83f283f2c11d607ed3b6cd48ceb87fc37508fc37f08ed400375c018a4f24bad4835a11d17913a27a17d0de87f4474ae493d2b58110d21bf11d1be37e1fb11c305308e60fd86e662deb924f4ad614469c28837f08f437706e000048101b08e1811ec1b94b95ca9127cdd81226ce00004ca0486fc4746f8df87ec47000025f034a611cc1fb0dd652e572a449f376058a54a0000566608004ba07485fc3f45f8bf86ec3f54608e60fd86ec2f3f252e572a449f376068ce5040026102437e23a37e1bb83f623800009840b24820014211823983f61bc7923572b95224f9bb03c7487e0000143051ff0fdc23ac64835c2d031430400004fc154611d87f37f252e572a449f2e02c61f80000504147fc3f708eb1920d70b40c5041000013d04308ec3f7bf252e572a449f2e03461fd1000029c28ff87ee11e8b1920d72b40c53869000027608c23b0fe71e4a454ae54893e5c068eab242980ac04a60485fc3f45f8bf86ec3f251823b0dd85e32972b952244dd8122a214c02b01370486fc4746fc37707f442980ac04a20588f480000a48c11cc1fb0de75ec45bb34298056026a08837f08f437f06ef03fb08eb03fb06f00a611094e904002660885fc3f45f8bf86ec3f1823983f61bb0bd83d82581d129d107ead0ffc1fbc11d63241ae16818a224ab047b07f3c9896b1283f94ce8533056029343ff07ef04794d6321e08531aed7d98a4ca67429982b014c5608f60fe4fda625acced0fd1fd11db46ee86f43fa239c5519c562507e43f108ed90dd8837107e211cdefaa338acce883f5687fe0fde08e5823d83f5f96d25acca0fc000029343ff07ef04758c906b85a062925823d83fa3cb692d667641fa83f1c08ef08fe11c1811d607f28cb6888cb4411da08ef811de08ef87ef047835c8186d6802d811dab465b444a7486fc4746f8df87ec47000025609847307ec3758229aac81000948242fe1fa2fc5fc3761ff28c11cc1fb0dd85e6b609a86fc4746fc37707f480000a4b11e8080049c11823983f61b9aa1b41013ba90bf87e8bf17f0dd87e304761bb0bc83a4101286fc4746fc37707fac470c11cc1fb0de72e874820661bf11d1bf0ddc1fb11e880001491823983f61bc8ee86f920839d21bf11d1bf0ddc1fb11c3047307ec37e1ce08206507f43f38238c11c608e39d60820677521f91ff0fdc238611d87e68b55158951121f91ff0fdc23b4611d87f48b551589a3a707b67a00297900320fe039ade46ba7a062979002a0fde07e3811d6e9c1ed9e800a5e40086047581fb170aa2b33a107f43f38238c11c976aa2b3287e47fc3f708e184761fe34bb5515a9d217f0fd17e2fe1bb0fc608ec3761791328d217f0fd17e2fe1bb0fcc1fb0dd85e43de2612690df88e8df86ee0fd88fa8c11cc1fb0de70f8f7898cb486fc4746fc37707ec4700000a223047307ec378d5f1ef132987e47fc3f708e0611d87f3994f7c7bc4ce775106fe11e86fe0dde07f611d607f60de1f1c1b44ca507ea1ff83f7823b5608f60fe73abe3836899cc37e23a37e1bb83f6238608e60fd86ec8cefe70b413011d21bf11d1bf0ddc1fb11c608e60fd86f0f4b6198de1c51a38a1f91ff0fdc238308ec3f9439f2584c7e0e286848ea42390be681484e427105e20dc41fa606843721790bc41b883f108ef1000f96015ce0d21b90bc611d87ef828c11cc1fb0dd85e98690dc85f90a611d87e304761bb0bcf1a20dc41b843791641bc83f908ef1000f8a017cd311d88e00001370588f611c000d7300495c7d45623b11c000026a0eb11d608e0006b8802000014c4cef5361f90fc21fa41fc8474e042002660ecd9d9c341307e20fc107e081f8411d301001310610efaa4d0ceac1fd83f000009f092d83fd81f97f75d5847b08e501000298d847d823eba5dfc6a27608fb04712047dd823f60478253fc6a67d0d26a30605241ae25160d0614942929fe3553ad823ec11cb08ed811d27176a250fc87e10fd20fe4239b348e7176a660fc41f820fc103f08239078fd52bb553a20fc41f841f8207e104738ae7d253441f883fe5083f440fe208e000013505c6b4b5404000a50d27080014a19080012b0435a8006ac802b29a5209907f20fdb20ff207e54a534fe919c823e411d211dca68dc7494c238847d0423c411c2b4b29a7f9eaa6207f103f241f9203f2408eb28259fe7ab9b03f581f860fc301f86047b2b39bfcf573b20fe41fa41fe40fc3a51d2094847908ed908f211c6cb74a3c4de9c823e411d211e423902b74a3c4df9d907f20fd20ff207e21ba5a6c847908e4847c8238e8d46d209583fb07fa61fac0fd608ebaea3690cc847908e2423c84728e9555684f0b847441b90de41f90de9641bc83f908ef1000f1e017c6988e000024c2c47623d84700034f40119d114d10fc87f211c87e907f211d2821001221564e6e89a83f107e1047107e081f8411d20200258c24a00014984deda2027420fc41f8411c41f8207e1047480800923086d96e0941fd21174df7c0014e100441fc411c41fa207f104748080094c66db2dc33a20fc41f8411c41f8207e10470df4946c83f483f907f903f529e9d2d3441f883f8823883f440fe208ed599a54825b211d211e4521cc3139b35bd2ceafcacf00c847c823c8a418a6b7a59147959e014a2f6695219908f211d211d9023902decd2a453a908e908e908f904713b2d8da432908e908e908ec811c7d596c6d229d107e20fe208e20fd103f8823ad2cda89340411c41faa708f437b08fc3728e96206735ca08ea0fce11e86e0000149b08fc37688c9110139a08e8847a23841fd0ddc3fa179837e179474988339ae511d2391fa3763f45f4761fb0df17c4c64802f04e19251d21f90dc6239847307ec37325bd7a1a43f21b8c47b85308e60fd86e81ba6d5991a20fc41f8437d1641bc83f908ef1000f9c05a10dd36ad49a012b5000d150052984374dab7294207f19180002b3b20fc206eea410002a43611c3023d8372092087d362c08c23e911c41f8184761f9982482196e6c58318239211c207e0000149000024d02304710be9087d362c18e840fe3260000a1092c83f081bd847b06e52087d3bd2c08a423911c88fa21fa41fc8474e042002620ab35aa410fa6c58118238847108e107e081f8411d3010013e1422a9043b94d8b063047108e211c107e081f8411d3010013a183d52086d3db160c74423911c41f8d4611d87f1a90432dcef4b062847d223883f000001444611d87f56482196e77a5851c88e087e323e3f852df4acf280d463471d8823a411c101f81811d607f292dfd4ba272847a23a83f0837e1ff0dd92497fa8b8c6863a211c423841f8207e104708ae684b910934423884725083f440fe208e000013e16ae12e4465404000a6349c200053106b5000dee01496b84b9129d1b96b85fae89ced211d14b046c6bc40476423c847483fc81f875fb1ae44a5a01b75fb1ae44e70fd87e30dd60dec2381ed6e86b91011d908f211d20ff207e498d5c88c9ad9211f208e3bc298d5c894ac23d847d30fd607eb0474d614c6ae44e6a82eaadb91011d107f20dd611c3023d83738d081f840fc906f62c837907f211de2001f103208a680456a001b7c0299c135aac847908e907e907f211d38108009b834ae70e608098238411f4103f040fc208e9808009a8276161cc1033d482000565208e9047d240fc903f482384adf073040cd83fb07faac1bed837b08e1f073ccd0a74102382047881fa207f104711f073cd73573b047d8238d81fec0fc560e79ae6ae608e10470207e081f8411d3010013618587325b8674423ab447507e106f320c507a4c50e4e4805c23f0ff86eb6cd71b1a6508e0000149a23a83f08378ca6438d025320f4f9f9c9c700b847e1ff0dd6f4e6b8d8d53b211d423840fc906e3047707ee0dd9f4d71b1aa5211d423840fc906e3047707ee0dda97d35c6c6b9d08238411c103f040fc208ee574afa5a6c411e208faa207e881fc411c00002743355d4825404000a2349c20005110d6a001b0c02a5d575219d8411e41fa88e20dc8312de91143937601e23f0ff86f2650c0b8d4e15877cdeb4021dc823e411d903fc81f84c0b8d42a1183d56058b22047881fb64811f5608f60fe4ec605c6a1508c1eab034732047881f95023840dfc1ff8375b18171be8a846f1ead680c3b9047c823b207f903f00dc754a63eab0a26b66411f208e3aa41b8ea94c7d561c5b047d823e9607eb03f5823a5120b8d52183d56048d120b8d42e183d56058e841b882f105e10370823ae06986ec2f617d837b08e183586e20dc3047105e88286047181f98376179e1ac37106f50a3047105e1811cc1bb0bcb1b2100025302162b5000d52013cd5441f883f25083f081f8411c4572711549107e20fc0000298ba70800149083f081f8411c000029c344e22e883f107ea841fc40fe208f4a80f89ac3f61f8000052461fd83fb08ef80c4b48c5065184a92878809d74e1000288840fc207ea841fc40fe208e98479ae7c26312d33941949b07f60fdf01896918a0ca4987eb03f5823a5308f027560fec1f987eb03f5823c84fde094411e208e108e108e75c27f737a75561fb0fcc3fb07f611ce52ab6d52587ec3f74e100029261fd83fb08ea2955b6e8207e103f040fc101fa0aa8d82587ec3f30fd607eb0472462aa3619d107e20fc9420fc207e1047e57352534c3f61f800009e261fd83fb08ef80c4b498a0c9d0ba4b296a0fc41f800009a3a107f103f8823800009b09ce58a4270fd87e187f60fec23be0312d26283264346282a909d081f840fc107f103f8823bcaa5a6ac1fd83f187eb03f5823b952a909411c208e0208e08238ba7952b16f4eb0fd87e61fd83fb08e749d8d21268207e103f54207e080fde73b1a46504708239404000a48411c10239bc79cec6929d020470408e0823acd3278d252c3f61f8c3fb07ec474d55264f129a7441f883f0823883f081f8411c45858e51a61fb0fec23b0fec1fd8477c0625a58a0c970bd84a3b4d083f5441fc411c41fc40fe208e00004a8565241c12c3f00000a4b0fd608ec3f581fac11df018969628324c2b1ca4838674208e0823aa1047020471b4a0870e19411c104700000a48411c0811ce67341830292a34a0870e19d0408e0408e10472408f0811d650fd1c38a5b11c88ec3f21fb64376308e60fd86f1548a19dd1e5c08e840fc207e1047081f8203f64df9c246987ec3f623b0fec1fd847236a4df9c64d30fd87ec4761fac0fd608e697526fce528238208fa10470408e67965d49bf39cd8476238411db0fd90dc3047307ec37628a1c44fef5c18eb0fc41f820dc608e303f61b996b50d61f883f041bc428c11c607ec3741f25624680215a8006b202a10f92b326c64c0001410445b08e1047000013f04000093408604712c21f256a5aab11c423a41fd28000053843047307ee8bcb087c95b9d6238847483f464c00014a10c11cc1fbabce5043c816047a684000acb11c423ea41f9283047307f2fb4843c8160474d6c1f840fc9037060238c0dc5f69e8c7902c18eb11c423c83f03047307ec37da7a31e40b0a3b0470408e4203f6c07f02d4ed3d18f205871c47108e483f8c980002921823983f8cb9410cb302c08eaa6238847483f250c11cc1fbacb0863e256e549311c423ba70800149483f00000a621823983fa59610c7c4adce988e211d20fd51823983fa928219e2058116c112524a48cb08808eac238411d103f2c0fdcb6962232d6c88238b04775b65b4b1129b04788238480fc1808e180fd876cb6962273a12879257174464d000004f17c0625a4c5064f10672571744a508e211df0189693141934420fc207e1047d819672571744e608e10477c0625a4c5064e4207e080fc94724a22bc404744238847020fc207e1047222738cba25268311c34939c65d1396023c64937d8c5e2063b60fc207e481b83011c606e31a162b5000d48119aa8411c208e4a081f8837106e103f082388ae614d7aa48411c208e000014c5d384000a48207e20dc41b840fc208e000014e1a18535eec411e208eaa207e20dc41bc40fe208f4ac3142b12b08f611c0000292583f61bb0dec1fd8477c0625a4628328c2572862856675d384000a220811c1023aa881f8837106f103f8823b851958973e13189699ca0ca4ec11f608ef80c4b48c506524b03f61bb0dd607eb04774c28cacceb608fb0472c0fd86ec37581fac11dc27c32b328811c20fc41fa20472ae13e195a9d56c23d847583f61bb0dec1fd8473a2a5eac4a93611ec23ba70800149583f61bb0dec1fd84751152f562740811c10238101f840dc206e080fd8aa97ab32b04758239607ec3761bac0fd608e718aa97ab53bc47108e907e20dc95608ee0ff86f2b6e6e9ae238847483f106f191d0a6615809e2b047707fc378e3c36344b5c23c847140fe41b800009a21811c607ee0dd673c3634cd047907e1823b83f259e3ac6c6a9df08e211c207e1037b08ef03ff06f19b1a6f76935c47223841f8837623b83fe1b9a764c05e49ee88b88e447083f106e623b83fe1bd2764c05e49ee88ea2f108e89d1390bc86e43f22389700d711f87fa11f87ef80de23a2fe1ff702a27308f8df17e274c0de23a2fe1fa27308ec3fc6f8bf13ae0dc6f8ddf8171bf0dc70d8880022f40242f2179179411e85f437a1fd11f3053c6d8b8bf17ae0b8bf85fc37e23866ab8df1bb2e379840009aa03c37e1ff11e680002720b66d8aa4e37c6e000014216c908002938de6100026980f0df87fc479a00009b8349b62ee37c6fae373837707ee11e6800026a0c9fb66a9396100052d01d21b90dcd92100052d0121ba41bc83f908f31492220c8b300c4efb602764840014ac051ba3723750de87f44710e77c5540ce89787fc3f70fdc1fa17b66b88fc3721bb0ff787e8dd3023aa1811c607ec37624abb602788fc3721bb0ff87e8dd3023e86047181fb0dd255cb1e0cf07e20fec23cd90620013c81a1fcd00004f204255f94219d70df86ec6f30800130c05c1bb83f85edb4096f0ff87ee1ff83ff08e362f5edb419a36584001474048dd1b91ba86f43fa238860dabdb6853a437e1b9291ba60471850c08e303f61bb14a8a690df86e000027891bb204400278a60470000130810c08e303f61badf2a6a900001408100000a040883ff07ec8044002b343fd095f2a04c37e1b800009ca377c0e8530cac04f414c08e783d0a6195809c86047181fb0ddc92be0c4467486fc372374c08f6286047181fb0dd428f34d106fe0dc00004e4125a1b98a0c047181b8be14f025480000a482107fe0ff687ea82af853c1986fc377b0e8540cac04d412379823830238c0fd86f40abe151f4530ff87e23f03047307eccabe17d2253a43fe1fea47e0608e60fd9df0a4850ca1ff0fc000028891fe81823983f7b5f0a48514c37e1b91ba604706047181fb0de5a2b21490a39d21bf0dc8de608ea830238c0fd86f020be1490a2952000028c2107fe0fd43f0065121433a43fe1f91f80c11cc1fc3caec984a0ffc1fa87fa16caec98cc37e1b91bbe07429865602729811c30238c0fd86ef76c2014467441ff83f64088004f8687fca3094da23aa8dd1b91ba86f43fa2392800023e80c8b18a8476c9080029243721ba9000014a8121b8837107e211db242000a632100047b015bb3c66e884721b90dc4370837107e211db242000a2321000479016e6eacd6847a36584001488146e8dc8dca0dd41fa8472f77ac09dd08ea1bd0de86fa0dc00011d4049e92b508f21d2226a7888328d0243721b886e106e20fc423ca34189a9e220ca340b9b3f49427441bf0df550ddb023ac0fec1bcd4f22126886f8dc00004d12372c11c608e60fd86e78eb53c88ca0ff87e50fc5823d83f64ceeb53cbf2e7486f8dc8dcb0471823983f61bc1ed3c88c9a43fc7e23f0c23b0fcb9f0f69e44a50ff1f88fc184761fd33e1ed3c894eb86fc3770ddc1ba5976d3787e43761fabc3746ee0fd94608e60fd86ec674c836e65c3f21bb0fc0000293c3746ec808800525c1f800005084608e60fd86f4674c836e67787e43761ff0dd1bb83fd4608e60fd86ece854c1b752f07e20dec1f80000511f06f437d0c08e303729dd0a9836ee788e43f623b83f47ec8e51cc1fc28ee8598764393aa3be11c41fd8476404400298d0ff5b823cc11c5d67286dd4a11c7823d11dab0472caaeb39436ee7e08e103fd8239f01fe83f5c11db01fd06bd2628206e0c77c1f8837b07ea9c0de86ee0fcc23cc0fc606edd26292b85a2462e1f90dd87e0000149e1ba3763fa3983f61b9d8ee931495c2d1251de1f90dd87fc3746ec7f47307ec376e8568a4ae168928b88e43f6239c1fa3fc8ea3983f2cc9a05d1491c3a17a91d21b90dc4370837107e211f6162e3a6e8d08521b90dc4374837907f211c0000964098f78e0d32690fd1fe3f548dd608e42fe51823983fc6f8bd8dc4543f47f8fc000029246ec808800525608e42f00000a508c11cc1fe37c5f46e22e90fd1fe3f237582390bd94608e60ff1be2f6c23cd41fd0ff87e00001421d106fad0bc30239837e1795308f026423a847708ed07fb20ddc1ba530890a1987e8ff1fa377c0c72a14c72c7778288ac11c85e0c11cc1fe37c5ef5a6109143311d23e4750fc21b8611d87f8de134c2ec98ce8847a23f11d9011000a10883f25a1bf0dc47b0b507f43fe1fb2011000ac841beb6047105eb03f306fc2f45cf2104c3f47f8ff48dec23a2f1823983fc6f8bc97142610cc3f47f8fc8dd608e42f0c11cc1fe37c5ed79ce9308a7441fd0ff87ea841bb6047105eb03f306fc2f43c3c884a1fa3fc7e00001492372c11c85e3047307f8df179d293c3c88ce90fd1fe3f2372c11c85e3047307f8df17c8569e446511d23e47287e21b8c23b0ff1b97d70ad3c894e883f107e107e081f8411c62c7dd4dd369441f883f083f440fe208e000013105cf3a0d1288e91d1fe3fd237582390bd51823983fc6f8bd8e97d9b11d23a3fc7e46eb047217e8c11cc1fe37c5ef2d63c09847a23883fe1fb2011000aca86fad811c417ac0fcc1bf0bda564841311d23a3fc7fa46f611d178c11cc1fe37c5e729e13086623a4747f8fc8dd608e42f0c11cc1fe37c5eb2e27498453a104708238208e0823848969c4ad5df9411c208e08238208e2912d3895abbf3a103f081f840fc101ff3dd068934208e10470208e0811c49fcfc4acd52b07f60fcc3f581fb11e0ef9f102c32423a20dc41b8837081bbaf3746883f107e107e103f082392c7d79ba6987ec3f30fec1fd8478c8626a711064f1932a171a25a20fc41f841fc40fe208e0000268bc6a85c699b08e1047107ec3f7c5901c80055e80420ddf180e0002af4039811e3023cc0fd86e791cb78b8d53a103f081f840fc101f8411e0e9182f01a8324a26987ec3f30fec1fb11c91a3c983e00c9619248b0fd87e61fd83f623a91a3c983e00c9619248ee2fc5ec5fc2fe1bf11c30d21790bc8bca08f42fa1bd0fcb1a437c6faa86e9811f9430238c0fcc1bb173486f8dc00004d150dd90220013453023800009d086047181f98375ea2a9000014a100000a50883fe1f9e928cde8543e56029bc03a0fcf49466f4299f2b014de0104bd4dd21be3750dd30239286047181f983751e29480000a10841ff0ff741f9e728c1e8533e56029ac0219479ad10df1bbd8742a06560268a86f30470c08e303f61b9cca47d04a1be377b0e8540cac04e54379823830238c0fd86e5f948fa19d107fc3f64088004ec1d07f628c253788fae37c6f8ddc37e1ff11d95cd8c5708e000014471be37dc6e706ee0fdc238000050859de33783f707e707e703f4ef5248c677c23e37c6ec6e706ee0fdc23aac36a9ae1ff0fce1fbc1ff847251d9aa809dd08fad0de86ea1be837d07eca52cb9a84721b90dc0000144486e106e20fc423ec5b32cb813047106e20dc41b840ddb39e35c19d08238837106e21ba41bc83f908f95d5702507e20fc20fc103f0823893eababa72a7442390dc86e10dc20dc41f88478e2d8a50943f21f887e107e211c1d7be95f267441bf0df5683766023a603f581bb9e45a6886f8dc00004d150dc9811c30238c0fcc1b9da61e44250ff1f943f03047307e7f3a61e44672728c3c400291402437c6ea1b9302386047181f9837769e4424d237e23a2f308ec3fc6f8bcd5bebd0371fb902e37e1b88ffef59906c080020dc0243722f2823d0be86f43fa239e0a66963ffbd6e43486f8fc8dec23fc28c11cc1fe37c5e78dc6f22e37885c5fc2fe1bf11c32b8ff71f92e379840009bc0f0df87fc479900009b82d8b62b787f8ff5c6e706ee0fdc23cc80004d4183b6cd711dc1fbe448000ac883fb08fb43f00002570211ed9b91f1f90fd88e23f0608e60fcec3bb3e09de2399788ee1fb83f32f6cd7847706ef9120002b220dec1fef83fa1b83011c606e32aed809f03fd907eb047f823a83f2a0c047d81fa957e5086787e43f623f11d1f947307ee55d2f09193a23c3f21fb11d91d1f947307f47be40635327447787ee1fb1bcc20004f41706ee0ffae68d025e11fc1fd1f29bb32002830220fec23d26e84800a0c0d0fc000091c085ebb60275f2900013e1107fe0ff9687e000048a047529b44747eaa3f23750de87f44725000081900c4edead42390fdb122000a490fd3a465e0000adc090dc41b883f108ed8910005318900040b8056b9dad413a211c87e43f10dc20dc41f88476c48800288c4800205402d8b95d412d08f43f9d1b28f88002b3028fc8dca0dd41fa8473dae5750cee847a1fa87f437d06e000102201368f4a1284721fce23952026a7e4419578121f886e106e20fc423ce30950626a7e4419578174ced1e9467487fc3f11f83047307e7c56fb4d21ff0fc47e72050c11cc1fe1455f04a4748e8ff51f91ba86f43fa23aa000101201894a29a82623911c87e43f10dc20dc41f88476c4440015989000403805b65bcaea19a23d11e87ea1fd0df41b8000402804a5143d28cef0fdc3f70ddc1bb76537c23be4900014c441fd847d687e00004984373b6b88e43f623f0fd1fe47d00000a22a3b0fe4aaee020593bcf11c87ec47e1fa3fc8ef92400052547307ef7ac40a081c9d11de2390fd88ee1fa3fc8ea3983f3c264608164ef2e2390fd88ee1fa3fc8e695100182842a3983f86a603040e4e88e8837e1fa86e1811cc1bf0bc91289a000124e01e1b8000124e01e1bef0bf85fc37e2382d7151031ae4df07ef07ef06ee0dcaee538486341137c23883fb08e703fa1fb84754c238c0fe48a5b95c091c3279a917847107f611ce07f43f708ef91d0a624ac0524c23ac0fdeee296e5702470c9e6ac77c23883fb08e703fa1fb847308eb03f33a96e53032470c9e6ac5f047081fec11d701fe83fb823cc11d301fa68a5b94c0c91c3279ad1d61f886f30478850c08e303f61bac3487e43f10dc20dc41f884728582c690fc4521f886e906f20fe42380001218159a1047908ef8940005086c2392840fc000115811c4544748f91f51f886ea800005311847c7f8de28bc6068988e91f23a3f10dc184761fe377b2e090869988e91f2391f886ef894000524611d87f8ddeab9e261a67488e91f2388fc437184761fe373b22221a2511d23e4711f886fa308ec3fc6ed6a2221a6611e88fc47083f106e623983fe1bb3513e3849ee88e8847108e107e081f8411d4b0c2c534423ea211c20fd103f8823800004d876f166a0477c450001595823e840fc000119044b78b027691f2388fc437184761fe373bcad888699d608238207e103f0408e1f338e4436b52d8208e081f840fc10238a4ce3910dad4e8411c208e103f081b840dc101fc5ef958936c23d84730fd86ec37581fac11e3fbd10dad4b0208e103f081f820471f417cf7e21ab023a20fc41f8837081ba4a51a211c423841f8837106e103f082398e8531e257027b030873af4d311d88e61fb0dd86f60fec23c24619d02531ed4db7cc9e40c9951cd62508fa211c20fc41b8837881fc411cc74298f12b813b8188551cd66701047040fc207e0811c7c433ce15cd6e76c1f841b83011c606e08943441f883f08370837107e211ce160093444246c83f11641fa41ba41bc83f908e000048a04668847a23abc47107e106e4ab047307fc3773464dd423d11f88e0000149107e106ef89d0a614ac05315823b83fe1bb9698c0d13b211d423b847683f48370c08fe0fdc1bb0508344a423a847708ed07e906e1811c607ee0de520a10699d108f447e23883f08372c11dc1ff0ddd51110d12823e847f08fa903f081bac0ffc1b9da8888699847a23f11c20fc20dcb047707fc37a4043d10d33a104708238207e081f8411dcb082c536208e4b1047440fd103f8823800004e866f166a98ec11f608e581fac0fd608faa5bc5813a1e25bc8f219d8847784750fc20de608e60ff86e6494d67586a9d60408e081f840fc102387f9c7221b5a96c0811c103f081f820471479c7221b5a9d0408e0811c101f840dc206e080ff5ef958937608fb0472c0fd86ec37581fac11e7f7be5665023840fc207e0811c4b0ff7be56a74207e103f081b840dc2528d08238411c103f106e20dc207e1047258673af4d5847b08eb07ec3761bd83fb08f090c4d4d220c9e328a8e6b128823ec411d103f106e20de207f104700001345a15473599811c103f081f8204716c33da735a9d0408e1047081f840dc206e080fc208f2a89ca0a9a4d5847623987ec3761bd83f623923ea84eed08908ac23b11cc3f61bb0dec1fb11d48faa13bb422423b8dd8bf85fc37e2384431a241a43722f2823d0be86f43f40a24431aa43486f8dd4379823bc286047181fb0dd0ce0c488c682235f2900013b0441ff0fec5d07e000049a0404e19c189118d144de23e3fd71fe3762fc5fc37e1ff11d95cca170dc110094d6848b847c7e000014471fee3762fc5ee0ddc1fb84700000a10b4850b86e08804a6b42c78473847383fc6f8dce07ebcaa84accef847e1fe3f63762fc5ee0ddc1fb84755b134deb32e23f11ce1fb86fc37f07fe11c8cf389a6f5a9dd08f43fd687ea1bd0be85fa0df41fb29d64dbd66508e43f21f8000028890dc42f2178837107e211f60d9d64dbd6a608e20fc41f8837105e20bc206ed9928536f5b9d0823883f107e21b885e42f906f20fe423b6f9a6deb528470847083f0837106e103f0823895b5d34c49ab023a211c87e43f086e21790bc41b883f108f06ac881deb5288e223887e21b90dc41f8847077dfa0349b5b9d21fe3f287e0c11cc1f9f3b46d3487f8fca1fa943047307f9b3b8c2591f23e3fdc7f8dd8bf17f0df87fc4755cf2ae37accf11f88fc3fc7ec6ec5f8bdc1bb83f708faf29234deb53447a23d0ff687ea1bd0be85fa0df41faa928626deb5308e211c41f883f10dc42f217c837907f211de53d9a6deb7311c88e43f21f843710bc85e20dc41f884783ca18881deb73a20ff87ea1fac1faf30a76e6508fc47a238311dd1fc82235062623a20df86ea1b86047b06e4894692883fe1fd0fdcab047b07ee64de22126841ff0fc00004f1a1f9f23a14c92b013a15823d83f76a49bc446534641fb83fd507e000013610c08eb03f3ae926f112983fe1f943f3e47429925602642b047b07f4b49289d2253b20fdc1f941f83023ac0fd8a4de22326a41fb83f283f06047581fd8c526f11294847708e508e0c23921618a9782e51331d107fc3fa1f8b047b07eec4c23488c9a081ff83f5741fec0fdde4c234894a08fe11da11e80800149d82393bf79308d2273a02047f823f411d5e4a23cd227283fe1fa87e2c11ec1fce1a2511e69139

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := (blockOffsets >>> (17*i)) % 0x20000
  let next := (blockOffsets >>> (17*(i+1))) % 0x20000
  ((blockSizes >>> (148*i)) % 0x10000000000000000000000000000000000000,
    (blockData >>> first) % (2^(next-first)))

/-- A group of nearby graph bases shares a coordinatewise majority graph.
Only the symmetric difference from that graph is stored for each basis. -/
private def baseCenters : ℕ := 0x8080200001020001000803050208444000000000000000000000000010000800401828104222

private def baseStarts : ℕ := 0x8e8c88858581777069625a524b413a322b231b120800

private def baseChanges : ℕ := 0x7a72b4a19254a19240a5944035a0947a72685348403b35a5918572685d53a1928772685326928772686353269487726853483526a1927b7468534026927b7468534026a0947b74685348403526a28b827166573ca28b8a827166573ca68b827166573ca28a82716657513ca5917b7566573c35a6947b7566573c3526a68f7b756657483c3526a5917a7566573c35

private def base (i : ℕ) : ℕ :=
  let first := (baseStarts >>> (8*i)) % 0x100
  let past := (baseStarts >>> (8*(i+1))) % 0x100
  let center := (baseCenters >>> (181*(i/16))) % 0x2000000000000000000000000000000000000000000000
  Nat.xor center (explicitChanges (past-first) (baseChanges >>> (8*first)))

/-- Restore the increasing eight-bit edge labels of one row. The quotient
counts complete intervals and the following low bits select the position. -/
private def restoreLabels (width : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, bits => bits
  | count+1, first, bits =>
      let quotient := leadingZeroBits 211 bits
      let low := bits >>> (quotient+1)
      let label := first + (quotient <<< width) + low % 2^width
      label ||| (restoreLabels width count (label+1) (low >>> width) <<< 8)

private def restoreWord (bits : ℕ) : ℕ :=
  let gap := leadingZeroBits 22 bits
  let part := bits >>> (gap+1)
  let width := leadingZeroBits 64 part
  let count := (variableField part).1
  let prefixSize := gap + 2*width + 2
  let labelWidth := (0x36db72496dbb0 >>> (3*count)) % 8
  bits % 2^prefixSize ||| (restoreLabels labelWidth count 0 (bits >>> prefixSize) <<< prefixSize)

private def fields (i : ℕ) : DecodedGraph :=
  let block := rowBlock (i/16)
  subsetRowFields 21 (base (i/32)) (restoreWord (finiteRowWord block (i%16)))

private def rowActions (i : ℕ) : List (Outcome × LocalWitness) :=
  let r := fields i
  sharedRanklessActions i r.pivot r.neighborhoods r.matrix r.seen (r.order+(if r.order < 21 then 1 else 0)) r.residual

private def mask (i : ℕ) : ℕ := (fields i).edgeMask

private def db (i : ℕ) : SearchRow :=
  let r := fields i
  ⟨r.order,unpackEdges r.edgeMask r.order,r.pivot,r.seen,(rowActions i).map Prod.fst⟩

private def witness (i j : ℕ) : LocalWitness :=
  ((rowActions i).map Prod.snd)[j]?.getD (.ordinary .none)

private def guard (i j k : ℕ) (E : EdgeList) : Bool := localOK 8 k E (witness i j)

private theorem encoded (i : ℕ) : (db i).edges = unpackEdges (mask i) (db i).order := rfl

private theorem join {P : ℕ → Prop} {offset left right : ℕ}
    (a : ∀ j : Fin left, P (offset+j.val))
    (b : ∀ j : Fin right, P ((offset+left)+j.val)) :
    ∀ j : Fin (left+right), P (offset+j.val) := by
  intro j
  by_cases low : j.val < left
  · exact a ⟨j.val,low⟩
  · have inside : j.val-left < right := by have := j.isLt; omega
    have step := b ⟨j.val-left,inside⟩
    change P ((offset+left)+(j.val-left)) at step
    rwa [show (offset+left)+(j.val-left) = offset+j.val by omega] at step

private abbrev Good (i : ℕ) := pairedRow db mask 8 21 i (rowActions i) = true
private abbrev Segment (offset length : ℕ) := ∀ j : Fin length, Good (offset+j.val)
private theorem append {a l r : ℕ} (hl : Segment a l) (hr : Segment (a+l) r) : Segment a (l+r) :=
  join (P := Good) (offset := a) (left := l) (right := r) hl hr

private theorem eightBlocks {a : ℕ}
    (h0 : Segment a 16)
    (h1 : Segment (a+16) 16)
    (h2 : Segment (a+32) 16)
    (h3 : Segment (a+48) 16)
    (h4 : Segment (a+64) 16)
    (h5 : Segment (a+80) 16)
    (h6 : Segment (a+96) 16)
    (h7 : Segment (a+112) 16)
    : Segment a 128 :=
  (append (append (append h0 h1) (append h2 h3)) (append (append h4 h5) (append h6 h7)))

private theorem eightPages {a : ℕ}
    (h0 : Segment a 128)
    (h1 : Segment (a+128) 128)
    (h2 : Segment (a+256) 128)
    (h3 : Segment (a+384) 128)
    (h4 : Segment (a+512) 128)
    (h5 : Segment (a+640) 128)
    (h6 : Segment (a+768) 128)
    (h7 : Segment (a+896) 128)
    : Segment a 1024 :=
  (append (append (append h0 h1) (append h2 h3)) (append (append h4 h5) (append h6 h7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page0 : Segment 0 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page1 : Segment 128 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page2 : Segment 256 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page3 : Segment 384 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page4 : Segment 512 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page5 : Segment 640 13 :=
  by decide +kernel

private theorem allRows (i : Fin 653) : guardedRowValid db guard 21 i = true := by
  apply maskedRow_sound db mask witness encoded 8 21 i
  apply pairedRow_sound db mask witness 8 21 i (rowActions i) rfl (fun _ => rfl)
  simpa using (append (append page0 (append page1 page2)) (append page3 (append page4 page5))) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 8) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) : Dyadic G :=
  local_search_conclude (total := 653) (root := 652) G connected (by decide)
    distance cap floor ordinary atA atB near db witness [0,1,2,3,4,5,6,7,8]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.LocalDistance8

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  exact Erdos64BoundedCycles.LocalDistance8.complete G conn distance cap floor ordinary atA atB near
