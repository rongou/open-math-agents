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

/-! The finite certificate for a pair of marked vertices at distance 7. -/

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

namespace Erdos64BoundedCycles.LocalDistance7

open SimpleGraph

private def blockSizes : ℕ := 0x28b800022118b8763a1b4ce6d5a456195069acd5cd990000000194c37353f14f66b7c5a4f99d5594e35500000e6a2731753aa48698ccea2321b976d06aa5240002a4e25ebf9176ad66d991265954bf148b462c800069b4e00a66b294e4ac3d990f2735f1d8e0f9900000000ae60c0d8570fad050b0f19830510f70b00000000145a0b94a5b43d63a96dfae4a76aec2ee0000000040b8d13faec7c8c63ab4b7b8b6324278c00000000b65d6d6a644d555b366772322a7a7d5b8000000010894db090e9891150ae79f47f34bef45000000002e1b78746433a9b25f299bd7575b6c20200001ed304e2e9b5a290341c48e4c2c967398f2c4800000003a7e91936750386157426a423f646981800000000c753a2f94d438fb1a903950ad11d58dd00000fa6747a0cd85a37998be7f472c580f07bc5a40000000517643b6b3ba66c33397c366393cc0484000044158ba3a1d1791e8e5f414ff137841ca44d91c12a5610c501ae6507a9b2666e9d4ab06e45d05400009294402fcfaa8582b93d1b1e331f2d74224e4000220a267542758223179fd0a973d1758f1042480000000c9a88059da757d7369a277a9965d707a8000000011a5497d05ca256b680586864d88c5a67000000000c5b890ccd8c52d697d2d61c6c69f8af200000000404bc2ccccebf463da98cd34962f9535400000000537a71a6d8785eb9784e55362c7b5029800000000b6ac989678992da05ad4e2646cc7198700001a2a864a00f47640208fea952435d33f5f2ea40002058b0244198fa9b9d2210c854526cb8ad48c800000006f654f50464d433c6c783c739a936f74800000000d18ff5756b397ab8a4c91f21691af6c7000000001bdd50da1ae4d3a321d6d966e7ae21ba20000000023c5359e4cb338b546153ee1786b3dd9400004a8b9025d279cd1a83259cdef15db385d462900000000eae49923371497070084caf2eed6e1490000000014e9da14115f1196980f64935c12129ee000000005e57602723b9bee2d2ffe6b8cac72c17c0000000088a1dda32d81a149904c586743e89be3800007a60341025c3b1cd0a814db8e06b36c43919200017a7b4230d1eb53d10cfe4c25904ad2faea7e400023d663b63ab91d052c4013cc46b345a525bfc8000000063d972527f5a7c9d745f9f746f737883800008159228d1148b98d2469306006e2f349d0b72000000019e1e27cbb530d4d5a0f92e4f4b5273a6000000004c3666655c46deca463659283e66fbccc0000000097752e51813f86393030dbd4742d724c800000000c6bcbf629e9ead3caaaaef0927b7ebf311a414be344d9304742345c1ec3025c3d0ce393ba80002b0e28a3c1948e2c1494874403c4acd07e54c80000000c4594f4faf7b5b3562958f62608c687780000000104ff1526d4b4aec904facafec53d6f09000000003c30cece60df06898a590a5c9c8ee11fe0000365e267159e8cc3b3c9d8c43a0f85c3a348748000971f0aa657020cea4a241b0a7245c46c9a4a9000086359f0d648279aca66f361e930d723b9787200035f14be5f4ea71372717abf915684c2e179ae40000d8ea8d6630af925e1a522cd166bb9987a344800027b05c672571dcba331c8d12c6c63b42095c90000948f2e4462f2c0c1625c639a0ce7c24984d1200000001bddebb99ece13e1dd9b10e60bd72310a00000000269da02ec4b234373c2a1628c4de25be40000000079625a29bafb25227f5084677177689080000000088805a76789a92c6e363a69298aed4cf00000000084c2aaa7296170ed756d7d789cb52dce000000007075c04659d0cf5e5659312cabb33cbbc000060b11ef0c9dcdfa0aa3b1e202ad3298d168c900000000e5129323917daf069a9d5ba34cecda8300000a879278f8a8401489106552faada754749de4000000043c6352925a3aed140e7daa23036ae2d4000036974b44128b64e45c5b3b1c136744119cd490000000165dc86d2e346acd7747d994374dc7aaf0000000017347d35bdeddea3f3b4b295e4dfee5860000000042bbb5c23237be5237202e36ddb3c835c000000006d705e6a556896895d6e6d8e615e599480000859aa84f10aac9a1227237150a68c2596ccd200000001454950ece1c66af712ba115dba4d424e000000005eba38aa2e61c9c448d454d254d438d34000000004b82c4542dd287793a8581207a56536c800000000f0a95c7860a4db66f0ccf8ce50a27e7b03f188821803d1d46b20104324a43dcfd89d3e36680003cad30046289e6594120cfc624ca95fc8d20c8000593da4695398b8f07e1f0e870586ab61eee3900000001c341eefac9072f3ef8dcaca4325d075f00000b8582f8d89e5c31b014abd87b15225732a4e4000000051a5a435a72bd8c5485fc956d8d8ba4c40000000068906c384a406e72be75766a958f6b978000000009f1ed8bf7d1ae32b2c9ee51a596d0cd900000000305bda21967472114a138f2d549a931c2000000005cc641b5c71e343cafa829acaeac23bc400000000983339e05739b66249638a3c367e6a598

private def blockOffsets : ℕ := 0x2fc55bf012f1c1b9beadd22b45bac721afd86b5b3ab652a78ca7a1e94fba2f3a85d09ef7672729a77e60ca94e0e493c9035e38468cdce2d08892b21df085e620c6b80a45fc697cca1eb1b78b85d8c1745d1cb68709a1b9e36bd9da60f666cd91fe6234980175d8516f9c59ce15bba552714d74516e53f7b4e3912fc949ba51a574352503c93f14cf53a3bbf4e809388d8dc5234c1cc6182f600b5dc2bac0a40d26f2c9130226f882cb1e5f4721a1a3f062291706c5058116503c0e0cfc42bc408d1c1c08051580d22019d40000

private def blockData : ℕ := 0x1a87c84e42f21fc5c6000d43f3f97c9e3e3000dc6e43fe1ff0fd600371fa2761fe37c5f89cfb003517a2744e42f21b90fca300552e00dc5f89c001850800e27e17f0fc300dc5e8bd87f8e02a27307ec2f3c06e2f45ec3f44e60fd86ec2f4c0d21790bd179280b42fa1bd0fcf06cc2a3746e482a37a1bd0fe0c1400811802e40aa50228690dc86ec8440022380800023102437106e20fe0080102100590880045b805529c09a340001178146e8dc0001114051b88aa0dd41fc18280101f004000116a015a6704093486e437642200110c040001168121bc64c8710009f0c837907f0040080e802c8440022cc030dd33820ca0fe87e43f47e4375bc1100159c6e8df75307ec37535add338214c0ff41fc83f507e1037d5786fa0dc607e56b74cf99a3983fa1f90fd1f90df1ba376983f61bab5b48e0a2d004607fa0fe41fa83f081bade08800acf0df41beab60dd6d6e99fd0c7307f43f21fa3f21bd271a0400a7838dd1b8c1fb0dced842430cc0fdc3fd07eb07e36c60e1867486e437086f20de41fc0100201e00b2110008a500c1929a20fc87f43f21bab8de86ea0fe94c1fb0dd6d7465a83f21fd0fc86e0000149c6f4375bc2200292a0fc000028c260fd86f46ba32dd107e43fa1f90df1bd0dd41f92983f61bb0e2a642503f907fa0fc206e000014c786fa0df4607e508e2a646607ee1feac1f8c238a9ded4c1f90fe87e437c6f43773cc74ac32b0292a0fcc1fb0ddc90ba1d07953a103f907fa0fc206eb784400531e1b940df5a81fd8375cca590940fd6f0440056787fab07e30e652c8cc1f90fe87e4375bc22002938de86e507e60fd86e64873297f953a20fc87f43f21beb8de86ea0fcc1fb0dce909a591941f90fe87e437c6f43700000a22a0ff4c1fb0dca8dd2134b253b720ff1fd0fc30fdd2dae2248629d107e43fa1f90df1bd0dd1f987ec375346c9a758dca07ee1fe83f583f219a1b4a550c08ea3746ee2a372837507f060a004388043815448a1a20dc41bb2110008a824374837907f0040086f00b21100088500c09146d0fe87f43f683f295b0245375107e20fc41f8207e464c8710009b0b6778935480000a2343fa1fed0fcd03f000004c8627bc481390880047d0161bb0dc00008fa02c37550a41c1938b766871521006c1f84e6a12419da1fd0fd43f340fc40378902507e20fc20fd103f111837890674c84400238e37c6e00008e38df86fc3f29068934d583fb07ec3f581f9d91a481283f107e107e107e0ded646be29a7486e43721b841b883f8020042d8059088004710164b528690dc86f90a4374837907f0040085900b2110008de0323e6d4246800012b81a1bd0dd1bd2a837507e38344c44c4323680a8f9b50934a1fd0ff5a1fb41fa6010026c23af47cda8ca87f43f00000a2343f340fd300801321dac41543233c37e1be373837707e98828861929d3c1ff83fe1f9e07e4d5196b963819874be936ff7c426804c3831d49b5d1e213402e78e0661d2ba4dbfdf109a010e0ca4da687109a010739aa2f52ce8a0fd41f941fa94f3550dcb834c43892f9a988fffe45f0119a0d209d35311757c8be021b9f069887125735311fffc8be023834829a9889a9e45f014642eb3519180002b8eac8440022e80b0dd86e61b80000990d83f0c45ac04e98cd06904e9a988babe45b0131c1a414d4c44d4f22d80a4916b012d30dd86e61bac1f84e48b5819c3f61fb0fd607f088208420804f88a9b90ed3a70df86f8ddc1bb83f7854de1f883f21f90dd5e1ba837581fb28c0fcc1bade1570fc41f90fc86e0000149e1ba8375bc2200292b03f00000a108c0fcc1bd0f0aef0fc41f90fc86fc37506eb03fd4607e60dd8d61d783f081fc83f081b80000511f06fa0df4301f9a434844edc83f707ea0fc3341a413a8a622eaf912c0461fbe293376277c1f840fe41f840dd6f08800a309c0dda06ecad80fd606eb0e1d6f0fc41f90fc86e00001421c6f437b07eaea303f306ef2a885089e1f883f21f90dd6f08800a63c37506eb03f5bc11001590c0fcc1bad0a7885099db881fbc0fda07e33a8080c1445607efca81ccc26787e20fc87e4375bc2200293c37506e581f8c0fcc1b98aa092f099de1f883f21f90dd5c6f437b07e303f306e49850896dc83f707ea0fc183f7514130a133bc3f107e43f21bf0dd41bac0fc303f306e5b2614265b107ee0fd41f8183f8da439b26142e7441f883f107e081f838de65a35c37e1be373837707f4aa092bcc8c9a107e20fc41fa207e6ae092bcc8ca88b2110008c40b0dd86e00002642c37db07e04812579929b07f60fd60fec1f9240a478bae48474e1ff0fdc3f783f07c1ecdbcc94b87fc3f70fc9454e128f821852c805e07e3a4da24188ac0a1a0766bc5453a63a20fc41f883f440fc66a53406be2b9352b400000a22000014d04ad9ab607ed07e00000a48c0fc0a15d42740a2867e5d6c41f90df786e8dcab28c0fd86ef15665dd883f106fc3746e5bc11001595bc11001521181f98375a86274a276080fc206fbe0dd41bea30370a82b289d883f106fbc3746e181f983773969594cec41f8837e1ba370c0fcc1ba8416d2b2a9d883f106fc3746fa54607e60dde8b827289c41f8837e1ba3773cc74ac19581590607e60de503099394cec101fa40df7c1ba837581bb34124e533b107e20df86e8dc181f98377095924e553ad883f21bb86e8dc0c0fd86ef3972eb620fc41bb86e8dc0c0fcc1bad4712a513a0303f181f8c0fd53c3a81fade08800ace83fd0d84d089d366c76bc266101f9d01fd05b1daf0a9d885a1bd0de86fa0de0c14008560292972c243486e437f140001178121b8837107f0040085202a71df94b96523486e437000025a0800022d02437e5906f20fe0080109c05c211fe51758089a50fe87f43f683f12b5c210423fca2eb05150fe87fb43f340fc000014c5ca084108ff28bac1c61f90ff487e907e9ca02004c85372821042287e5175848f0ff87fc3f9968488e0a937e487151a01781f8ea0882b651f280e70c0d1d1607eb03f307e180fdc210423c5a5175838a420e37c6f8ddc37e1f8d0a084108f16945d6123a4a00004b871be37c6ee1bf0fd140847f8c22eb03134107e20fc00004f1107e081f8707d8423fc61175838a68e80001261c6f8df1b9c1bb83f21c7d8423fc61175848c1f883f083f040fca3ec2707a119400c758ff1fe3f383f404a37423280089a000012471be37c6ee0ddc1f90a0946e8465003150fe87ea1fa87e51ca0946e847b01251da1fd0fd43f683f0e0f89346841b88370000478486e4b20de41f9cf8934d041f883f107e081fa601002789b269f240941f883fd107e881fa60100268a6b34f920cd0fe87ea1fa87e49962ed6ffc048474c6f8df1b9c1bb83f23e18a049a70ff87ee1ff0fc840e7c36c534a41fc83f483f907e16239f0db14f3a20dc41b98a4374837907fc58a1a20fc41f883f040fc6f4a2cd1a000047871be37c6ee1bf0ff58a251669a5148384a2d72438a720200008d0e37c6f8dce0ddc1f800009a29fca581283f107ea29070945ae48714dc0441f841f8d2ff2c229a74e1bf0df86fe0dd259d1849a107e20fc20fd103f1bf9674632e1ff0ff87fe0ff54f6ff2ce8ca787fc3f70ffc1f9ed3ef94b0a771be37c6e706ee0fe61bc3fe1ff0fde0fc865628d91787fc3fe1f9e07e65629a035e5729aacd6800001444000029424b9aac0981fbc1f80000292303f0b9a7c586740a84d0a2512ecb9a144a674f07e20dce0de86e169f0f5f145022c7e43763746e61fb3da7c3d7c51cea8e8181f8c0fc607e8d12211281fade08800acf83fd1719226a3e90831d36b8c9135116a42146101f9f01fd0dc6489a88b5210e3acc383a516b23c428580f47293a9fadc9acc383a516b23c418583143149a8fac08b757228a18a4d47d60c7425143149a8f94a1476f81fa40dde0dd41b89450c526af852851c3f61f987ec3f219450c526a3e70dc948e90dc86e437885106e20fe9056ae0d637c6f8dd8d18948350c84e03c37e1fb1a312906a1907816361a21b90dc21486e00010681906f20fc00021280ae34c6f8dc000097838dd8d18948350c84602e0ddc1fb1a312906a19058159629bc3f107f8fc87eae3721bd0de94c1fb0dd6a9659ae1f883fc7e43f00000a4e3721bade1100149a1b800005184c1fb0de8a9659bbc3f107f8fc87f8dc86f43725307ec37595b5e09783f081fb83f907e000014c7c1b840df4607e53cadaf0cf83f081fee83fb07e33cadb376a787e20ff1f90ff1b90ddcf31d2b0cac0a4d0dcc1fb0ddc73ca7807953be0fc207ee0fe41fade110014c7c1b840df5d06f60dd251c0c12b7822002b3e0fc207fba0fec1f8cf28e0619e1f883fc7e43f5bc22002938dc86ea1b983f61b98e79470972a7787e20ff1f90ff5c6e437a1b983f61b9cbe890c32e1f883fc7e43fc6e43700000a23437d307ec3729c32fa24314edb707f20fe87e30fdd10cb5912431cef0fc41fe3f21fe3721bd0dc60fd86ee584d9218a5e0fc207fa0fec1f9a6584d9218e7441f883f083f081f8376a51ae1ff0fdc3ff07e2a0e9ab4d083f107e107f103f15795d350970ff87ee1fca708b1a31291e6a1949781f8f1cae9a8ce8a1bd0dc000208d0df41f8a56c0b51950fe87ea1fd0fc917385f863d1e1251dc6f8df1bb1a312906a190c81e1bf0fccad4a0dc7f8fd8ff87e2a1a9434106e20de9441bc83746a51a083f107e107e103f0e4754d424d15c6f8dc0000910e3763462520d4321102e0ddc1f9271d53519508000293c3fe1fb87fc3f154dce3aa1653ce98ff1fb1fb1f8d38efea2ca7970ff87ee1fb87e30471ff50b04847787fc3f70fde07e6c68c3761b986ecb60fc66861fb0fd87ec3f33b314eb0fd87fac3f61f9c5661493a72d4d30ce24be93623fff201026534627526c43abe40204e7a9a619c495d26c47ffe402054d18a93620d4f2010247e68e614b3cb534c33892fa4d88fffc87826534627526c43abe43c139ea69867125749b11fff90f054d18a93620d4f21e09c1c51cc29a742de220027c3e0ff9461534d5256094fec3ae3260000a4c64c00014c58237dfc42275b7c3f78dc41ba8376c607e60dde732c4225b7c3f7c37906fa0ddb181f98375bc732c42674e0fdc1fb83f1c07e4d49108966707e0e6f75947a685ceb64acc4a17c3a6b719600009e2cc46fe17844b5b000013459893fe1784cecc0d678fb1f5e173ae0fdc1f8e03f1c07e4c45e1126b6606a6b576bc2a5b3314c6b576bc2a7441b8837106e10378d9a58483686f43750df41fa05336696521a107e20fc20fc207e1e5e43336d58088d083f107e107f103f2c2b4329a683f0407eb784400524125e1ba40de450c07e30ca94d8000159da1f883f571b8837a1b80000531181f983759c5436d0fc41fbc6ee86e181f98373e4b0304ee87e20ff1b8837a1b80000524607e60dcd92b0c13a683f0407eb784400508786e903725281bac0dded6e87e20fc0000298e37106f43700000a70aa303f61bbc990bd0fc41fade110014471b883750dd6f08800a508607e60de4c2931bd0fc41fade1100149c6e20dd4375bc220028c2303f306f247cf3badd0fc41fab8dc41bd0dc607ec37334add0fc41fe37106e0000149a1bade110014c4607e60dcaa2a6b75ba1f883fc6e20de86e181f983746e6b5b78fe41fa83f060fe1711b3413add0fc41fe37106f437d4607e60ddee3fbd6e87e20ff71b8837a1b80000511181f98373540eec4ecf1fc83f283f0c1fbfd2563bb33a683f0407faf0dd206e5037581bbf6ad9c3f881fb40ff5607efe74f7bba1f883f637106f4370c0fcc1bada64876275ba1f883fc6e20de86e303f306ef9fbd6cf1fc83f507e30fdd1599a726ce943fa1fa87fa0fc999c369a31be37c6ee1bf0fc660fecc30cb1fe3f63f63f072e83fb364a79de1b90de85e303f4fa6b8901a20dd17bf80b42fa1bd0fd72fa6b9903486f8dd1b80405307ec377305de5f4d7720d21bd42e3746e000087f00983f61b98420f72fcee1886f290ff1fa3f46140008cc0842987ee70ec2107b97e771c46800012a121fe3f47e890002310308e00012f04c3f740761083dcbf3b8e268000126121fab8fd1fa30a00045e040000968261fb8f80d8441d48f19c16291090fe53847c0002938fd1fa240008b40c2380004ac130fdcc1f01b0883a91e338347443fc7e8fd120004560611c0002520987ee8c69a8470000938220fdc3fa1f924d2bc711394c437a9e51d01db07e36a33409907ee0fd41f800022702581fa5a8e72533a43f63f47e8c280011281187ef8d21fb1fa3f4480011181187ef9a020ff87f43f0000442075b07ea5d07e0000144787f43f249a578e22729886f53ca2603b60fc4c8583fe1fd0fc00011d04000029360fe8995740207fe0ff41f80002360c8256d61555ae82ddb47e8fca07ed1bba1bd0fdb7a2c5808262679d2b84a7783d6c0145e661d2b84af783d6c01581f9afb937420ff87f43f8c2800113059afb68d10ff1fa3f4480011104c3f766beda68a883fe1fd0fc00011e1583f5235f6d43f00000a4e3f47e89000234261fb4ed7b04e920fdc1fa83f0000458752c0fe078f60968a0020051133ce0f1ec3320fe800801497067078f629d3306d0f1bcb0cb181ebc1e379629d21f9102e3f47e30fcbe69434000111e01907ee0fd41faa15607eb666b4690fc000111a01c7e8fc62987ec1cec8d0c9a00000988220fc00009440f0fe87e4b60fc418c39d91a3963c240028d0200000a340ca000111201d35e313101621946815334230cec8d004641fb83f507fab03f668461bef91a018eb0641494f416a79258135e320a4a620b53c92c0924a010c24b025a118673df234051d18f09000a1c08e1650000883008d78c4c40588650e04d8230cec8705022c78480050a0400001428194000220402d35e31310162194281638230cec87050639e95ce08c37df21c1428e6fb58461bef90e0a1c75caa2832d3f6d340000274200002660b1e240027421694dd825310787ec7824002b3e0ff71bf0df87eaa9cb4a6ec333e1f07ff03fc6e706ee0ff5cb4a615a94ce87c1fb1e09000acfc0ff786fe0dd4b4a65d194ed800009a220fc207e4370837107ef0800f2700758a5a530a46339d800004e4207e080fc41b840dde1001e4a00a2929810d1180475ea43f15fcfb049adb1e120014e12500008d602e4d60cd33892b845e8dffe46b016bc626202c4329c24b4bf9f6196d8f09000a5092800046901726b06699c495c22f46fff23480b6bc626202c4329434b4bf9f619d0ccf3a5708b577c3c74011bccc3a5708b5f7c3c7401c7e58efec126aa63c24002842259400023280c86699d2b845b2ef88ca022ad31dfd8654931e120014c4000014c6500008c602a2146699d2b845b65df14990cd33a5708b65df118c04a5a63bfb0ce8050698efec52d9d0ff41fb46ee86f43f6dea50698efec73a578e8274988f53c81700b4af1cc4e9311ea7902e01695e3889d2623d4f205c0251bd8e937a1c3c4c0147ed2bc6274988f13c81700a83f695e3209d2623d4f205c0257b1d2a860f130064364d02894f9690fd8fd1f8c3fb04a3461fb1e240027e098be2b0dee16c1f82282d342bcac3fb07f3008013a81662510104a92000014a163c2400292c3f581fcc02004e6070a251010ce86561fac0fe601002710397251010cb5bc7ea9c0ff5c6fc37e1f800009b0a95ab928808a768fc503f237a1bd0fdec2800f05004a25c2b928808e768fca07e8dd437a1fbd85001e06009e6d5c99558239df0fcf01fe373837707e0000268ab572510bd4e6d1d3443080300857ba710c1ffc0257b1d3a860ffe0161f95d3403080300f54944751a968050a5088ec61269b47e503f551ba86f43f7b0a003fd80400004d85e5744763196c87e903f63c24002924370837107ef0800ff20163c48004c858e95d11d8ca74d90fd207e4370837107ef0800fee0163c48004f1625d10b463296e87fa680fd1b941ba83f37ae885a319ced883f0837106e20fc3a9eb9c756b8ac69271d287fca680fe86fa0ddec2800fe2013854d009400004dc1781a61d68000014c400004d41109a108983f4407fa106f20ddac189e8162193304c23829099df0fee07f8dd8bf17b837707e308205cac26e08eb643f481f800009a24370837107ef0800fce016a2403844ab240384ce80ca5025874d3620fd101faa4374837907ebf124225b6107e106e20dc41f8db7be3ab0969211d37c3f1c07f8dd8bf17b837707efd02484aea5b6f87ee1bf0dfc1f8fd5fa049095dce863c48004ec1b16c1f816534da3f54a07e8dc00004e41a1bd0fdec2800fae01a568be16d6c87e903f00000a490dd8f12001370441b883f784007d500b1e120014616aa5f0584e9ba1f8a03f551b941ba83f128fcf8b096c41fa203f63c24002924374837907e63c24002989a7f3e2c674d883f4407e4374837907e63c24002889fdad258cb6d883f0837106e103f07affdad39aee74a1faa680fe86fa0dc6b15b21fa40fc000029243763c48004d8441b883f784007c900b4a9d66e9b107e880fd521bc837907e7feb6b6c20fc20dc41b883f1b57fe7755b4f3a6f87e380ff1bb837707e7a06b04a5363d9200154e010d57e81ac33ad90fc207e10dc41b883f784007bf008e666961269bc7ef07f8df86fc3f314e6669632d90ff207e10de41bc83f784007bb00ea433999a594ef1ff0fd8df17e2fe1bf0fd45d82d67366b823a43fc7e8fc61fe2dad30990d083f70fe87e90b60fc96d6984c8d03174590080123816e56f2dad30b93412800004c41000013b064020048a077b15aa832a5f66e90fd20fc3ca5a13419ccf3a5708b577c3d58046f330e95c22d7df0f5601c7e707e3ca79d3419d15032ad9a6a9263c240029214ab669ba02daede04b087e6906f20fc91daede0ce883fe1fd0fda48a69b06d6324d6b606f8f12404fac2961c49013e0ff1fb6706ee0fc70e2eba3453a081ff83fd07f9f8a68d836bb7e6b5b037c7dfe04fac2961eff027c07f8fdb3837707e487b4dd1a29d6c1b72a8d0250aeb89449a01b955d7129969b75575c4aa730c7f2b88b6ae1917ce8c3f6c0fcc370b961694c9a70fdf03f70dc8eb9616954b30c7f29cbe5859917ce8837e1bd0dd607ea9f9d06883fe1fd0fc882d83f84fd372243420ff87f43f3a063a574ac089e0360fdd837ff4dca91ae5907ee0fd41f8000113405607e9558fff4cc81134907e00002742e0fd41f9d031d2ba56044b01581fafeab1ffe999062f07ec7824002b3e0ff786fc37e1faaa34bf558fff4cc851f81ffc0fdc1b9c1bb83fd3a418cbb529f81fb1e09000acfc0ff7c1bf83754831a94653d03fde81fa8372837507e690632e46339db6080fc101fc8374837907e2904602aa23008e9e0fd8f120013d07c1fe8bc37e1bf0fe2154f34b81fb1e24002760dc0fc00004ec1706e62b837707e000026f02f464e818e959d2b02b3bb03f63c120015c7607e000026d03ad2d83f05c2ce980000ace8af7462183e3012bd8e8d4307c602b03f3fe5cddb2bd8e8d4307c203a0ff41fa86ee86f43f6797612e04eda0aa98b05b76c81fb4837483f6b0627a058864c4153a30b09af7462183db010603f3fc58584e9984db530ee66f03f280080149c3ea1089d19aa0e312b1a32740c74add2b02921dda62dd6c0fdec0fdd83f1cd8b5b6d07fa0fd4377437a1fb3c3acd884e9f03ff81fb8373837707ea2b6a535b081f840fc9441b841b883f78400796034b36d4ad6f207f903f00000a6320dd20de41fbc2003c90100000a30bca6addf40ffa07ea0df541ba83f297f3509dec0fdb03f2c1f897f1b64675b0407e080fe41ba41bc83f6b0627a058864d8554d5ab5b6c207e106e20dc207e0fde6ae9733adb3f07ef07e32a36ad6d9ebc0fcf03f29223d4276c00ed9aa3209d3309551194d319193a063a57d2b0278aa8e688c259e80000268c9c734463338e5812329d36180fd07d1d52b3a30189a0240230fa3aa5674607176e1187d1d52b3a3048e883fe1fd0fd60fcbb0d040ffc1fe83f98d483f707ea0fc581fdcd1e0fd8f09000a109c0fc9786fc37e1f88aa7ae07ec7848005311c07e000014c5c1beb837707e000014e132e17418d28df9130fc57ba510c1fe0b8a7cdd58d4e8f81f9e03f706e706ee0fc95b52b42aa68477c8987ed614d9df266bdd28860f704c3fae833be4ce8f81fb1e120014a13c07f4be0dfc1ba4656b55e83f281f80000518686ea1bd0fdec2800f307579e646dd840fd207ec784800508420dc20dc41f98f048005518a0711184ed840fd207ec784800531106e106e20fc622d39184e6103f481fb1e12001447441b841b883f784007d0d166172c2730407e880fe41ba41bc83f3583972c6759f40fd53407ea0dca0dd41f9228dadb6d07ea1bd0de87e361f0896b69a75b6080fd101fc8374837907e3aa3184b6d840fc20dc41b883f0ef79aa25ada79dc6e437a1b8b80a60fd86ee638dac481a0c0b8dc86f4370000f15004c1fb0dd8b08e36b520d21f90fc41f90dca1441b883f6c15ac58471b5a90d63fc7fc3fc6ec68c4a40d4322c80f0df87ec68c4a40d4322302c43fc508e3560446887e43f907eca43700004420641bc83f00004570130ecff14238d585134c7f8fdc1f80000990e37634625206a1915405c1bb83f634625206a191f04cff0ecff14238d58916f83f081f800043901d07ead83f79f9fc367f0a2386d8163703fc81f800043701681f9607e7e7f0d9ec6288e1b6068f80fd101f80004350123820827076404759587ec3fb07ec68c4a40d4322e0b0dc45b07e2107336c949b1931a312918d43264343fa1fe83f00004541a1be83f000013e127c20e66d9396aa083f081f80000278be4cf08331bc808ece1fbc1f94b7dbc20cc6f2063820fe207e000009cc99fb2866379031d50fe87fa0fc00011a1a1be83f184146136c9c9a715ea69867125708b11fffc88202e2c14d30ce24adf1623fff910404c3f581fa7420c42379011670fdc37e1bf83f1ef37420c5a9b612e38eb041f8837106e103f0fc106637726e089a670fdc37e1bf83f1eeb04198ddc9b862d820fc41b8837081f89b4c08331bb9370c771fe3fe1fe37634625206a191b81e1bf0fcc786b0fd87f60fcc37b16c1f8c6e3fc7ee0fe971bb1a31290350c8cc0b837707e4e4535a841f883f081f800009b08837906e5bb935a083f081fa880001445fe3df90260fe207ea200005278f1efc833a6cc7e707e4e4a8f204b670fde0fc8eb654790674ce1ff83f1f019ab4d3670fde07e4fc3350969bd581d65fc33519deb050e5fc33529dc83f6d03f6c0fd03945e5f1939d8e0fdc1bb837781f918b770c74ba9d6cc7fc3f15b0a8d041f883f081fb28837906e79b0e9a571fe3f707e000026438ddc1bb83f16731089510000292d9c3fe1bf0dfc1f8a99d9cc12ba9d3663f637c6e703f1991eb04aea5b387ee1bf0dde07e35ec8f5825773ad9c3f781f91bb0cc6da904189adb5787f20ff41fc1f8001098125183f7219bb0cc6da90428b6c0000293c3f907fa0fe0800108817c060002988c1fb9843376198db520871d6db87f20ff41fc1f800107810c1fa19bb0e726da90438b6dc3f907fa0fe0800106810c1fa0866ec39c9b6a41123a0703f881fc1f80010581119bb0ac3b6d4821c5b1c0fc207e00010481681f9607f0410cdd84248e4920891d107e20fc207e20dc206eb0da1fd0ff41fa86fa0fce358ff1ff0ff1bb86fc3f3164736958ff1fb83fc6e706ee0fc00004c413c45695f07e903f00008782503f25581fbca5e26ebe018000acdc0fc101f80004341e81f8301f99613c04eae07e080fc0002160f40fc180fccb18d027c1f80007ab00940fc607e258411a0cf80fd901f800041c112de0209d19c3fe1bf0dfc1f8f98e3222e65820fc41b8837081f8f7c638c88ba9d36107e103f0ea329ad787fc3ff07fc37f06e6a91b5ae1fd10000288f83f3fbaa88c270e07e903f0000830940fdec0fde45755118ce9b083f881f92ba48c25ae0fd207e00010c4a07eaac0fdea5acd013c0fc101f8000411e81f8301fa96bfcd067c1fb203f00008499770104ef60b8fc87f43f30fcba08b683400021c80b83f907ed03fd85581fd1f90458c86ac500004720787e20ff41fd83f21b23f208b391a000086a038fc87f43f00002520987f12f1e4f90458189a08c0004330157943ad25e3c9f208b05146000218808000052400002942634625200d4329345692f1e4f9045828e850fda07e9baf2812d6643f081f90dd5106e20ff569a775e5067321f886f20de41f892feebca14edb325e93c58c8cecc41f8203f106e20bc417840dd53baec99aee74707f20fda07eb03fbbbee812c68c4a400d432a8eab2f4eefba0ce346252006a1959dec9fbbee853bf07ef1ff83f78df86fc3f6a4d9bbbee853a114192e94680000970b1a312901a864b84275bad3431a312901a864a8441f840fc86ea8837107e4ad51ea7412930f0ffc1fe37634625200d43298f0df87ec68c4a401a865258dd8f53a19d6d80001221e1ff83fc6ec68c4a401a86511e1bf0fcc51ea0cc8cb6dd10000962d8ff87e2b3f1ea0cc94eb6d8d189480d43248840fc101f8837081b98f5222c65b600004a787fe0ff1bb86fc3f19763d488b29d6c7e45b75a34c20fc207e21bea20dc41f8d0eb5d049ad8d90fc41f993363ad7432db36db66cf9b63ad7453a6081f8203f0837906e475a1991934db83f381f9e2fc5ee0dc9b38d3e6097045b6e1ff0df86fe0fc541db38d3e60970c758fc87f43f30fe412868c3f31421586eb0b60fc03581048d287ec68c4a406a192f058d189480d432420d0df41f80001248104835810c9aac22600014616521fa40fc86ec68c4a406a192e1106e20fc00009682d18920d6045294d8d18948c350ca4ca708b1a31291e6a1942194d8d18948c350ca10e3f381fe3763462520350c9583c37e1f800012a161a71241ac08e74de3f381fe3763462520350c9483c37e1f80001261617d1241ac08e5b21f9203fd21bb1a312901a86488641bc83f000024e085bf1485602008ec61fac0fc96fc521585d4063acc7e703fc6ef86fc3f6c38de4812cc7e703f78ddf0df87ee871bc90274a1fa86fa0fe4508ca35b21fa40fc86e106e20fc0000950b4232369ad90fc901fea4374837907e000049844f19184b5be1f9e03f00000a23c37f06e259e32319f07ef03f52c22c64653a6c107e20dc41b840fc7f9f92e8965dcb6c107e20dc41b840fca3cfc9744b2ee74a1fa86fa0fc0b28d6c41fa203f106e10370ec2da69b6083f106e20dc207e1e9fb335ccb6c107e20dc41bc40fdbb39fb335d4d0fe86f437d07e4b9a2af666bb9d6c87e903f21b928837107ed30a8d378fce07f8df86fc3f63462520350c962c3a5874d36c21f883f0725a442252a4f8000152194d800015216d98ff87e2ade7842275bc7e703fc6fc37e1f98b7c3a35b6d8ff87e2a666f08935b6ccc36db99bc265b21fa40ff486e20dc41fa84f6d62133b6ccc4acf6ae26854eb87e20ff41fd83f2b60b41ac7e43fa1f987f132ed04321aa50654cbb410c8d0000126163462520350c93085149976822934ab609d8c5265da08e529e0000525b04b1c3149ada08023a6c28c30935b4100458194e186126b682018eb1fb62fc5ee0ddc1fab69976d25dc8d610fc207ec86ec85e42f106e20fc736118cb8ee60571c4d6a1ff40fce86f42fa17e83f6616c231971dcc0ae48b087e103f6437642f2178837107ee66336118cb8ee6057247787e20ff41fd83f2dc0d685e1b8837581fac1a840004160787e20ff41fd83f2ec35080008240b83f907ed03f115607f31a4200020702e0fe41fb40fdee8c0c74afcac0970ac0fecf14d0103f040fc41baa42f2178837107e4ad49f70b89783f783fe1bb1a3129006a194c717e2fe1bf0fd8d189480350ca4b15d9f70b99d1e0fde0ff86ec68c4a401a86511c5f8bf86fc3f3127d404b996d99c3fc6f8df87e2a5f9f5012ea740203f0203f081b882f105e103739c319ae65e0fde0ff86ec5f8bf86fc3f19bb386335d4e9c1fc83f681f9607f609468194708a0b4d000000990b1a312900d4326432144041281f9207e20df485e42f106e20fd56a4b0a2525d4edbf07e381ff0dd8d1894801a8656717e2fe1bf0fcc4961449c12ee76d8203f2203f081b882f105e1037396144d735dceb63ad2820934783f1c0ff86ee1bf0ff56286b4a0865703f0e03fd706e706ee0fc0000288a861ad28229d8caa104b052d60908eb6c207e903f106ec41b883f34435a57632963632afc2582bb90908eb83f907ed03f581fcd25069c1fc83f681fac0fe0aed2090d04a0e0308aed2291a0845cf31d2bf2b0258c22e7b1a619c495a91ffe64b1258418457691c9a0000049118d189480d43248c2820845ea4008a1173cc74afcac094a1173d8d30ce24ad48fff3253389020845ea4008e8d03f3d338995c57a6b9169a5a0e11acf07fe0fdf0df86fc3f6a46699c4cae2bd35c8b4d2d0909a6c207e103f620dd8837107e33a334ce265715e9ae45a6968585b0036668cd338995c57a6b9169a5a1a1d61bd4402b0bd85f60fc600d61fb0dd86f60fd8800ca78012fc03587ec3761bac0fd8800ca68017c06d83f61fb0dcc1f8480a427181fb0bcb036c1fb0fd86e60fc84e303f306ec2f3c1a42f217b5c60008a40a4290bd281441788372c3486e4376b86000908222b62600089c090dc41b883f88100228c02a8c690dc86ed70c0012e1000025c2d898002250243725906f20fe204008a100c5514d21f90fc6c8600095090fd20fd39404009e2ace11d53507e20fc6cc6000930883f040fd30080134653c0000a4ca678d501348c8e0011f067191c0023e0983f307ed90c001221307e180fe72808013988dbe4096883f107e36430004b1107e081f870bd29a6883f107e3643000491107e881fa7191c002360c4b7ca04a41fc83f241f800193700252cb7ca0ce883f107e21fa41f99169c0022e0a2b146841b88376c4c001150486fac837907f10200448805d0ab34d107e20fc107e081fa601002688e2b86b02507e20fc107e881fa6010027348cce001110629ae1ac19d907f20fc907e00064b400a845940934a81296dd84594195245c042002920000053150dd8459419d150303f0ec22ae6852a4ac0fd36ec22ae6873a3186aec22c60452c720fc7bd5d08a33e100475eb5148669d30733fde11f404f828a4334e95b99fef08fa025148d730e8611f405282b6ad286bd6a290cd3a60e67fbc23d808d057c145219a74adccff7847b0128a46b9874308f60200004630152f35a123441b883700002458090df5906f20fd212f35a326820fc41f883f040fd300801345902f2621283f107f49c800121c0441fa207e9804009cc622f26233a483f907f20fcb342e0210014381a55148d730e8611c404206fb03f3850c07e76a207ea291b461d0c23780ae010800acb5581fcf890ba0901fa8a46d1874308da0254301ff26246d7c06621c495cd4d426bff2a8b6d883761fc83f00000a0408607ec377915324026e010800aca101fb7010e3767ad45219a74c1ccff7846701906eb03f483f5c0420029a08c0fcc1b958b0e375945c042002860a206ed80fcc52407eb03757cad55b00000a082c41bb0fe41f800005241d4607ec378176beddae0210014e1720dd607e907eb80840051c10c0fcc1bc50f98f8276d7010800a50a41bac0fe41f97008400564607e60dd6ad347c13b5c0420028c2906eb03f483f5c0420028608c0fcc1bccf64ae44e94c3209f3535114af9445b25620dd87f20fca61904f9a9a88a57ca10aa303f61bc0955f6aacc38104f9a9a89ad7ca4b6b808400531720dd607f20fcab30e0413e6a6a26b5f298ae02100149181f98375a7551f04e86d206fb03f2603f0a92b912d920dd607f20fcab30e0413e6a6a26b5f292303f306eb0eaa4ae4ce9b5420dd87f20fc607ec37226fb5b6e41f8183f7da425f04eb6dc837581fc83f0c0fcc1b97497c12db720fd8307ea8a8e92f867756d20dd607f20ff94607e60de0bdaa88b7a906eb03f907e000014a1181f983747cf7bb6e41f9480000a4860fe18b133b13adaa581fc83f25306ebcbdeb360000149720dd607ee41f8c0fcc1b954bc8ec4e86481bec0fc901fb181b99499d896d20dd607ec303f306e5d9499d99dd465440ddb01f9203f581bac7ef5b6881fa9000014475607f0dd91bb13b3906eb03f907e181f98375a56523766746481bec0fc901f8606e496ef5baf6e5b00000a4b906eb03f720fc607e60dca7a9dbc3556c08e9b4837581fc83f181f98374dff7dbaf6e5b6e41f8183f7d8b7f3cd55b023a661c49845cd47fe31a2005827c5cd42be31a2004cc3892b8b9a8ffc634400826a251a661c49845cd47fe319e005827c5cd42be319e004cc3892b8b9a8ffc633c008606a2d341a9940018cd002f51862209680000288800002842000c6580125e30c443303f00000531181f85e3b4aa229d0207e103f081f94618fe232f58cc438930a29a8d7fe4584c3209f45350a57c8b09f019887125745351affc8b08c82a29a8129e45849d78c31f1ca79d05418c32b4a65f978c32b4aa740101f840df607e11da56b4aa503f906eb03f183f6f19a2ab073a23ab03f581f983f0c07f5e943441b883721bb2c837907f1e946841f883f083f040fe402004884bc79eb4d083f107e107e881fa402004b17b4f3d09661d308bbbc18b3002330e95c5dde0c59801645c860c59801d534b69e7a339874c22eef062c4008cc3a571777831620059172183162006cb6e2ebd29d483f907f20fc85b168d3304a485e2126998b8921788cae010800ace9607e25c490bc4a740f92e2485efcb9881f90a296905dd9023a20dc41bb5c600088408428837081fa83af43441f883f36260008f8220fc207f11290a18c508016f1f702acc8d107e20fc6c4c0011d0441fc40fe2252143189f002f38fb8156a4d041faa2c0fc41bd28c0fcc1bad639c7dc0ab7283f00000a48b03f5c0420029220dc000028c2303f306f458e71f702adce820fc581f883725181f98375186516bd2201168aa40fc607e010c328b5e91018c1fbd663a603158144461f8837181fb0dcc42186516b3491028c1f8b03f7c0c74ac62b029220dc607e60de0430ca2d7a5d90a3a0203f5c042002988d80ff5481bac0de0c328a51a880457008400564d481f8c0fc0430ca2946a203183f5c042002922c0fc20dc607e60dccc2186514a3576428e820fd5187e20dc607ec37230ca2ec96a20316cda87e437187f8ddf1918651764b531d38e81207e303f030ca2f7a96a20516c87edb83f21b90bc60fd86f8be3461945ef52d4c7523a103f081f841fc40fde1a085040fd607f20de214607e60dd731a000025e08207eb03f5c10800978320dc000093c08c0fcc1bccd7458d189482750ca10ae021001410400009340928203fd81f88a180fcf51529b00002b3aa87458d189482750ca625c27d4dd17008400564e8b1a312904ea19445137d5013b0a02000526207ed607ebe986c409d1502e31436a922e02100149148c50dbadb620fd87e20dc181fb0ddc435a0c12c2207e47435a0c33a0cb79d3062b0254225481f8c0fc797bd6b60aa0d1e476276035d1e47667602897427627460000491081fac0fdf031d2b62b024a0c837181f983771e403c89600004a5840fd607ef818e95b1581230641b8c0fcc1bd0f201e44e8103f581fc837114607e60de0f146b25186a3c534dd1634625213a864f11867a479ac00004d11b4afd23c09c314461f9776c7c3a2819c1e3ac616c656d61f85a293b9226b1b0f46a5ac7c3a2819c162db6c41fb0fc41bb181fb0dca94d1a96b1f0e8a067068eb186a5383f78a4ee188d318645383f78a4ee189a632aa10a707ef149dc516394dd1634625239d43292258214e0fde293b8e3a0274215b90fde293b8e2d015a0856e43f78a4ee48e6903f181f851c417643ef140ce0b1d6bb0003d840161017607e20bc301f9c0d106ed7300043701dc1485ff40a20bc41b9c1a20fdae300044e04e15b0600086a02437106e20fe008010f60156c3641fb5c60008940800022502d830004330121b88b20de41fc010021e403b1a4a28832c9cd609f1823fa9e4fc121fa41fa51810025c2000048205f80d334d000013c4510658b9ac13e5047f53c9e8220fc103f480400950ca00009782f78c14c04a68e8a20cb2735827c608fea793b0487e481fa51810024c200004b4169e30530333926d5124c8e821390441fa207e90080122134f1831de14ec84f8c10a78c19801043f240fc51065889f2823c29e4dc1d4c536227ca0853c60c4008107e881f8a20cb213e3047853c9a8392d335a47125738c11ff8c1780148538c10a78c178010fd3ca9809d1b130004541107e081f8c57e0a28de51b1300044c1107e881f800009083828a6894907e00060a4009e614d4a6c0000ace828100014c4febe61409d039ebe61419d883f106edb61fc83f181fb0dca45257cc2853a0203f0999d9c12c0fc4399d9c3396645484f8c11f53c8a21948a909f18236a79144656915213e3047d4f2288cac22a427c608fa9e451907f903f93e2412a08ea38f3b004a41aa427c608f53c8260274eacd369de49422e00104404b07c610c215c02d8980023260fc301fc500181b003cb8a34207ed8300040f0121b8c2c837907f0040085500ec34107e081fa204008840f8afcc451a22820fd103f4408011f0400009683988a699443f240fcc835c0020480b8ec4d46c1d15000604400b8ba3b102607e0607e1d1c4a70ce81d1c5894cdd1d2a54aa740000226080a4706b41288820508e0d6827421f9207e302bcd340000234215000600c00b8fe0de04a427c60853c600400b9441966c6c84f8c11fea794900659b1b213e3047d4f22c33affe0de0ce836bb0003c740114bf04912997213e30429e33f401d01393fe0922553b643f46eda3fc7e45e60ff1be2f2b3bff0a403ba119422e00107812c1f1843083500983f0c07f10200467192e68d185241f80019ee0090a286845000110813e9f0a68d7288a00023e0a9f0a69b29e0000511549420fd103f320d700081c0a4cf8a04a54c0000a48a04000531179d4cf8a0ce873948000990a573be2832c16cf5cef8a14e800002689203f334cfaf6865b6106ec20fd87f20fc607ec37298533ebda29d041bb2b107ec3f907e303f61b9492f8a049ad20fdb6cc60fcdbd25f14196907edb6d6307f4de92f8a0ce820dd883f61fc83f181fb0dc93992f8a14e907edb66307f3d293992f8a1ce841bb107ec3f181fb0dc92fb74864d720fdb6c307e581a8420a7e3becd048b907edb66307f481a8420a7e3becd048e8837083f61fc83f0c0fd86ee21b3cda321a20dcc41fb0fe41f8607ec3724c21b3cda7235b083f440fc29ba421e72680c4d6c05d2dd374843ce4d038b618a52dd374843ce4d038e840fda1486e482c837907ef06a080010581107e081fc01002038096e1a820004120441fa207e8020040501b8d000008060291400198a00bce68e5000040101000009b82000cc3004ed040fd9400004d41181f822163230000567441faa43761f894607ec377066bad83fd8a8a4334e95b99fde10e40587e0c0fd86e2912741319180002b3a20fc43761f986e270b74134520cd23892b8c1a8e5ff93a10d23892b8c1a8ffc65c8020494bd241745301f9651818671256e6351fff90cc04206fb03f4c07e0b9e7740207e181f8ce56854101f88fb3b7643f346f8fc8bc60ff1be2fa19a527a4edb107e21bb0fd8607ec37705c1e704e8032a9a0943ae55531d15e99768a46b98e86108c074de684a26a5fa8ba533a6c41f886ec3f0607ec37701e65d6c41f990dd87e0c0fd86e1d3c2513a107e881f9d12834661c495c1cd47fe3274010480f2882434661c495c1cd47fe326c01080f288246b6661c495c1cd47fe326401107e43761fb94607ec377a1f37f11935b330e24ae0e6a3ff192e00ea20fc86ec3f000009d08c0fd86e87cdfc4650305a000c95005e4507cdfc4a683e6f9695ce8000010e1000324401291db5dfc4a50a16800323c012183b6bbf89cdc181f77fac2811d0080fc206fb03f4c07e47cdfdf95268000010c400191200940f9bfbf2a5047400190e0080c1f37f7e5ce8303cdfba65023a907e38340f9869c282634115628607e3363260000a30b2800012181440fcb0228627b1a8f53c85c0800004f85607eb42f09a8c980002842000014210000241022407e58114313d8d47a9e42a07400002742180fd5a5c2027550106ec3f907e303f61b8b4bdd48676720fc183f83ca5eea453b1c40fd3100013c579dc4be19d000025208901f960450c4f6351ea790681600002688603f45e37812d8d883761fc83f6303f61bc45a5e37833ad9883761fc83f65181fb0dde2e94d6d9c83f60c1f9add2b6ce41fb6860fe96e975b041bb0fe41f8c0fd86e02aeb76ce41f8183f9dbc51d04ec8c74ac8ac0930ca263a574560498458114619c495b98d47ffe43c1481bec0fd301f8f2a6b600004885103f2c08a189ec6a3d4f21a095581fccf956e663a5645604b1440fcb0228c33892b9b1a8fffc85827ccc74ae22b0292b03f7c4279dd6d103f62c0fe331f9d6da207ec581fd263f3ba52b106ec3f907e303f61b94ba0c156646b3720fd98c1f9a93cba0c156e4d354000024420603f67272e8308b022a1000052430dbe7272e8308b063a0cce4e7fd061160c5802d18e4e7fd061161474106ec3f181fb0dd9770c156a46b0181f89c8ab86116044d36e41f8307e59a9c8ab861160c5b720fc6307f44d4e455c308b063a103f6b980020480920a20dc207e7068d8300040701107e103f8094850c621802fb86c5f018948ea18f7c046c180020280883f881fc04a4286310401b8d2452215207e303f19aa9288a000004d2065180c4a4750c7b602946031290ea19004057308a8c9800029c2000014e18be031291d431ec80b5cc946031290eea194e1735928c062521dd4329c2d7e0007b202903f000013505607eb6f709bb19300005286962f80c4a4750c7ae02d7325180c4a43ba865285cd64a30189487750ca50b5f8001eb80a40fc00004cc1581fad97c26a9319300005184465800026303194062523a863d501465018948750c86c0aec2bc202748be031291d431e980b5cc946031290eea19421735928c062521dd432842d7e0007a602903f000013e1581fad8baa6a2f80c4a4750c7a202d7325180c4a43ba86531735928c062521dd43298b5f8001e880e8203f000013a10c07ef92d5013a0946031291d431e7808f92eb52198ca031291d431e6809c2b975a914e81194062523a863cb012758af3517c062523a863c9011a00002688603f7fe3781335065180c4a4750c78e0328c062521d4320d02ffc455219dd69418b28c062523a863c5014a3018948750c82c0ae5d29a0000268c65800026c2232c000131063280c4a4750c786028ca031290ea1904815d36bad735928c062523ba864c85cd64a3018948eea1939000081c0800078202735928c062523ba864f856676c7413a0c4ef75a683123dce82582c9e3dce867408ca031291d431f9022ca375a68073c74cee8a5194062523a863ea0471cf1d33ba39d83e231291d431f302241f9203fb6be2812681a27125728291ff8c130063280c4a4750c7c408b65b5f1419681c495ce2a47fe30440184e231291d431ef02534b6be2833b1940c33892b523fe63da0651818671256a47fcc7b408203f6b8c74af5603da04c74ac5603da07607e980fc1a2ce449aa9289460619c495a91ff31eb034b28c062523a863d60528c062521d432020bdb268b39328c98000292000014c5f194cc74afa2b0292232818671256a47fcc7a40c64c00014618ca031291d431e903194062521d4321c2598b268b3953a08ca0619c495a91ff31e7020b0b64d1672a528c0c33892b523fe63ca040000298ca3018948ea18f2819c22e0010617396c9a2ce5ce8251818671256a47fcc78c0ca3018948ea18f1811ae09a2ce54a32818671256a47fcc7840c65018948ea18f0811e2b8268b3973b09c4c33892b523fe63fc183e231291d431fe082407e480fdb36be59ca9465030ce24ad48ff98fd063280c4a4750c7e822bc59b5f2ce5ceb1ed18948ea18fb0420fe207e98941a19068c4a4750c7c825cb2c5a1a1aec000f7045ab2c5a3418f68c4a4750c7a82d7e0007a83103fa5581fad86658849a0c7b462523a863cc16bf0003cc1d4901f800009b08603f72866588cb4c83462523a863c4139650ccb129c6641a619c495a91ff31fc2903f181f89650c1aac4e74619068c4a4750c7d09ca1a1df12960d760007b09253d2877c4a7430c35b5e2326830670d6d7894b4c3386b6bc4e76db643fc7e437217e37c5e8238604b5a63a31d1a0ac3f10bc607ec372b7baf40d000079602c3f10bd45239ace860f2c04607ec3764ebed6641a43721ba8a47358743089c0c8372179c2882f106e5d275f6b521a43f21fb8b20fd45245ac3a1844a0486e20dc41fc408011281567e7a9aba58111a43f21f800012505207ea2922d61d0c223024375148e6b07430928320de41fc408011181c33f3d4d5d2c189a28a473583a1848c1151280032c805c59a13521045148e6b01d0c298a8a4735807430ad0a8a473580e861497358860cae0159f79c204e800004b845148e6b01d0c2889cd621832a804ab3bd884a1b3bd88ce8150cfb251291080000052453de7d9299d0073552a532d92100024890fd20fd2291cd60e861247674366a8b0cec083f040fc960cdaea8b14e883f107ea2922d61d0c23c24374837907f1020047870b4268d021f8e6b10c191402e72e1024d0db5000321804a457672e10a5b000005116800320804ae2bb397087380fb72f4e5dc302831d0207ed8303f02bb3977b1396083f040fc3e34bd39775d1018e883f107f22c40fc41b840fceb50d0000045c139ac43063700b5396bd1a252240008a8220fc207f11290a18c6a017da792b126800004f17c0c0004f1224000898220fe207f11290a18c6601b4f25625a0000444139ac43063100a3d4f2566760acf529a556a74041fc40fd5d2f92b326b66a00004584e6b10c18ac029d2f92b32d00000a220407e0c07e493a5f256a73087e43731baa4eaee083494cc74d860e3a5a6955a96665148e6b3a183e85207e303f099d2d34aadce8107eafebd0d6c0001e420c07e613eac48d365148e6b3a183f1481f8c0fc3f09f5664d005b5d37e13eadcb14734cc3d3ed738b0e3ac3f10bc607ef035a82886e307e5983400010cc044376c1460fe61a43f21f90dde14206e42f1c14417883738d107e000022b80a97c5181f8cdd40000027a0800306805c308aa2234000013b0400182c0217e137321f8207e21b841b883f41dea8582743083f000303804198e6b6d8e664c7376940c500060300b82729a000026c235000009882000c020110c9da8446000159d21fc40fc43700001321106e20fce72862709d887e907e0cabd64e33ad90fd103f10dc20dc41fa0df239c25b643f440fc4370837107ea37c8e709d041fa101f841bc83743e4ed341c83f0003350119be4e12c8ae6f938ce9290fd840fe420004b8486e106e20fe4020048e06132a9a0000278c22c00027890fde40fe420004a8486e906f20fe4020048a061532eb4255425132de4a94ce90fde40fe420004b14837907e9bd974d6d887e481f872de2512db3107e106e20dc207e11e396b031abb9d6c00011581907ee5181f88e51ad800002542000c8405c05d43824d6da8000049840018f8089c5d43865b6d9b201002442672ce2ea1c534960002230339600022302081fa0a2ea1c33a6d8c6ad3630638a5b6196b69b1831c73ad827429448d6d8175e74294c9adb079af3a14aa5b61eb7472e6bce852b9db096a86b9c6c51408e800008982040fc607e21b5e8d041fb28203f106e103f06862b126951308001321107e103f9894850c60e030969a18acca9308980005244c20004f1107e103f9894850c60a034969a18acce83881fa1b69a18ad4b6db3328a4db4d0c56e74d820dc41ba3633e4d7526b6c040fc207e3eea6c67c9aee5b6c040fc207e52ea6c67c9aee7404374a1a1ca4147bad1ad883f106e00004a84206e42fd44178837148e74126b041fb081fcc400093090dd8837107e4abd239d0cb241fbc81fcc400091090ddc837907f49a04009cded7a473a29d6020fc207ee1523b15664d6c041fc40fdaa691d8ab52cd9212a61d8ab53a040fc101fb907e8e547048d6cc41f8207e2748e5470c9ad9883f440fcdd748e54714b6183f307ed152d7895bcbb9d10dd36941a21f874da50d031441b8c0fc43dad1a0650000242080032c1712c35a0935883f10fc86eaa40dc85e0000264220bc41b8d2c410cc59a6497058b10fda40fe8080014921b8837107f4008013c5584d2c410cc59a6497068e8c880fdc83f3a58821882b34c92e0d16db3107e081f8974d2c410c4159a6497078e820fda203f106e20bc417840fd2c208732e69fa42244d6c041f8837106e103f6cda5882198b34fa440b16c1883f106e20dc207ee9b4b104331669f488163ac87e43769037217840fc417883701043997349434dc911ad90fda40fd90dc20dc41f9208410cc59a543970589ad90fd9203f64374837907ee381082198b34a872e0d16341470210433166950e5c1e347021043d2acd2a1cb8021d217909c84e20bc41bbc01a437b07e6900a303f306e5b80690fc86e42f2178837107f9e02ab603441fef02c83700034ca004301f8e06bd0003f680487e437b07e000698c0091028c0fcc1ba5f283441f840fc87e437ac1485e42f906f20fc00076480289efb43441bb60900048417a001a5f00243711485f60dda14607e60dd85e50cef8246883f7c94003f380487f20ddb2480025c360fe48006974008c0fcc1b961b8677c326883f7c94003f280487f20ddb24800254360fe4800696c00ce4500101201181f98378d5b8677c5283573a4ba50015460d5d272e9400551106ed8048002a8e90dd5217d837181fb0bc65d5b8677c7366f310e99514d7784884b4798874ca6a6bbc244360fc56bcc43a570535de1221d81f8b0798874adaa6bbc244200008c20360fc4aab61141f8023391400401805aa8207e00010060102aad8474cb008c81fc10003ee8050aab612f732c063901fbd0003ed8059556c238312c063a20fded5000fb20121f90dec1f80007d900ada50010f404607e60ddc33df78c8d1ca5b4a0021d80840fc00021d808c0fc470cf7de526809880009d093a71c33df79ca6200026c3ae12630473cf008fac87e43f10de41f9abd040c4608e79e031de90fc87e21ba40fc55040c7e308e79e051ccb07eb07f60dc8644b9ebeb970c76107e20fc20dc207e3a840c4a906dcb863a06407e62d2b572ea4d33107fac10003e3804307e7738b4ad5cbb96720fe125b54a00288ec9aa001f1402183fa538e2a43572e08c1f90fe41bd83f9354003e1804607e60dd8e38a5885cb823b221d2b8287783e080441bd83f21b90bec1bb0bc1c50873572e08a40fca482a10c211809a9c50873572e18e850a000023d0360fce354b22891000121816ecd000009b0800009b826c090004d849100012081dec54d417444800154755481fbd0003db80400009783aac0fdad2fb36660b6080fde8001ed40200004b410603f72d63c09d8203f7a0007b3008180fdca5978267c20c80fde8001ec402a5747413a091000127075314d19a40fcd5607ed69e99ad00000a22040fc0002078087e74c04e643f060fde1f9d77619d01901f94fa9d04b31480001391d7e7d4e86740910001261d4453400b94d135ba7a51013b009000565a080fc000049153b27a2067083f0307ee53b27c6b453a6c120009082114207e19ca34d2c08f5348612e1148f5108612e10407e44aa9c1268a92948f5108612a121f80003ca80400009508c1fb85a4aa9c32d809000525a5811ea690c24c2e6c606c0014900000a6220fd04000f26016c12000930983f2286d2554e29d1a5811ea690c2442c41fa08001e4402d824001221183f72b494434e29621f80003c7804307e27b494434e39d1990fc0001e3402183f174fa3340970459883f410003c5804307e42ba7d19a04b863a0207e0001e240200bf3412ea46998203f18c17e6825dc9a60399c304f9a12e08b30519c304f9a12e08ed8a107e106e20dc207e6cc3400011904d848002320883f0837106f103f45a28d66cb1800045c1107e20fc08b2c8569a6b38cb00004c86500008a82103f081f88cb00004f862f4c36812d660000278c60001130441f883f000002742d3d30da0ced9e83f4f18b0da14e7103f66b03f29ce9ab0da14eb3907f20de41b9203f6843a409359a40fd207e0dd4c21d20cb37103f881f851e9843a419d33307e60dcc1b8603fd0aab812698c207e103f0dd4c2aae0cb33081f840fc51a98555c19d30303f181f81a286820fc20de207e63469a34440fde8001f18091ea10c1c8200bd000dd9005b581fb5e669a049a63907e20fc41f8307f25ccd341966c207e103f0e74d6669a0ce840fe41fc83778521790be41bc83f0001c7600b3fe741a291ea4860f6c045310e95b54bbc1ed80800041a06c1bd83740da7f9321ad14298874ae2a5de0f6406c1fd83f2922a4860f6405b9b06d3fca91a000025609af31d2b2ab025608a621d2b8a97783d701b07f60fca48a92183d701d7b60da7f9726960fc41baa43769d2b560372c01217d83725181fb0bc0cf6c2d1fc811583f106ef40037240121bb5e63a561558149217d837181fb0bc4467b6168fe418e8081fc83f79d2b1580f4405206e580fd606ec67b6128e7f20c5f45000f3c04b07e20dc86e217d837181fb0bc0433db09473f90a3a093cc74acaac09082ac8800090824b391dedde04bb94de63a5655604b8653c0000a4cc8000970ca7800014c654e19edbc04b823a020cd0b6f012e08a53c0000a4b21c3342dbc04b863a36103f2ab03f781af7dbc04b822da40fcd798e9585560525607ed5d1af7dbc04b863a1101f81af7d843425c316903f1607ee3d1af7d843425c51d0298874ae2a5de0fe81b07e5245490c1fd03896ef323234005d292dde64a4d041b886ed3a56ac06d780242fb06fa8c0fd85e259496ef3272b07e20dc437d217d837181fb0bc3ca293b78c808d0e958ac07d408107e21f90dec1f98370f28a4ef2572063a19840fcb03f2828a4ede025c114e04293b780970474081f841b8837081f88f069103f0837106f103f31a286840fc41fd2883769d2b560368401217d837514607ec2f07c69a34207e20fde8006cf80220ddaf31d2b2ab024c242fb06e303f61784df340936474ac5603ce04240fca621d2b6a97783ce055581fbc4e9be6832f9a80079408881f948f524307940ca6d798e95e5560525607ed36ce9be6853af9a80078c08881f948f5243078c0ac0fca674df95394a474ac5603c2043203f18ce9bf2a739d081f883f106e217d837181fb0bc3f5c2091af928007e820203f79d2b1580fd06206ed80fd606e577eb84326879d2b1580fb04903f298874adaa5de0fb05607e517aefd708a5e74ac5603e41240fca621d2b6a97783e412c0fe82f5dfae114e8481fa95607ef1fd45c48d0881f9af31d2b2ab024c2b03f697dfd45cc9a150203f000012210c07e277dfd45d4a1130000a49203f35e63a5655604b10c07e219df7f51773ac120fc707f0b3bffaa33ef2c241f8707f0d679fcf6b1ca8ff092d010e8881f9607e54f71fd3505bf0ae488d06407e0cc771fa540ef8470689a0480fc0c07e2c663b8fd2a077c2383c5a37258cc771fa540ef84700439607f6455198ee3f4a81df480087487e437b07e0006bb802303f306f303441fa40fc86fc8290bc85f20de41f8000eba019834360a00010dc06c1fd837b06ef0d0583fb07eb0adf8d0e2960fec1f8000124817cd0a9290fc43721bc83f195e9e45525d014000a6220fc20dc41b840fc74050002842f63fe4dd0d90fc43721ba40fcd5358d35b107e106e20de207e3a0280014455fac6813a8620fc20dc41b840fc3ea7516b46a107e106e20dc207e3d9d9eb5445a60fcc1b98370c07e91f67a13b3040fc607e303f08e71104e86107e20dc41bc40fd6b1ef425b040fc207e1be3ac7bd19d6d887ec86e437907e12c1ab14d6d841fb106e20dc207e3a05000278bac7566b7ac43f643721ba40fc00001344e91d5813b6da41fc83f616d239d3419d6d841fb106e20dc207e3aed7ad34a860fcc1b98370c07ecb5af425b60000149083f620dc41bc40fc9096b5e8ceb6d8103f081f85a59d3de8cb6d8103f081f9a94b3a7bd19d070a103f181f8c0fc1d14682922a810c24502480ff607fb03fcbbee8126ec0fc41bea437a5217b8a303f6178f22a4f996848abd08615219be988000a90ec0fc41be90dda8006a080242fb06e303f306ec2f047c9b07e43f906f408000a4ac0fc303f306efc8a64a09d041f90fc41bd83f181f983765d85a94ca48a9c086159dd81f883721bb5000d3b00485f60dc607e60dd85eb10ae3e0466859122a561844206659122a561844204207e907f1037596448a95861108192001a7200a603f76c3db88253a1c83f21f886f20fc5606695b5840fc41f841b840fc7405000292e6f9a2b09d0c207e20fc20dc207e39f623584b4d80fcc1f98370c07e63ec46b19c103f0fe36c7bc89c1811d0a92883f060fdc9095f5497405000292000014c441f8307f4484afba1883f060fd52dc5c4b0c41f841bc40fc48691e04e8d90fc43730ff1bb2c5467d65b10fc63f6684b1519f69d66480ff607fb03fa9ca346c20fc183f3b5d5270934cc195f5d5271966c2d6faea9394e883710df607e42f0c0fd85e58943441bf290df607e42f181f98376179141ad88c8d107e43f906f220002542b03f0607e60de3475c506b62726ea20fc87f20de440004985607e0c0fcc1bda8f7285622011511107e43f906e581fe8c0fcc1bbe1551ee50ac4406349081fa41fc40dd606f0aa8f72b444023a0081f829e7b942b11018b3483f060fcd1653cf7285622051d107e43f906e581f8607e60ddf05077cf1291a0103f17b94374d10089a2a20fc87e20dc303f306e577b94374d1018a0fc000029243f906e581f8607e60dd64b39b118d35f20e3a6483f060fdd2ca0b6231a6be41c59a41f8307f44b282d88c69af9071d083f0837106e103f3e60d641420fc20dc41bc40fd30d081f883f185106ed40037c80485f60dea14607e60dd85eb1a103f107e22883791485f60dc607ec2f314534d4080fde46aa43073a02ca180fc9f8a6b600008a2020000144641fb460fe6717c5013b881fc8372c0fe48006f1008c0fcc1b95e2fce7433a6e207f20dcb03f92001bbc02303f306e58faeb412dc40fe41bcc40004f1581f8607e60ddf7b7d75a19d37103f906e581fc9000dd601181f98372b7dd27096e207f20de62000272b03f0c0fcc1bbef6fb605394eb620fe41bac0fc607e60dd63c2d34dc40fe41bc88000970ac0fc303f306e597c6841280fda180fcd77c68433b881fc8372c0fc181f9837a2be37338ceb7103f906f220002442b03f92001b7c02303f306e5864ada69b720fc183f69d592b096807f564ac674da74c8aac094c40fca621d329aaef070202b03f2b7f51d12b29d081f883f106eca42fb06e303f6179ca51a0101fbc8d54860ee810603f36f2b4d361992deda504b7103f906fab03f0c0fcc1bbe637b69433b881fc837581f8c0fcc1bcc671db4a29d01cab68d3620fe41bac0fc303f306e2ee6b0934dc83f0307eef75dcd632db907e060fe8f75dcd633ad80002230362c83f0c1f955751a000012904080fcca180fcc6a85c49a150000099087e3542e65b00004741000024a0c83f0000052460fc2afc6a85d4e800e7e33c28ba957bf19e145dceb6483f0c1f918a1e5cc9adb6a841f883f612c54718a4e32db70898000524103f081fb21130000a63073c718a4e53ad920fe41bc8372407e51c71c29ca5b6c903f481f8329e38e38539ceb66cc1f9837306e180fd471ea7a7296cd8103f081f8653c71ea7a739d03f545c48d36907e183f0ffd5173269b03bdcffd51752db03b773ff545dce86303f181f8de50d3720fc41f883f0c1fb57bda340407ef23552183b16d8603f5ad77824d66d840fc207e069fd6bbc32c06c8eb7f5aef14e883f106e20bc417840ff1e59a1203441f8837106e103f379e59a1206f60a20fc41b8837881f9c5fcf2cd2906c080021c80c1f40010e40441f8837b07e00069300920a303f306ea2fe79669486b63100049e04785481f800022380cc0fe607e1b8bf9e59a7235b14400131810616c1fd837b06e75b8bf3d6d01136c1fb6244001421081f883f106e4a20bec1b98b303f6178b55b8bf3d6d031583fd6c444001544207e20fc41baa20bec1bcc0fcc1bb0bc7ed56e2fcf5b4146863a642ac08fc0ccc74c855811f8192001a2403131d32156047e06063a6455810bc060f31d32aac085e02080fcc74c815811f81598e990ab023f02980fc0ed0b525eb6818dd1a45001495cda8a0027609b107e20dec1fb5000d0e01000024503303f306e7ed56e2e457ada0e3b60fd5d4207e20fc41b882fb06f303f306ec2f2d56e2f417ada0a2dc40fe41bd08000288ac0fe880068300ca98000149981f98379f8ed44ac66863a642ac08dc0ccc74c855811b8192001a0403131d32156046e05b0407eb334e99455812f05301f80eaf6ac65ab9c514004cc137103f906f60fe28006fe02d8c40012d06607e60de5aceeac659b720fd748a28009882183f36ced6775653aa9b00008420220fc4a00004a41183f89b650b896c488002926e2400107c0641f9b122000a62d8c4001270460fdb2bb650b99d36907e060fdb05b650b996d841f80000292000048c1368b6ca1753a36907e6c620009082307ed76a6225ccb6d907e6c620009708c1fbced4c44ba9cd843f18fdda66a210899e8474103f107e20dec1f882fb06e981fb0bc8b3169a54207e20fc41bd83f105f303f306ec2f33966212850a0020780c1f4a80081e03103f906f420000a4ac0fc981f98379fa672cc4675b7103f48372c0fdcc0fcc1bc74ece2c465b36192fb3b38b129d040fc41f88375b450011904417d83765306ec2f49ca3612280080e0307caa0020380c40fe41bac1fc9000d8406607e60dcbce93b4d848a0020280c1f2a80080a03103f906eb07f240035f019c850011506607e60ddf5749c25a103f107e20dc417d837981fb0bc65d5d2719dd83fb07e583fb07e52eb2eef54f3a2c1f99f5f469b8900043a0520fc307e68f87971269b890004360520fda8c1fcc5f0f2e65b0d1a4b8be1e5d4ec1cb58af879773a6c18d3a8f2ea5b0583fb07e8c771a754e53b031d2b2ac08440c1e63a57558108810407e00069602980fc7950d114207e20fc41bb4e95ab01a480882fb06fe2cc0fd85e098ce448d8a001a380840fc41f88376c4c74ae2ac0970882fb06f303f61786498ce4c9aa9103f906f23a56ac068a0360fe500004a86607e60ddb676498ce54a92440fe41bce263a5715604986c1fcd000d0c06607e60de3b79c1013a440fd5906f60fe500004886607e60dea338202529b6263a57c5581492207f20de7131d2b8ab0258d83f981f9837b2a33820674440fe41bd83f981f9837a8b658206560fec1fb160fd4e8b65ae14f3a103f107e20dc20bec1bcc0fd85e0f8a34881fc837583f92001b703303f306f1a94f9a6ea440fe41bac1fc9000da81981f9837bacaf812a224203fd881bec0fd606f25d657c19dd83fb07e2c1f9155656118320474c907e0c1fbe4a7caf832d920fc183fa494f95f067405751a4a06cdeafa6800009e21b131d2b455813c499de1712d898e95a2ac09a2d80004185207ed581fc44b9de1733b7103f1607ef72e6f879753a36d207e581f941b785c49a36c101f98603f0d9b785ccb60395b36f0ba9d6b07f60dec1bcafe741a6c103f081f83c3e6bb9321a6cb07f60fcce89e3e6bb97234b07e103f106e20fc417d837a5981fb0bc868bcf35cc811359103f4837d5607ee607e60de3311a2f3cd7320c5e9103f483700000a22b03f7303f306f3d4468bcf35cc851dadaf895400526c1f840fc41b883f105f60de607e60dd85eb24a711a2f3ccf0f9123add83f081f883f105f60de607e60dd85e4788d179e6b990a2d8906eb03f7303f306ee11e2345e79ae6438e9b636ae345e79ae0570c4d66cdb6e1070d179e6b815c516cc20fec1fe8c0fcc1b91c70d179e6b815c71d8103f906e180fc1c70c9529a8e42aa7f044701c3a42fb06e303f6179c03485f60dcc1bb0bce03486e437106e20dc41f9102a9e0690fc87e20fc20fc1ec1a583fb07e482ec0fc8914342290dc86f20dc000111c0641bc83f0000f160142451a9200012e1107e20fc207e081f83f0449a6c90000950887e43f481f9207e2a97822409490000930883f107f103f440fc83e72d8000a4b3f7822419d490000910883f107f103f440fcd782bd90cb643f3707e8dcc1f90bf6c1fb0df17b925bc15ed9ef3b081f9b03fd106f703f105f60df85e853c11e7963a11d90fcdc1fa37307e42fb07ec37c5e853c11e39cb1d18e841f90fc86f60fe45181f983772c6841f90fd9486f60fc00009382303f306ea68a6b621f90fd207e481f8ab4734d6c20fc41fc40fd103f1f018000a4ba633404eb6107e20fe207f103f38f332096cc0dd5c79990ce9b907e060fddbdd169a0081fea2dec8825b10fc87e903f240fcd45dbd910cec20fc41fc40fe207e45db9874453a083f21f90ddae31d2b1ab0248d83f181f983716f65dc99621f886e187f8ddf1d6865d736e8475103f481ff2840dcb01fac0dd2928d621fa40fd207e481f9ab4652d35841fc40fe207e881f8f8180009a2e78ca425b37103f4a33e0000a7a02b03f749e78ca4675841fc40fe207f103f3cd7d2126b1103f4a337c3e00029c80ec0fdd29cd7d232d981b52389dbcf3f2063a107e43f21bd83f181f983744b7bce7b27234dc83f060fdb43d4eee39f9031340207fa8583d4eee39f90516c40fd207e10372c07e00001445606e16b07a9ddc73f20e3080fca48a8810c29296b07a70eee39f9091d36907e0c1fb583d4eee39ffc8716d887e903f481f9207e6a2960f53bb8e7e41c76c20fe207f103f881f914b07a9dbc739f9091d107e20fe207e881fa61ad883f106eb03f385181f983772c6b620fe45106eb03f000024502303f306eb3414a628e22a536000056740407faa40dcb01f800005041581b82bc4dd6c41f841baab03f0c0fcc1bcc2b392027620fc20dcb03f183708ab39206653600005675b107e000027c220dd607e303f306e158c3413b743f6437187f8dd7558410f3da740101fa40dcb01fac0dc2f416a536000056740407e481ba603f10de0209c881f8581fc2c30fe68114e8c41f800009a220ddae31d2b1ab02420ac0fc607e60de03bbceb620fc00004e441bb5c63a5635604b85607e303f306f41dde775b720fc0c1fbad129a06a14a8b5b7b20fc0c1fc2e91104edb30365d7e910ce9b107e20ddae31d2b1ab0248ac0fc607e60dc522ee44b6907e060fdf1da45dc99d0101fa8a90376c07eb0374a4a35b440fd4ab03f7552535b6a480fc000026c2180fed1296a88b620fc00009708837d581f8c0fcc1b954b68b6859a73b107e20dd607e303f306e4a68b9132da023a0101f9206e580fcb03735822da1669cb440fd8b03f86bac12dd50b6818e9b107e106eb03f0c0fcc1bad0a5c2166949a009452e10b34e5080fdb03f699455840b48210a3ad883f106eb03f181f98375b966848d6dc83f060fdb07d5b966949adb661bad63eadcb34e5b6661cb1cb1ea2e5b4047441b8837081b840fda9281a20fc41f840fc207e4aa4a0d107e20fe207f103f55250d2c1fd83fd81f95251a6c41f8837b07e22cc0fcc1bb92929a6c41f928837b07e000027c3303f306ea394b5b06aeca38a42640ff44b8aa5233b3107e0000149106ed718e9586ac0990d83f981f98378097154bf953adb720fc0c1fbb3e4f484a40ff462f93d233b107e20ddae31d2b0d58139b07f303f306ed388e2fe4ce9b0407f4a90372c07eb03759a1c40fdaac0fddb88af4901f800002888603fcc789bb6103f2837381fd0bce0df85e7783987ace80203fe8a20d09483f0c51441a33a6c87e437e1f90bec1fb0df17c267ba6b6dd0fc437187f8ddbe1133d25b6d990fc31fba2f844cf59

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := (blockOffsets >>> (18*i)) % 0x40000
  let next := (blockOffsets >>> (18*(i+1))) % 0x40000
  ((blockSizes >>> (163*i)) % 0x80000000000000000000000000000000000000000,
    (blockData >>> first) % (2^(next-first)))

/-- A group of nearby graph bases shares a coordinatewise majority graph.
Only the symmetric difference from that graph is stored for each basis. -/
private def baseCenters : ℕ := 0x8000400000000100010000410040008008061410888000000000000000000001000800004200041040b0a0844400000000000000000000080020004010003002058504222

private def baseStarts : ℕ := 0x26d3498cb64f208dc5e2108803d9d8e169b1d78b051a5d268b431fcf677389a8ca622c1388c46208f87636180ac4e230f0541600

private def baseChanges : ℕ := 0xa998989480b8805a4cbcaaa9848051aaa99885848045a998958435855a4c35bb989284614535bc9383727162612ba98372716662612b8372716662616045302ba99e868372716662612bb898968683727162613c2bbba79883716761605a504a453c1e95837467615a504c4a45351ea394837467615a504a351e9687746766615a504a45351e978774676661605a504a45351e98837767615a504a453c351e9081702bb5a796817058562b968170562ba895817058352baa98806faa85806fb5a998856f56b6a998826f5856a998826f35986f35bc83745a59544a45302ba19787745a544a45302b87745a544a45302ba394836f2b836f4c6f4c3caa928474549e928e847454968674544c8674544c938677468e8677463c92878475676459553da6978775676459554c3da39787756764595554463d

private def base (i : ℕ) : ℕ :=
  let first := (baseStarts >>> (9*i)) % 0x200
  let past := (baseStarts >>> (9*(i+1))) % 0x200
  let center := (baseCenters >>> (189*(i/16))) % 0x200000000000000000000000000000000000000000000000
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
  let labelWidth := (0x1b6c06db92496dbb0 >>> (3*count)) % 8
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

private def guard (i j k : ℕ) (E : EdgeList) : Bool := localOK 7 k E (witness i j)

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

private abbrev Good (i : ℕ) := pairedRow db mask 7 21 i (rowActions i) = true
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
private theorem page0 : Segment 0 1024 :=
  by apply eightPages <;> apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page1 : Segment 1024 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page2 : Segment 1152 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page3 : Segment 1280 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page4 : Segment 1408 17 :=
  by decide +kernel

private theorem allRows (i : Fin 1425) : guardedRowValid db guard 21 i = true := by
  apply maskedRow_sound db mask witness encoded 7 21 i
  apply pairedRow_sound db mask witness 7 21 i (rowActions i) rfl (fun _ => rfl)
  simpa using (append (append page0 page1) (append page2 (append page3 page4))) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 7) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) : Dyadic G :=
  local_search_conclude (total := 1425) (root := 1424) G connected (by decide)
    distance cap floor ordinary atA atB near db witness [0,1,2,3,4,5,6,7]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.LocalDistance7

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  exact Erdos64BoundedCycles.LocalDistance7.complete G conn distance cap floor ordinary atA atB near
