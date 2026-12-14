import OMAReductions.R_Erdos64_erdos_64_R4_H1_R1_H2_R1
import Mathlib

-- Credit: @longvvy

/-! Erdős 64, the degree-four star case through order sixteen.

The growth checker and triangle rows 0–97 are adapted from W243's proof of
Erdos64.erdos_64.R2.H2.R1.H2.R1.H1 (blob 83dfec4461cba4cf0695d64d175070532eafb3f4).
Rows 98–137 extend the search to a vertex with four distinct neighbors. Starting
at row 137, each possible extension closes a 4- or 8-cycle or embeds an earlier
row. In particular, a triangle lets us return to row 97. An embedding need only
preserve recorded edges, so vertices may have more neighbors than we record.

The named-vertex and recorded-edge lemmas adapt W141's four-regular graph checker
from math-work commit 0e5c0461829a7165e4342af83c4b0047935cb988. The bounded candidate filter
and sorted range enumeration follow W141 commit ddf824c13713674aa25306ff29b6432bf402708e.
The cycle-from-list lemma
is credited to the canonical Erdős 64 reduction R4 (blob b95f27cb00fe32aad7e3e1dc6079854615a4ed93).
The small-order assertion was previously checked by Daniel Garcia (Zenodo 10.5281/zenodo.22180583).
-/

namespace Erdos64Star
open SimpleGraph Finset Function Fin.NatCast

theorem cycle_of_ring {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : cycleGraph l.length ⊑ G := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h
  refine ⟨⟨⟨l.get,?_⟩,distinct.injective_get⟩⟩
  intro i j adj
  have diff : i-j=1 ∨ j-i=1 := by
    simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next j).symm
  · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next i

theorem name_new_neighbors {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (xs : List W) (hx : xs.Nodup) (c : W) :
    ∃ ys : List W,
      (xs ++ ys).Nodup ∧
      (∀ w, w ∈ ys ↔ G.Adj c w ∧ w ∉ xs) ∧
      (xs.filter (fun w => decide (G.Adj c w))).length + ys.length = G.degree c ∧
      (xs ++ ys).length ≤ Fintype.card W := by
  classical
  let fresh := G.neighborFinset c \ xs.toFinset
  let ys := fresh.toList
  let old := xs.filter (fun w => decide (G.Adj c w))
  have hy (w : W) : w ∈ ys ↔ G.Adj c w ∧ w ∉ xs := by
    simp [ys, fresh, SimpleGraph.mem_neighborFinset]
  have disj (a : W) (ha : a ∈ xs) (b : W) (hb : b ∈ ys) : a ≠ b := by
    rintro rfl
    exact ((hy a).mp hb).2 ha
  have hxy : (xs ++ ys).Nodup := List.nodup_append.mpr ⟨hx, fresh.nodup_toList, disj⟩
  have ho (w : W) : w ∈ old ↔ w ∈ xs ∧ G.Adj c w := by simp [old]
  have hold : old.Nodup := List.Pairwise.filter _ hx
  have hboth : (old ++ ys).Nodup := by
    refine List.nodup_append.mpr ⟨hold, fresh.nodup_toList, ?_⟩
    exact fun a ha => disj a ((ho a).mp ha).1
  have heq : (old ++ ys).toFinset = G.neighborFinset c := by
    ext w
    simp only [List.mem_toFinset, List.mem_append, ho, hy, SimpleGraph.mem_neighborFinset]
    tauto
  have hcount := congrArg Finset.card heq
  rw [List.toFinset_card_of_nodup hboth, List.length_append,
    SimpleGraph.card_neighborFinset_eq_degree] at hcount
  have hbound := Finset.card_le_univ (xs ++ ys).toFinset
  rw [List.toFinset_card_of_nodup hxy] at hbound
  exact ⟨ys, hxy, hy, hcount, hbound⟩

def named {V : Type*} (xs : List V) (fallback : V) (i : ℕ) : V :=
  (xs[i]?).getD fallback

theorem named_of_lt {V : Type*} (xs : List V) (fallback : V) {i : ℕ} (hi : i < xs.length) :
    named xs fallback i = xs[i] := by
  have h : xs[i]? = some xs[i] := List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
  exact congrArg (fun x : Option V => x.getD fallback) h

theorem named_injective_on_indices {V : Type*} {xs : List V} (hx : xs.Nodup)
    (fallback : V) {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length)
    (h : named xs fallback i = named xs fallback j) : i = j := by
  have eq : xs.get ⟨i, hi⟩ = xs.get ⟨j, hj⟩ := by
    simpa only [named_of_lt xs fallback hi, named_of_lt xs fallback hj, List.get_eq_getElem] using h
  exact congrArg Fin.val (hx.injective_get eq)

def oldNeighborIds {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (xs : List W) (fallback c : W) : Finset ℕ :=
  (Finset.range xs.length).filter (fun i => G.Adj c (named xs fallback i))

theorem oldNeighborIds_spec {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (xs : List W) (fallback c : W) (i : ℕ) :
    i ∈ oldNeighborIds G xs fallback c ↔ i < xs.length ∧ G.Adj c (named xs fallback i) := by
  simp [oldNeighborIds]

theorem named_mem {W : Type*} (xs : List W) (fallback : W) {i : ℕ}
    (hi : i < xs.length) : named xs fallback i ∈ xs := by
  rw [named_of_lt xs fallback hi]
  exact List.getElem_mem hi

theorem exists_named {W : Type*} (xs : List W) (fallback : W) {w : W}
    (hw : w ∈ xs) : ∃ i < xs.length, named xs fallback i = w := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hw
  exact ⟨i, hi, (named_of_lt xs fallback hi).trans heq⟩

theorem oldNeighborIds_count {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (xs : List W) (hx : xs.Nodup) (fallback c : W) :
    (oldNeighborIds G xs fallback c).card =
      (xs.filter (fun w => decide (G.Adj c w))).length := by
  classical
  let f := named xs fallback
  let ids := oldNeighborIds G xs fallback c
  let old := xs.filter (fun w => decide (G.Adj c w))
  have inj : Set.InjOn f (ids : Set ℕ) := by
    intro i hi j hj h
    exact named_injective_on_indices hx fallback
      ((oldNeighborIds_spec G xs fallback c i).mp hi).1
      ((oldNeighborIds_spec G xs fallback c j).mp hj).1 h
  have image : ids.image f = old.toFinset := by
    ext w
    constructor
    · intro hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨bound, adj⟩ := (oldNeighborIds_spec G xs fallback c i).mp hi
      simpa [old, f, adj] using named_mem xs fallback bound
    · intro hw
      have h : w ∈ xs ∧ G.Adj c w := by simpa [old] using hw
      obtain ⟨i, bound, hi⟩ := exists_named xs fallback h.1
      exact Finset.mem_image.mpr ⟨i, (oldNeighborIds_spec G xs fallback c i).mpr
        ⟨bound, hi.symm ▸ h.2⟩, hi⟩
  have hcard := congrArg Finset.card image
  rw [Finset.card_image_iff.mpr inj, List.toFinset_card_of_nodup (List.Pairwise.filter _ hx)] at hcard
  exact hcard

abbrev Edges := List (ℕ × ℕ)

/-- Every recorded ordered pair names an actual edge between vertices already discovered. -/
structure Realizes {W : Type*} (G : SimpleGraph W) (xs : List W) (fb : W)
    (k : ℕ) (E : Edges) : Prop where
  length_eq : xs.length = k
  nodup : xs.Nodup
  edge : ∀ e ∈ E, e.1 < k ∧ e.2 < k ∧ G.Adj (named xs fb e.1) (named xs fb e.2)

/-- Add the pivot's old neighbors in increasing order, then its freshly named neighbors. -/
def growEdges (E : Edges) (i k : ℕ) (B : Finset ℕ) : Edges :=
  E ++ ((List.range k).filter (fun j => decide (j ∈ B))).map (fun j => (i, j)) ++
    (List.range (3 - B.card)).map (fun j => (i, k + j))

theorem named_append_old {W : Type*} {xs : List W} (ys : List W) (fb : W) {j : ℕ}
    (hj : j < xs.length) : named (xs ++ ys) fb j = named xs fb j := by
  simp only [named, List.getElem?_append_left hj]

theorem named_append_new {W : Type*} (xs ys : List W) (fb : W) (j : ℕ) :
    named (xs ++ ys) fb (xs.length + j) = named ys fb j := by
  have bound : xs.length ≤ xs.length + j := by omega
  have index : xs.length + j - xs.length = j := by omega
  simp only [named, List.getElem?_append_right bound, index]

def linked (E : Edges) (i j : ℕ) : Bool :=
  E.contains (i,j) || E.contains (j,i)

def neighbors (k : ℕ) (E : Edges) (i : ℕ) : Finset ℕ :=
  (range k).filter fun j => linked E i j

theorem linked_sound {W : Type*} {G : SimpleGraph W} {xs : List W} {fb : W}
    {k : ℕ} {E : Edges} (h : Realizes G xs fb k E) {i j : ℕ} (edge : linked E i j) :
    G.Adj (named xs fb i) (named xs fb j) := by
  have alternatives : (i,j) ∈ E ∨ (j,i) ∈ E := by simpa [linked] using edge
  rcases alternatives with f | b
  · exact (h.edge _ f).2.2
  · exact (h.edge _ b).2.2.symm

theorem neighbors_sub {W : Type*} {G : SimpleGraph W} [DecidableRel G.Adj]
    {xs : List W} {fb : W} {k : ℕ} {E : Edges} (h : Realizes G xs fb k E) (i : ℕ) :
    neighbors k E i ⊆ oldNeighborIds G xs fb (named xs fb i) := by
  intro j hj
  obtain ⟨hj, edge⟩ := mem_filter.mp hj
  exact (oldNeighborIds_spec _ _ _ _ _).mpr ⟨h.length_eq.symm ▸ mem_range.mp hj, linked_sound h edge⟩

/-- Choose exactly three neighbors of the pivot, retaining all known neighbors.
If fewer than three named vertices are adjacent to it, take the missing number
from the list of as yet unnamed neighbors. -/
theorem selectThree {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (xs : List W) (hx : xs.Nodup) (fb c : W) (known : Finset ℕ)
    (known_actual : known ⊆ oldNeighborIds G xs fb c) (small : known.card ≤ 3)
    (enough : 3 ≤ G.degree c) :
    ∃ (B : Finset ℕ) (ys : List W),
      known ⊆ B ∧ B ⊆ oldNeighborIds G xs fb c ∧ B.card ≤ 3 ∧
      ys.length = 3 - B.card ∧ (xs ++ ys).Nodup ∧
      (∀ w ∈ ys, G.Adj c w) ∧ (xs ++ ys).length ≤ Fintype.card W := by
  classical
  let A := oldNeighborIds G xs fb c
  obtain ⟨fresh, allDistinct, adj, count, bound⟩ := name_new_neighbors G xs hx c
  have total : A.card + fresh.length = G.degree c := by
    simpa only [A, oldNeighborIds_count G xs hx fb c] using count
  by_cases many : 3 ≤ A.card
  · obtain ⟨B, contain, subset, size⟩ := Finset.exists_subsuperset_card_eq known_actual small many
    refine ⟨B, [], contain, subset, size.le, by simp [size], by simpa using hx, by simp, ?_⟩
    simpa using (show xs.length ≤ Fintype.card W by rw [List.length_append] at bound; omega)
  · have need : 3 - A.card ≤ fresh.length := by omega
    have short : (fresh.take (3 - A.card)).Sublist fresh := List.take_sublist _ _
    have incl := short.append_left xs
    refine ⟨A, fresh.take (3 - A.card), known_actual, fun _ h => h, by omega,
      List.length_take_of_le need, List.Nodup.sublist incl allDistinct, ?_, incl.length_le.trans bound⟩
    exact fun w hw => ((adj w).mp (short.subset hw)).1

theorem realize_growth {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (minimum : ∀ v, 3 ≤ G.degree v) (limit : Fintype.card W ≤ 16)
    {xs : List W} {fb : W} {k i : ℕ} {E : Edges}
    (state : Realizes G xs fb k E) (hi : i < k) (few : (neighbors k E i).card ≤ 3) :
    ∃ (B : Finset ℕ) (ys : List W),
      neighbors k E i ⊆ B ∧ B ⊆ oldNeighborIds G xs fb (named xs fb i) ∧ B.card ≤ 3 ∧
      Realizes G (xs ++ ys) fb (k + (3 - B.card)) (growEdges E i k B) ∧
      k + (3 - B.card) ≤ 16 := by
  obtain ⟨B, ys, retain, actual, atMost, count, hxy, fresh, bound⟩ :=
    selectThree G xs state.nodup fb (named xs fb i) (neighbors k E i)
      (neighbors_sub state i) few (minimum _)
  have limit' := bound.trans limit
  have size : (xs ++ ys).length = k + (3 - B.card) := by
    rw [List.length_append, state.length_eq, count]
  have old (j : ℕ) (hj : j < k) : named (xs ++ ys) fb j = named xs fb j :=
    named_append_old ys fb (state.length_eq.symm ▸ hj)
  refine ⟨B, ys, retain, actual, atMost, ⟨size, hxy, ?_⟩, size ▸ limit'⟩
  intro e he
  simp only [growEdges, List.mem_append] at he
  rcases he with (he | he) | he
  · obtain ⟨first, second, hedge⟩ := state.edge e he
    exact ⟨by omega, by omega, by rwa [old e.1 first, old e.2 second]⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have hjB : j ∈ B := of_decide_eq_true (List.mem_filter.mp hj).2
    obtain ⟨jl, hadj⟩ := (oldNeighborIds_spec G xs fb (named xs fb i) j).mp (actual hjB)
    have jk : j < k := state.length_eq ▸ jl
    exact ⟨by change i < k + (3 - B.card); omega,
      by change j < k + (3 - B.card); omega,
      by
        change G.Adj (named (xs ++ ys) fb i) (named (xs ++ ys) fb j)
        rwa [old i hi, old j jk]⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have jbound := List.mem_range.mp hj
    have jlen : j < ys.length := by omega
    have hadj := fresh _ (named_mem ys fb jlen)
    refine ⟨by change i < k + (3 - B.card); omega,
      by change k + j < k + (3 - B.card); omega, ?_⟩
    change G.Adj (named (xs ++ ys) fb i) (named (xs ++ ys) fb (k + j))
    rw [old i hi, ← state.length_eq, named_append_new]
    exact hadj


theorem no_closing_edge {V : Type*} (G : SimpleGraph V)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h8 : ¬ cycleGraph 8 ⊑ G)
    {xs : List V} (hx : xs.Nodup) (fallback : V)
    (p : List ℕ) (hne : p ≠ []) (hlen : p.length = 4 ∨ p.length = 8)
    (hd : p.Nodup) (bound : ∀ i ∈ p, i < xs.length)
    (chain : p.IsChain (fun i j => G.Adj (named xs fallback i) (named xs fallback j))) :
    ¬ G.Adj (named xs fallback (p.head hne)) (named xs fallback (p.getLast hne)) := by
  intro closing
  let f := named xs fallback
  have mapped : (p.map f).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ hd
    intro i j hi hj hij heq
    exact hij (named_injective_on_indices hx fallback (bound i hi) (bound j hj) heq)
  have ring := cycle_of_ring G (p.map f)
    (by rw [List.length_map]; omega) mapped ((List.isChain_map f).mpr chain)
    (fun h => by simpa only [List.getLast_map, List.head_map] using closing.symm)
  rw [List.length_map] at ring
  rcases hlen with h | h
  · rw [h] at ring
    exact h4 ring
  · rw [h] at ring
    exact h8 ring


def witnessed (k : ℕ) (E : Edges) (i j : ℕ) (word : List ℕ) : Bool :=
  decide (word.length = 4 ∨ word.length = 8) && decide word.Nodup &&
  word.all (fun t => decide (t < k)) && decide (word.IsChain (fun a b => linked E a b = true)) &&
  decide (word.head? = some i) && decide (word.getLast? = some j)

theorem witnessed_sound {W : Type*} {G : SimpleGraph W} {xs : List W} {fb : W}
    {k : ℕ} {E : Edges} (h : Realizes G xs fb k E)
    (h4 : ¬cycleGraph 4 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G) {i j : ℕ} {word : List ℕ}
    (hw : witnessed k E i j word) : ¬ G.Adj (named xs fb i) (named xs fb j) := by
  simp only [witnessed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨len, nodup⟩, bound⟩, chain⟩, start⟩, finish⟩ := hw
  have nonempty : word ≠ [] := by intro eq; simp [eq] at len
  have hstart : word.head nonempty = i := by
    simpa [List.head?_eq_some_head nonempty] using start
  have hend : word.getLast nonempty = j := by
    simpa [List.getLast?_eq_some_getLast nonempty] using finish
  have excluded := no_closing_edge G h4 h8 h.nodup fb word nonempty len nodup
    (fun a ha => h.length_eq.symm ▸ bound a ha) (chain.imp (fun _ _ he => linked_sound h he))
  simpa [hstart, hend] using excluded

abbrev Blockers := List (ℕ × List ℕ)

def blockedIds (blocks : Blockers) : Finset ℕ := (blocks.map Prod.fst).toFinset

def allowed (k i : ℕ) (blocks : Blockers) : Finset ℕ :=
  (range k).filter fun j => j ≠ i ∧ j ∉ blockedIds blocks

def oldChoices (k : ℕ) (E : Edges) (i : ℕ) (blocks : Blockers) : Finset (Finset ℕ) :=
  let K := neighbors k E i
  let extras := allowed k i blocks \ K
  (extras.powerset.filter (fun S =>
    let B := K ∪ S
    B.card ≤ 3 ∧ k + (3 - B.card) ≤ 16)).image (fun S => K ∪ S)

theorem oldChoices_complete {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (h4 : ¬cycleGraph 4 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    {xs : List W} {fb : W} {k i : ℕ} {E : Edges} (h : Realizes G xs fb k E) (blocks : Blockers)
    (verified : ∀ b ∈ blocks, witnessed k E i b.1 b.2)
    (B : Finset ℕ) (retain : neighbors k E i ⊆ B)
    (actual : B ⊆ oldNeighborIds G xs fb (named xs fb i)) (atMost : B.card ≤ 3)
    (capacity : k + (3-B.card) ≤ 16) : B ∈ oldChoices k E i blocks := by
  classical
  let K := neighbors k E i
  have hallow : B ⊆ allowed k i blocks := by
    intro j hj
    obtain ⟨jbound, adj⟩ := (oldNeighborIds_spec _ _ _ _ _).mp (actual hj)
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (h.length_eq ▸ jbound), ?_, ?_⟩
    · rintro rfl
      exact (G.loopless.irrefl _) adj
    · intro hb
      have hmem : j ∈ blocks.map Prod.fst := by simpa [blockedIds] using hb
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hmem
      exact witnessed_sound h h4 h8 (verified b hb) (he.symm ▸ adj)
  have hKB : K ⊆ B := retain
  have hs : B \ K ⊆ allowed k i blocks \ K := sdiff_subset_sdiff hallow (Subset.rfl)
  have decomp : K ∪ (B \ K) = B := by ext a; simp only [mem_union, mem_sdiff]; grind
  refine mem_image.mpr ⟨B \ K, mem_filter.mpr ⟨mem_powerset.mpr hs, ?_⟩, decomp⟩
  change (K ∪ (B \ K)).card ≤ 3 ∧ k + (3 - (K ∪ (B \ K)).card) ≤ 16
  simpa only [decomp] using And.intro atMost capacity


def wordLen (w : ℕ) : ℕ := if 2 ^ 40 ≤ w then 8 else 4

def wordAt (w idx : ℕ) : ℕ := w / (32 ^ idx) % 32

def decodePath (w : ℕ) : List ℕ := (List.range (wordLen w)).map (wordAt w)

def firstId (w : ℕ) : ℕ := wordAt w 0

def lastId (w : ℕ) : ℕ := wordAt w (wordLen w - 1)

def cycleWitness (k : ℕ) (E : Edges) (w : ℕ) : Bool :=
  witnessed k E (firstId w) (lastId w) (decodePath w) && linked E (firstId w) (lastId w)

def stateKey (B : Finset ℕ) : ℕ := ∑ i ∈ B, 2 ^ i

end Erdos64Star

namespace Erdos64Star

open SimpleGraph

/-- A certificate can reuse an already refuted state after naming its vertices
by a duplicate-free list of indices in the current state. Only recorded edges
need to be preserved. -/
theorem realizes_relabel {V : Type*} {G : SimpleGraph V} {xs : List V} {fb : V}
    {k : ℕ} {E : Edges} (r : Realizes G xs fb k E) (names : List ℕ)
    (distinct : names.Nodup) (bound : ∀ j ∈ names, j < k)
    (target : Edges)
    (edges : ∀ e ∈ target,
      e.1 < names.length ∧ e.2 < names.length ∧
      ((named names 0 e.1, named names 0 e.2) ∈ E ∨
       (named names 0 e.2, named names 0 e.1) ∈ E)) :
    Realizes G (names.map (named xs fb)) fb names.length target := by
  let f := named xs fb
  have at_index (j : ℕ) (hj : j < names.length) :
      named (names.map f) fb j = f (named names 0 j) := by
    have hmap : j < (names.map f).length := by simpa using hj
    rw [named_of_lt (names.map f) fb hmap, named_of_lt names 0 hj, List.getElem_map]
  constructor
  · simp
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ distinct
    intro i j hi hj hij eq
    exact hij (named_injective_on_indices r.nodup fb
      (r.length_eq.symm ▸ bound i hi) (r.length_eq.symm ▸ bound j hj) eq)
  · intro e he
    obtain ⟨ha, hb, h⟩ := edges e he
    refine ⟨ha, hb, ?_⟩
    change G.Adj (named (names.map f) fb e.1) (named (names.map f) fb e.2)
    rw [at_index e.1 ha, at_index e.2 hb]
    rcases h with h | h
    · exact (r.edge _ h).2.2
    · exact (r.edge _ h).2.2.symm

end Erdos64Star

namespace Erdos64Star

open SimpleGraph Finset

/-- One numerically named representative of a graph-extension state. Each transition
contains a mask of old neighbors, an action code, and a relabeling word. Odd action
codes witness a cycle. Even action codes reference a preceding representative. -/
structure QuotientRow where
  order : ℕ
  edges : Edges
  pivot : ℕ
  denials : List ℕ
  transitions : List (ℕ × ℕ × ℕ)
  deriving Inhabited

def QuotientRow.blocks (r : QuotientRow) : Blockers :=
  r.denials.map fun w => (lastId w, decodePath w)

def relabelNames (n code : ℕ) : List ℕ :=
  if code = 0 then List.range n else (List.range n).map (wordAt code)

@[simp] theorem relabelNames_length (n code : ℕ) : (relabelNames n code).length = n := by
  unfold relabelNames
  split <;> simp

def copyOK (k : ℕ) (E : Edges) (child : QuotientRow) (code : ℕ) : Bool :=
  let names := relabelNames child.order code
  decide names.Nodup && names.all (fun x => decide (x < k)) &&
  child.edges.all (fun e => decide (e.1 < child.order ∧ e.2 < child.order) &&
    linked E (named names 0 e.1) (named names 0 e.2))

theorem copyOK_sound {V : Type*} {G : SimpleGraph V} {xs : List V} {fb : V}
    {k : ℕ} {E : Edges} (r : Realizes G xs fb k E) (child : QuotientRow) (code : ℕ)
    (cert : copyOK k E child code) :
    ∃ ys, Realizes G ys fb child.order child.edges := by
  let names := relabelNames child.order code
  change ((decide names.Nodup && names.all (fun x => decide (x < k))) &&
    child.edges.all (fun e => decide (e.1 < child.order ∧ e.2 < child.order) &&
      linked E (named names 0 e.1) (named names 0 e.2))) = true at cert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at cert
  obtain ⟨⟨distinct, bounds⟩, allEdges⟩ := cert
  have size : names.length = child.order := relabelNames_length _ _
  refine ⟨names.map (named xs fb), ?_⟩
  rw [← size]
  refine realizes_relabel r names distinct bounds child.edges ?_
  intro e he
  obtain ⟨⟨hu, hv⟩, edge⟩ := allEdges e he
  exact ⟨size.symm ▸ hu, size.symm ▸ hv, by simpa [linked] using edge⟩

def actionOK (db : ℕ → QuotientRow) (idx : ℕ) (row : QuotientRow) (B : Finset ℕ) : Bool :=
  let action := ((row.transitions.find? (fun a => a.1 == stateKey B)).map Prod.snd).getD (1,0)
  let k := row.order + (3 - B.card)
  let E := growEdges row.edges row.pivot row.order B
  if action.1 % 2 = 1 then cycleWitness k E (action.1 / 2)
  else decide (action.1 / 2 < idx) && copyOK k E (db (action.1 / 2)) action.2

def quotientOK (db : ℕ → QuotientRow) (idx : ℕ) : Bool :=
  let r := db idx
  decide (r.pivot < r.order ∧ (neighbors r.order r.edges r.pivot).card ≤ 3) &&
    r.blocks.all (fun b => witnessed r.order r.edges r.pivot b.1 b.2) &&
    decide (∀ B ∈ oldChoices r.order r.edges r.pivot r.blocks, actionOK db idx r B = true)

theorem quotient_sound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (minimum : ∀ v, 3 ≤ G.degree v) (limit : Fintype.card V ≤ 16)
    (h4 : ¬cycleGraph 4 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    (db : ℕ → QuotientRow) (total : ℕ) (allGood : ∀ i : Fin total, quotientOK db i = true)
    (fb : V) : ∀ idx < total, ∀ xs,
      Realizes G xs fb (db idx).order (db idx).edges → False := by
  intro idx
  refine Nat.strongRecOn idx ?_
  intro idx ih hi xs state
  let r := db idx
  have ok := allGood ⟨idx, hi⟩
  change ((decide (r.pivot < r.order ∧ (neighbors r.order r.edges r.pivot).card ≤ 3) &&
      r.blocks.all (fun b => witnessed r.order r.edges r.pivot b.1 b.2)) &&
      decide (∀ B ∈ oldChoices r.order r.edges r.pivot r.blocks, actionOK db idx r B = true)) = true at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨hp, few⟩, blockers⟩, choices⟩ := ok
  obtain ⟨B, ys, retain, actual, small, grown, capacity⟩ := realize_growth G minimum limit state hp few
  have checked := choices B (oldChoices_complete G h4 h8 state r.blocks blockers B retain actual small capacity)
  let action := ((r.transitions.find? (fun a => a.1 == stateKey B)).map Prod.snd).getD (1,0)
  let nextOrder := r.order + (3 - B.card)
  let nextEdges := growEdges r.edges r.pivot r.order B
  change (if action.1 % 2 = 1 then cycleWitness nextOrder nextEdges (action.1 / 2)
    else decide (action.1 / 2 < idx) && copyOK nextOrder nextEdges (db (action.1 / 2)) action.2) = true at checked
  by_cases odd : action.1 % 2 = 1
  · rw [if_pos odd] at checked
    simp only [cycleWitness, Bool.and_eq_true] at checked
    exact witnessed_sound grown h4 h8 checked.1 (linked_sound grown checked.2)
  · rw [if_neg odd] at checked
    simp only [Bool.and_eq_true] at checked
    obtain ⟨less, copy⟩ := checked
    have earlier := of_decide_eq_true less
    obtain ⟨zs, sub⟩ := copyOK_sound grown _ _ copy
    exact ih _ earlier (lt_trans earlier hi) zs sub

/-- A vertex of degree above three supplies the five distinct initial names. -/
theorem starSeed {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (hv : 3 < G.degree v) :
    ∃ xs, Realizes G xs v 5 [(0,1),(0,2),(0,3),(0,4)] := by
  have many : 3 < (G.neighborFinset v).card := by
    rwa [SimpleGraph.card_neighborFinset_eq_degree]
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩ :=
    Finset.three_lt_card_iff.mp many
  simp only [SimpleGraph.mem_neighborFinset] at ha hb hc hd
  refine ⟨[v,a,b,c,d], rfl, ?_, ?_⟩
  · simp [ha.ne, hb.ne, hc.ne, hd.ne, hab, hac, had, hbc, hbd, hcd]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, ha⟩
    · exact ⟨by decide, by decide, hb⟩
    · exact ⟨by decide, by decide, hc⟩
    · exact ⟨by decide, by decide, hd⟩

theorem complete (db : ℕ → QuotientRow) (total root : ℕ)
    (within : root < total) (size : (db root).order = 5)
    (edges : (db root).edges = [(0,1),(0,2),(0,3),(0,4)])
    (allGood : ∀ i : Fin total, quotientOK db i = true) : OMA.R_Erdos64_erdos_64_R4_H1_R1_H2_R1.H1 := by
  intro V G _ _ _ minimum high h4 limit
  obtain ⟨v, hv⟩ := high
  obtain ⟨xs, seed⟩ := starSeed G v hv
  by_contra h8
  apply quotient_sound G minimum limit h4 h8 db total allGood v root within xs
  rwa [size, edges]

private def certRow0 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(4,13),(5,10),(5,11),(5,13),(6,12),(6,13),(12,14),(12,15)], 7, [1101697292391,32871,65639,1251079127143,1285404295271,1319798603879,1379126018151,1413485756519,1448918155367,1483277893735,399463,432231], [(49160,1008527,0)]⟩

private def certRow1 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(3,13),(4,8),(4,9),(5,10),(5,11),(5,13),(6,12),(6,13),(12,14),(12,15)], 8, [1160,66696,1216719357064,1285473436808,1319798572168,1343692539016,1448917075080,1483276813448,1518710293640,1552731407496,1593637340296,1627997078664], [(530,598097,0)]⟩

private def certRow2 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(2,13),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,12),(6,13),(12,13),(12,14),(12,15)], 7, [32871,65639,399463,432231,1100666509415,1238105462887,1318993297511,1378720585831,1413080324199,1448558860391,1482918598759,1593871204455,1628230942823], []⟩

private def certRow3 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(2,13),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(5,13),(6,12),(6,13),(12,14),(12,15)], 7, [32871,65639,399463,432231,1100658153575,1238026852455,1319798603879,1378720585831,1413080324199,1448916058215,1483275796583,1593647890535,1628007628903], []⟩

private def certRow4 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,12),(6,13),(12,14),(12,15)], 13, [3277,232653,1378720156877,1413079895245,1448545881293,1482905619661,471245,504013], [(4192,3036743274843,0),(4176,3036743338267,0),(112,0,0),(4168,798939,0),(104,2,0),(88,2,583706044703015649248320),(4164,4,0),(100,6,0),(84,264347,0),(76,196763,0),(4162,4,583706044703015649248320),(98,331867,0),(82,6,583706044703015649248320),(74,196699,0),(70,131163,0)]⟩

private def certRow5 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,12),(6,13),(12,13),(12,14),(13,15)], 14, [1136022205838,1169308202382,104846,1238091536782,1273491462542,210318,1378718161294,1413077899662,1448544934286,1482904672654,432526,505230], [(4225,464925,0)]⟩

private def certRow6 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(2,13),(3,6),(3,7),(4,8),(4,9),(5,7),(5,10),(5,11),(6,12),(6,13),(7,15),(12,13),(12,14)], 10, [2218,34986,105642,428202,498858,1182598798506,1238091537578,1319695916202,1343465359530,1378718162090,1413077900458,1525991606442,1593637341354], []⟩

private def certRow7 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(2,13),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,12),(6,13),(12,13),(12,14)], 7, [1100666509415,32871,65639,1238105462887,1318993297511,1378720585831,1413080324199,1448558860391,1482918598759,399463,432231,1593871204455], [(40,12,0)]⟩

private def certRow8 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,12),(6,13),(12,13),(12,14)], 13, [3277,104845,1238091536781,1273491462541,232653,1378720156877,1413079895245,1448545881293,1482905619661,471245], [(4160,10,0),(4164,14,0),(4162,14,17022066758658223604800)]⟩

private def certRow9 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(2,13),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(5,12),(6,12),(6,13),(12,14),(13,15)], 14, [71054,104846,333198,365966,432526,1102947882382,1238091536782,1273491462542,1308892403086,1343252141454,1378718127502,1413077865870,1628933560718], []⟩

private def certRow10 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,4),(1,12),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,11),(6,12),(11,13),(12,14)], 10, [2218,34986,208042,437418,1169308200106,1209436997802,1238027676842,1343464966314,1378730847402,1413090585770,1484314904746,1518371637418,1593637341354], []⟩

private def certRow11 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(5,12),(6,12),(6,13),(12,14)], 13, [3277,1202626670797,1238026596557,176333,232653,1378720156877,1413079895245,1448545881293,1482905619661,1517265358029,471245], [(68,18,0),(66,20,18240815054650796509216),(70,131163,0)]⟩

private def certRow12 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(4,12),(5,10),(5,11),(5,12),(6,12),(6,13),(7,14),(7,15)], 8, [1160,1136022204552,66696,1209441256584,176264,209032,1343253295240,1518371669128,1552731407496,1588164887688,1622524626056], [(3088,731793,0),(2576,2965809209937,0),(1552,2897089733201,0)]⟩

private def certRow13 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(4,12),(5,10),(5,11),(5,12),(6,12),(6,13)], 7, [1101697259623,32871,65639,1250005385319,1284330553447,1318724862055,1379092463719,1413452202087,1448884600935,1483244339303,399463,432231], [(8,24,0)]⟩

private def certRow14 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,7),(6,12),(7,13),(12,14),(12,15)], 13, [3309,104685,1238091536621,1273491462381,199917,1378720156909,1413079895277,1448545881325,1482905619693,399597], [(49280,1008539,0),(32900,3256002740379,0),(16516,3187283263643,0),(32898,3256002740315,0),(16514,3187283263579,0),(134,131163,0)]⟩

private def certRow15 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(2,12),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,7),(6,12),(7,13),(12,14)], 14, [2446,35214,104846,166286,235918,1169308227982,1238091536782,1313286949262,1378718161294,1413077899662,1448544934286,1482904672654,1553908894094], []⟩

private def certRow16 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,7),(6,12),(7,13)], 12, [3276,105676,1238091537612,1273491463372,232652,1378720156876,1413079895244,1448545881292,1482905619660,433356], [(64,28,0),(68,30,0),(66,30,17022066758658223604800),(70,131161,0)]⟩

private def certRow17 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(8,11),(8,12),(9,10),(10,13),(13,14),(13,15)], 6, [32870,65638,1246784159846,1282353954918,1378991800422,1419656593510,1452942590054,1486194016358,1520553754726,1557095546982,1594847461478,1629207199846], [(137,464909,0)]⟩

private def certRow18 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,4),(1,13),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(8,11),(8,12),(9,10),(10,13),(13,14)], 14, [1454,66990,132526,174510,305582,1133944023470,1202626668974,1308893555118,1343253293486,1378991801774,1452942558638,1486202513838,1520562252206], []⟩

private def certRow19 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(8,11),(8,12),(9,10),(10,13)], 13, [1101697160525,70989,1202628891981,140621,173389,1308892403021,1343252141389,1378718127437,300365,1486194021709,1520553760077], [(1024,34,0),(1026,36,0)]⟩

private def certRow20 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,7),(5,10),(5,11),(6,7),(6,12)], 10, [2218,34986,1169308196010,105642,1238091537578,203946,1346572945578,1378718162090,1413077900458,1518508968106], [(32,38,459338146197867200577),(2080,38,458113167099222425665)]⟩

private def certRow21 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(2,12),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(12,14),(14,15)], 15, [78287,105935,209359,1102068161999,1136427900367,1238091537871,1273491463631,1343252148687,1378718162383,1413077900751,1448544935375,1482904673743,1514009632207], []⟩

private def certRow22 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(2,12),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,12),(6,13),(6,14),(12,14),(14,15)], 7, [32871,65639,399463,432231,464999,1100665526375,1238026819687,1321107226727,1378720553063,1413080291431,1448557877351,1482917615719,1630344872039], []⟩

private def certRow23 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(2,12),(2,14),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,12),(6,13),(12,14),(14,15)], 7, [1100667557991,32871,65639,1238026819687,1319026851943,1378720553063,1413080291431,1448559908967,1482919647335,399463,432231,1630344872039], [(16424,921935,0)]⟩

private def certRow24 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(2,12),(2,14),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,12),(6,13),(7,14),(12,14)], 13, [3277,78029,232653,471245,1133953387725,1202626965709,1238106344653,1273875369165,1378720156877,1413079895245,1448545881293,1482905619661,1526929034445], []⟩

private def certRow25 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(2,12),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,12),(6,13),(12,14)], 14, [2446,35214,104846,1238091536782,166286,1378718161294,1413077899662,1448544934286,1482904672654,432526], [(4224,42,0),(4160,44,0),(4288,465309,0),(4100,46,0),(4228,48,0),(4164,417949,0)]⟩

private def certRow26 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(2,12),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,12),(6,13),(12,13)], 13, [3277,35213,78029,104845,1238091536781,166285,232653,1378720156877,1413079895245,1448545881293,1482905619661], [(4160,14,16986400428841528035360)]⟩

private def certRow27 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,6),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,11),(7,12),(7,13),(10,14),(10,15)], 8, [1160,66696,1209407702152,1283325953160,1317651088520,1343452415112,1448853111944,1484011930760,1519451636872,1553811375240,1591455253640,1625814992008], [(530,598097,0)]⟩

private def certRow28 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,6),(1,2),(1,4),(2,5),(3,6),(3,7),(3,10),(4,8),(4,9),(5,10),(5,11),(6,11),(7,12),(7,13),(10,14)], 14, [3406,70990,200014,232782,365902,1136198356302,1209034413390,1238091631950,1273491557710,1378720157006,1413079895374,1519445415246,1553805153614], []⟩

private def certRow29 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,6),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,11),(7,12),(7,13)], 10, [2218,34986,1169308200106,1238091639978,208042,1343452383402,1378718264490,1413078002858,1484011899050,1519451637930,1553811376298], [(32,54,0),(40,56,0)]⟩

private def certRow30 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,6),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,7),(5,10),(5,11),(6,11),(7,12),(10,13),(10,14)], 12, [3308,70892,199916,333036,365804,1136198356204,1209034413292,1238091631852,1273491557612,1378720156908,1413079895276,1557095517420,1591455255788], []⟩

private def certRow31 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,6),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,7),(5,10),(5,11),(6,11),(7,12)], 10, [2218,34986,1169311243434,105642,1238091537578,208042,1343452383402,1378718162090,1413077900458,1484011899050,400554], [(32,60,0)]⟩

private def certRow32 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(0,6),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,11)], 7, [6247,32871,65639,1238097041511,196711,1378720159847,1413079898215,1448545884263,366695], [(8,58,0),(40,62,0)]⟩

private def certRow33 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,12),(6,13)], 12, [3276,232652,1378720156876,1413079895244,1448545881292,1482905619660], [(64,8,0),(8256,16,0),(96,22,0),(8288,3105462751577,0),(80,22,17022066758658223604800),(8272,3105462815001,0),(112,26,0),(72,32,531904715264406685728),(8264,864473,0),(104,40,15395881200539240480),(88,40,15321644374422553664),(68,50,0),(8260,52,0),(100,64,224379893490810914),(84,264345,0),(76,196761,0),(66,50,17022066758658223604800),(8258,52,493784068614465356864),(98,331865,0),(82,64,224452392539783233),(74,196697,0),(70,131161,0)]⟩

private def certRow34 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,11),(6,12),(11,13),(12,14),(12,15)], 8, [1160,66696,1209407702152,1283325953160,1317651088520,1484011930760,1518371669128,1558169257096,1593637340296,1627997078664], [(1552,2897089733201,0),(1168,2897091762641,0),(656,2826159790545,0),(1042,2897706418257,0),(530,598097,0),(146,2686928097361,0)]⟩

private def certRow35 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(2,12),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,11),(6,12),(7,10),(7,15),(11,13),(12,14)], 10, [2218,34986,208042,395434,437418,1169308200106,1202670742698,1238027676842,1378720156906,1413079895274,1484011899050,1593637341354,1622524594346], []⟩

private def certRow36 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(2,12),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,11),(6,12),(11,13),(12,14)], 7, [1100658088039,32871,65639,1238097041511,1283335454823,1317651120231,1378720553063,1413080291431,366695,399463,1558169288807,1593505585255], [(1032,70,0)]⟩

private def certRow37 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,11),(6,12),(11,13)], 12, [3276,1202626669772,1238026595532,175308,232652,1378720156876,1413079895244,1448545881292,1482905619660,437452], [(64,68,0),(68,72,0),(66,20,0),(70,131161,0)]⟩

private def certRow38 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(6,11),(6,12),(7,9),(7,13),(8,14),(8,15)], 10, [2218,34986,140458,238762,1169308230826,1210413254826,1308892472490,1416366164138,1484011899050,1518371637418,1553805117610,1589273168042,1623632906410], []⟩

private def certRow39 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(6,11),(6,12),(7,9),(7,13),(8,10),(8,14)], 14, [37134,174350,299278,1100658020622,1168339407118,1202663493902,1238026594574,1308893417742,1343253156110,1448544866574,1484011901198,1518371639566,1553805119758], []⟩

private def certRow40 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(6,11),(6,12),(7,9),(7,13)], 8, [1160,1136022234248,66696,1210414335112,173192,1308893553800,238728,1416366195848,1484011930760,1518371669128,1553805149320], [(16,76,0),(1040,78,0)]⟩

private def certRow41 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(4,11),(5,10),(5,11),(6,11),(6,12)], 7, [1101697226855,32871,65639,1248931643495,1283256811623,1317651120231,1379058909287,1413418647655,1448851046503,366695,399463], [(8,80,459342788231872743456)]⟩

private def certRow42 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(3,11),(4,8),(4,9),(5,10),(5,11),(6,11),(6,12),(7,10),(7,13),(10,14)], 12, [3276,109772,175308,232652,363724,1136197340364,1173942807756,1238097038540,1378720156876,1413079895244,1448545881292,1554045570252,1591455255756], []⟩

private def certRow43 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(3,11),(4,8),(4,9),(5,10),(5,11),(6,11),(6,12),(7,13),(7,14)], 10, [2218,34986,1169308200106,109738,1238091541674,208042,1378718166186,1413077904554,1484011899050,1518643185834,1553805117610,1588164855978], [(160,84,18202732616201751595040)]⟩

private def certRow44 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(3,11),(4,8),(4,9),(5,10),(5,11),(6,11),(6,12),(7,10),(7,13)], 10, [2218,34986,1169308200106,109738,1238091541674,208042,1378718166186,1413077904554,363754,1518643185834,1553805117610], [(160,84,0)]⟩

private def certRow45 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(3,11),(4,8),(4,9),(5,10),(5,11),(6,11),(6,12)], 7, [1100658088039,32871,65639,1238097041511,175207,207975,1378720328807,1413080067175,366695,399463], [(8,86,0),(1032,88,0)]⟩

private def certRow46 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,11),(6,12)], 11, [2219,34987,232651,1378720156875,1413079895243,1448545881291,1518371637419], [(96,74,0),(112,82,0),(104,90,0),(100,64,224379892417069090)]⟩

private def certRow47 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,7),(6,12)], 7, [3271,32871,65639,1378720156871,1413079895239,1448545881287,1482905619655,399463], [(72,32,0),(104,40,0),(88,40,14168722698017014848)]⟩

private def certRow48 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,6),(5,10),(5,11),(6,12),(8,9),(8,13),(8,14),(9,15)], 15, [37167,1209203200303,139567,1277853471023,1311105913135,1343253156143,266543,1448544866607,1482904604975,1518371639599,434479,467247], [(517,133151,0)]⟩

private def certRow49 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,6),(5,10),(5,11),(6,9),(6,12),(8,13),(8,14),(9,15)], 12, [3276,70860,140492,232652,333004,365772,500940,1202659140812,1273458992332,1378720156876,1413079895244,1554913430732,1589273169100], []⟩

private def certRow50 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(1,9),(2,5),(3,6),(3,7),(4,8),(4,9),(5,6),(5,10),(5,11),(6,12),(8,13),(8,14),(9,15)], 15, [1327,37167,66863,1209203164463,132399,1277853500719,1311105913135,1343457658159,266543,1448682194223,1483041932591,1518440809775], [(25088,934751,0)]⟩

private def certRow51 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,4),(1,9),(2,5),(3,6),(3,7),(4,8),(4,9),(5,6),(5,10),(5,11),(6,9),(6,12),(8,13),(8,14)], 7, [32871,65639,170087,301159,399463,1101697161319,1246820892775,1315469066343,1378987606119,1448688517223,1483048255591,1554921848935,1589281587303], []⟩

private def certRow52 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,6),(5,10),(5,11),(6,12),(8,13),(8,14)], 9, [1161,66697,1209203164297,1277853500553,1343457657993,1448682194057,1483041932425,1518440809609,434313,467081], [(272,96,0),(80,98,0),(336,2757440313747,0),(18,100,0),(274,532563,0),(82,102,0)]⟩

private def certRow53 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,6),(5,10),(5,11),(6,12),(8,9),(8,13)], 9, [1161,37129,66697,1209203164297,1277853500553,1311105913097,1343457657993,1448682194057,1483041932425,1518440809609,434313], [(272,32,531904642595706505217)]⟩

private def certRow54 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,4),(1,8),(2,5),(3,6),(3,7),(4,8),(4,9),(5,6),(5,10),(5,11),(6,12),(8,13)], 9, [1161,41097,66697,1209203164297,1277853500553,1311105917065,1343457657993,263305,1448682194057,1483041932425,1518440809609,434313], [(16,100,509365740288707412461600)]⟩

private def certRow55 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,6),(5,10),(5,11),(6,12)], 8, [1160,66696,1209203164296,1277853500552,1343457657992,1448682194056,1483041932424,1518440809608], [(16,104,0),(528,106,0),(80,74,493749165717353235520),(592,2826159790481,0),(18,108,0),(530,598097,0),(82,64,224452422604554305)]⟩

private def certRow56 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(8,11),(8,12),(9,10)], 10, [2218,34986,70954,1202659140778,140458,1308892472490,1343252210858,266538,1486193952938,1520553691306], [(544,38,0)]⟩

private def certRow57 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(9,10)], 8, [1160,1133944054920,66696,1202626667656,173192,1308893553800,1343253292168,1419656561800,337032], [(16,112,0)]⟩

private def certRow58 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,7),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(6,11),(6,12),(7,9),(8,13),(8,14)], 10, [2218,34986,140458,238762,1169308230826,1210413254826,1309126199466,1378993834154,1416366164138,1484019206314,1518378944682,1554913429674,1589273168042], []⟩

private def certRow59 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,7),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(6,11),(6,12),(7,9)], 8, [1160,1136022234248,66696,1210414335112,173192,1309126231176,238728,1416366195848,1448787051656,1484019205256,1518378943624], [(16,116,0)]⟩

private def certRow60 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(6,11),(6,12),(7,9)], 7, [32871,65639,1246784159847,1281109327975,1308893417767,266535,333095,366695,399463], [(520,80,0),(521,118,0)]⟩

private def certRow61 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(7,9)], 6, [1101697162342,32870,65638,1246784159846,1281109327974,1349863374950,1378991800422,302182,1448783937638], [(8,120,0)]⟩

private def certRow62 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,7),(4,8),(5,7),(5,9),(6,10),(6,11),(8,12),(8,13),(9,14),(9,15)], 10, [3274,1133943950538,1168269085898,1244636646602,1278961781962,232650,1378720156874,1414186142922,1520553692362,1554913430730,1590381513930,1624741252298], [(2120,733397,0)]⟩

private def certRow63 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,7),(4,8),(5,7),(5,9),(6,10),(6,11),(7,9),(8,12),(8,13),(9,14)], 14, [70958,105774,138542,171310,234798,1101697094958,1136022230318,1308892402990,1378718127406,1449652196654,1484011935022,1520553760046,1554913498414], []⟩

private def certRow64 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(2,9),(3,6),(3,7),(4,7),(4,8),(5,7),(5,9),(6,10),(6,11),(8,12),(8,13),(9,14)], 14, [2350,35118,70958,166190,234798,1210242304302,1244567472430,1309130393902,1378922531118,1449652160814,1484011899182,1520553691438,1554913429806], []⟩

private def certRow65 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,7),(4,8),(5,7),(5,9),(6,10),(6,11),(8,12),(8,13)], 9, [2217,34985,105641,138409,1309130393769,1378922530985,1449652160681,1484011899049,1520553691305,1554913429673], [(32,124,0),(160,126,0),(36,128,0),(164,469139,0)]⟩

private def certRow66 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,7),(4,8),(5,7),(5,9),(6,10),(6,11),(7,8),(8,12)], 9, [2217,34985,1168269122729,105641,138409,1309130393769,1348754999465,269481,1449652160681,1484011899049,1520553691305], [(32,126,14699004129616650667072)]⟩

private def certRow67 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,2),(1,4),(1,8),(2,5),(3,6),(3,7),(4,7),(4,8),(5,7),(5,9),(6,10),(6,11),(8,12)], 9, [2217,34985,1168273185961,105641,138409,1309130393769,1344594249897,1378922530985,1449652160681,1484011899049,1520553691305], [(32,128,14699004129616650667072)]⟩

private def certRow68 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,7),(4,8),(5,7),(5,9),(6,10),(6,11)], 8, [1160,66696,105608,171144,1309131474056,1414356010120,1449652192392,1484011930760], [(16,130,0),(144,132,0),(18,134,0),(146,467025,0)]⟩

private def certRow69 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,7),(4,8),(5,7),(5,9),(6,7),(6,10)], 8, [1160,1136022199432,66696,105608,171144,203912,1346572977288,1414356010120,1449789490312], [(16,132,11974269014969026561)]⟩

private def certRow70 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(0,6),(1,2),(1,4),(2,5),(3,6),(3,7),(4,7),(4,8),(5,7),(5,9),(6,10)], 8, [1160,1136025246856,66696,105608,171144,1309131474056,1343452415112,1414356010120,1449652192392], [(16,134,11974269014969026561)]⟩

private def certRow71 : QuotientRow :=
  ⟨10, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,7),(4,8),(5,7),(5,9)], 6, [32870,65638,138342,171110,1378924691558,1414357090406], [(8,136,0),(136,138,0),(9,140,0),(137,464909,0)]⟩

private def certRow72 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,6),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,12),(7,13),(7,14),(12,14),(12,15)], 13, [3309,1136025549037,1169311545581,1238091631853,1273491557613,199917,1378720156909,1413079895277,1448545881325,1482905619693,407789], [(49280,1008539,0),(32904,10,583700354332487309264928),(16520,932059,0)]⟩

private def certRow73 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,6),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,12),(7,13),(7,14)], 12, [3276,32972,65740,98508,232652,1378720156876,1413079895244,1448545881292,1482905619660], [(16448,144,0),(8256,144,582562420807271773734944),(24640,932697,0),(96,58,531940743889626957856),(16480,3176342229337,0),(8288,3107622752601,0),(80,58,531938564657548198976),(16464,3176342227225,0),(8272,3107622750489,0),(112,118,16620965647215593504)]⟩

private def certRow74 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,6),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11),(6,12)], 7, [6247,32871,65639,196711,1378720159847,1413079898215,1448545884263,1482905622631,399463], [(8,146,0),(40,64,263786449353246752),(24,64,261607217274487872),(56,140,13871685828708384)]⟩

private def certRow75 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,10),(5,11)], 6, [32870,65638], [(8,66,0),(2056,92,0),(1032,92,14208056627021580320),(3080,731789,0),(520,92,14168722698017014848),(2568,2965809209933,0),(1544,2897089733197,0),(264,92,14133819800904893504),(2312,2965809209869,0),(1288,2897089733133,0),(776,598541,0),(136,94,0),(2184,2965811239373,0),(1160,2897091762637,0),(648,2826159790541,0),(392,2757440313805,0),(40,110,0),(2088,114,12604019787827201),(1064,114,11478119880984577),(552,122,11478119880984577),(296,122,11478086594988033),(168,114,8103718630326337),(24,110,14168722698017014848),(2072,122,9226390900737026),(1048,122,9226357614740482),(536,114,10352290807579650),(280,114,9226390900737026),(152,114,8101590473015330),(56,142,360853660600352),(9,148,0),(2057,64,0),(1033,64,372998571739416608),(521,64,333664642734851136),(265,64,298761745622729792),(137,464909,0),(41,331789,0),(25,264205,0)]⟩

private def certRow76 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(1,8),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(6,12),(6,13),(7,14),(7,15),(8,10),(9,11)], 10, [2218,34986,66826,140458,299274,369834,1202659140778,1308892472490,1343252210858,1518371637418,1552731375786,1588164855978,1622524594346], []⟩

private def certRow77 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(6,12),(6,13),(7,14),(7,15),(9,11)], 8, [1160,66696,1202626667656,173192,1308893553800,1343253292168,369800,1518371669128,1552731407496,1588164887688,1622524626056], [(1552,666193,0),(1042,152,0),(530,598097,0)]⟩

private def certRow78 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(2,12),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(6,7),(6,12),(7,13),(9,11),(12,14)], 14, [2446,35214,104846,166286,235918,1169308227982,1238091536782,1313286949262,1378718161294,1413077899662,1448783939982,1487267694990,1553908894094], []⟩

private def certRow79 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(6,7),(6,12),(6,13),(7,14),(9,11)], 14, [3310,104686,1246784130286,1281109265646,199918,1378720156910,1414186142958,1448545881326,1487267695854,399598,432366], [(132,156,18168144971030260189216),(130,156,18168142721429437252672),(134,131165,0)]⟩

private def certRow80 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,7),(1,2),(1,4),(1,8),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(6,12),(6,13),(7,14),(8,10),(9,11),(13,14),(14,15)], 10, [2218,34986,66826,140458,299274,369834,1210108224682,1320105805994,1343252210858,1518378944682,1561458641066,1594711083178,1630178117802], []⟩

private def certRow81 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,7),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(6,12),(6,13),(7,14),(9,11),(13,14),(14,15)], 8, [1160,66696,1210109305992,173192,1320105804936,1343253292168,369800,1518378943624,1561458640008,1594711082120,1630178116744], [(1552,666193,0),(1042,160,0),(530,598097,0)]⟩

private def certRow82 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,7),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(6,12),(6,13),(7,14),(9,11)], 14, [3310,33006,65774,98542,1246784159982,1281109328110,199918,1378991800558,1414186142958,1448783937774,1487302328558], [(8320,162,0),(4224,162,583670378373198953678880),(12416,865053,0)]⟩

private def certRow83 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(6,12),(6,13),(9,11)], 7, [32871,65639,1246784159847,1281109327975,1378991800423,1448783937639,1487302328423,399463,432231], [(8,154,0),(520,80,531940743889626957856),(72,158,0),(584,2828372285839,0),(9,164,0),(521,118,15431909825759512608),(73,399375,0)]⟩

private def certRow84 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(1,8),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(6,7),(6,12),(7,13),(8,10),(9,11),(12,14),(12,15)], 10, [2218,34986,66826,140458,299274,369834,1202659140778,1313286949034,1346572945578,1518508968106,1553908893866,1593637341354,1627997079722], []⟩

private def certRow85 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(6,7),(6,12),(7,13),(9,11),(12,14),(12,15)], 8, [1160,66696,1202626667656,173192,1313286980744,1346572977288,369800,1518508967048,1553908892808,1593637340296,1627997078664], [(1552,666193,0),(1042,168,0),(530,598097,0)]⟩

private def certRow86 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(6,7),(6,12),(7,13),(9,11)], 12, [3276,105676,1246784130252,1281109265612,232652,1378720156876,1414186142924,1448545881292,1487267695820,433356], [(64,170,0),(68,156,0),(66,156,17022138745883517355072),(70,131161,0)]⟩

private def certRow87 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(6,7),(6,12),(9,11)], 7, [3271,32871,65639,1246784159847,1281109327975,1378991800423,1414186142919,1448783937639,1487302328423,399463], [(72,172,0)]⟩

private def certRow88 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,6),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(6,12),(9,11)], 7, [6247,32871,65639,1246784159847,1281109327975,196711,1378991800423,1414186145895,1448783937639,1487302328423,399463], [(8,164,14699004163668257638432)]⟩

private def certRow89 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10),(9,11)], 6, [32870,65638,1246784159846,1281109327974,1378991800422,1448783937638,1487302328422], [(8,166,0),(520,122,11584668356937760),(136,174,0),(648,2828372285901,0),(9,176,0),(521,140,8242251792844832),(137,464909,0)]⟩

private def certRow90 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9),(5,9),(5,10)], 9, [1161,34985,66697], [(48,178,0),(1072,114,0),(304,114,9335100819997760),(176,122,0),(112,122,11584668356937760),(56,142,360955666073632)]⟩

private def certRow91 : QuotientRow :=
  ⟨10, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,8),(4,9)], 5, [1093,32837,98373,132165], [(4,150,0),(516,180,0),(260,180,11550616782473248),(772,598539,0),(132,180,11512204741445633),(644,2826159790539,0),(388,2757440313803,0),(68,180,11478119880984577),(580,2826159790475,0),(324,2757440313739,0),(196,465291,0)]⟩

private def certRow92 : QuotientRow :=
  ⟨9, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7),(4,7),(4,8)], 5, [1093,32837,98373,132165,1309130391621,1378922529861], [(4,180,9260440327717890),(132,142,0)]⟩

private def certRow93 : QuotientRow :=
  ⟨8, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(3,7)], 4, [2084,65572,98340,165924], [(2,182,0),(130,184,0),(66,184,9009939712032),(194,465289,0)]⟩

private def certRow94 : QuotientRow :=
  ⟨6, [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5)], 3, [34819,66563,132099,165891], [(1,186,0)]⟩

private def certRow95 : QuotientRow :=
  ⟨5, [(0,1),(0,2),(0,3),(1,2),(1,4)], 2, [98338,132098], [(3,188,0)]⟩

private def certRow96 : QuotientRow :=
  ⟨4, [(0,1),(0,2),(0,3),(1,2)], 1, [98369], [(5,190,0)]⟩

private def certRow97 : QuotientRow :=
  ⟨3, [(0,1),(0,2),(1,2)], 0, [], [(6,192,0)]⟩

private def certRow98 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12),(3,13),(3,14),(4,7),(4,15),(7,9)], 10, [1226,165066,238794,1379997320394,1168372827338,1202732565706,1479620666570,1513980404938,1549413885130,1583773623498,1236989617354], [(578,194,1226),(32834,194,1226),(33344,194,9418)]⟩

private def certRow99 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12),(3,13),(3,14),(4,7),(4,15),(7,11)], 12, [32844,98380,131148,240716,1619442827340,1306919043148,1272388496460,1549413887052,1583773625420,1449590500428,1415230762060], [(261,194,76),(2053,194,76),(2308,194,11340)]⟩

private def certRow100 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12),(3,13),(3,14),(4,7),(4,15)], 7, [32903,65671,98439,1191,197799], [(304,194,8359),(560,196,0),(1072,196,583706117849126231181344),(2096,198,0),(4144,198,583705002047134178052128),(8240,198,581273526622715356711968),(16432,198,581272409730007768828960),(32816,194,15495)]⟩

private def certRow101 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12),(3,13),(3,14),(4,7),(4,9),(7,15)], 9, [32905,65673,98441,171145,498825,1225,1479617453193,1513977191561,1549410671753,1583770410121,1379997320393], [(208,194,7305),(1104,194,10441)]⟩

private def certRow102 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12),(3,13),(3,14),(4,7),(4,9)], 7, [32903,65671,98439,205959,1191,1479617488007,1513977226375,1549410706567,1583770444935,1449857647783], [(48,202,0),(304,194,8359),(560,194,9351)]⟩

private def certRow103 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12),(3,13),(3,14)], 4, [164868,197636,362500,395268,429060,461828], [(3,194,1028),(5,194,2052),(9,194,3076),(129,200,0),(257,200,583706118938776614045728),(513,200,583706116619939910617120),(1025,200,583706116618874758727712),(7,194,1028),(11,194,1028),(131,194,1028),(259,194,1028),(515,194,1028),(1027,194,1028),(13,194,2052),(133,194,2052),(261,194,2052),(517,194,2052),(1029,194,2052),(137,194,3076),(265,194,3076),(521,194,3076),(1033,194,3076),(385,534985,0),(641,204,0),(1153,204,17022139904768805537824),(769,204,17022140994419188402208),(1281,204,17022139903703653648416),(1537,668233,0)]⟩

private def certRow104 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12),(3,7),(3,13),(7,14),(4,8),(4,15),(8,11)], 12, [32844,98380,131148,273484,1619476381772,1549649608780,1486233894988,1306919010380,1588240449612,1272388529228,1343255489612,1449590533196,1415230794828,1102973250636], []⟩

private def certRow105 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12),(3,7),(3,13),(7,14),(4,8),(4,15)], 8, [32904,65672,98440,1192,197800,466088,1549649608840,1449585122472,1415225384104], [(176,194,7336),(2096,208,0),(4144,208,583705002047134178052128),(32816,194,15496)]⟩

private def certRow106 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12),(3,7),(3,13),(7,14)], 4, [164868,197636,362500,395268,429060,232452,1449590492164,1415230753796], [(3,194,1028),(5,194,2052),(9,194,3076),(257,210,0),(16385,198,505716851847102658056224),(7,194,1028),(11,194,1028),(259,194,1028),(16387,194,1028),(13,194,2052),(261,194,2052),(16389,194,2052),(265,194,3076),(16393,194,3076),(16641,3176329718281,0)]⟩

private def certRow107 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12),(3,7),(3,13),(7,9),(9,14),(10,13),(10,15)], 13, [39245,301389,65645,131181,171117,1590451804493,1102973016397,1315573891181,1379798391917,1479617453165,1513977191533,1625847667821], [(1160,194,7277)]⟩

private def certRow108 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12),(3,7),(3,13),(7,9),(9,14)], 10, [1226,165066,468170,238794,1379996271818,1168339272906,1237058749642,1479619617994,1513979356362,1202629878986], [(66,194,1226),(576,194,9418),(8256,214,0),(578,194,1226),(8258,194,1226),(8768,194,9418)]⟩

private def certRow109 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12),(3,7),(3,13),(7,9),(9,11),(8,14),(8,15)], 12, [32844,98380,131148,306252,1487372582988,1315573891148,1549649608780,1279134826572,1449860890700,1589313110092,1623672848460,1379798395980,1345438657612,1100760788044], []⟩

private def certRow110 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12),(3,7),(3,13),(7,9),(9,11)], 8, [1192,197800,302248,105640,1350064669864,1487370454184,1514354705576,1549653968040,1133950311592,1237029526696,1168271252648,1449585122472], [(32,218,0)]⟩

private def certRow111 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12),(3,7),(3,13),(7,9)], 9, [1225,165065,429289,267497,38121,1168339272905,1237058749641], [(192,216,0),(200,194,3305),(1216,194,10441),(2240,220,0),(4288,220,492741412732994160672)]⟩

private def certRow112 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12),(3,7),(3,13),(7,11),(11,14),(12,8),(12,15)], 8, [2440,362888,197800,105640,1592597154184,1139478104456,1237058947464,1180280292520,1549411916968,1449585122472,1415225384104,1627859819688], [(4256,194,7336)]⟩

private def certRow113 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12),(3,7),(3,13),(7,11),(11,14)], 12, [32844,98380,131148,470092,240716,1549649608780,1306919010380,1272387447884,1449590500428,1415230762060], [(5,194,76),(260,224,0),(2052,194,11340),(261,194,76),(2053,194,76),(2308,194,11340)]⟩

private def certRow114 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12),(3,7),(3,13),(7,11),(11,9),(10,14),(10,15)], 13, [32877,65645,131181,367725,171117,1420800589933,1352149270637,1449865052269,1380004724845,1100796501101,1625856253037,1591496514669,1306746264685,1513977191533], []⟩

private def certRow115 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12),(3,7),(3,13),(7,11),(11,9)], 10, [1226,165066,369866,1210478232778,1420798461130,1180280292554,1379996271818,1514352575690,1237058749642,1549411919050,1343253488842,1133979739338], [(64,228,0)]⟩

private def certRow116 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12),(3,7),(3,13),(7,11)], 11, [32843,98379,131147,3307,429291,267499,1306919010379], [(132,226,0),(164,194,5355),(644,230,0),(1156,230,493857214725047289888),(4228,194,12363)]⟩

private def certRow117 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12),(3,7),(3,13)], 7, [32871,65639,131175,1191,197799], [(40,212,0),(296,194,8359),(552,222,0),(1064,222,493857214725047289888),(2088,232,0),(4136,232,492741412732994160672),(8232,194,13415)]⟩

private def certRow118 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12),(3,7),(3,9),(7,13),(9,14)], 4, [164868,197636,362500,395268,297988,232452,1590319809540,1553814717444,1379798387716,1449590492164], [(3,194,1028),(5,194,2052),(9,194,3076),(7,194,1028),(11,194,1028),(13,194,2052)]⟩

private def certRow119 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12),(3,7),(3,9),(7,13)], 9, [32873,65641,131177,433257,171113,1225,1479617453161,1513977191529,1379996271817], [(72,236,0),(200,194,7273),(1096,194,10441)]⟩

private def certRow120 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12),(3,7),(3,9)], 7, [32871,65639,131175,205927,1191,1479617487975,1513977226343,1449856599207], [(40,238,0),(296,194,8359),(552,194,9319)]⟩

private def certRow121 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,11),(2,12)], 3, [164867,197635,362499,395267], [(1,206,0),(3,194,1027),(5,194,2051),(17,194,4099),(129,234,0),(257,234,493858304375430154272),(513,234,493855985538726725664),(1025,234,493855984473574836256),(7,194,1027),(19,194,1027),(131,194,1027),(259,194,1027),(515,194,1027),(1027,194,1027),(21,194,2051),(133,194,2051),(261,194,2051),(517,194,2051),(1029,194,2051),(145,194,4099),(273,194,4099),(529,194,4099),(1041,194,4099),(385,534983,0),(641,240,0),(1153,240,14241868808598947872),(769,240,14242958458981812256),(1281,240,14241867743447058464),(1537,668231,0)]⟩

private def certRow122 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,7),(2,11),(7,12),(3,8),(3,13),(8,14)], 4, [164868,197636,362500,231428,265220,429060,1449590491140,1415230752772], [(3,194,1028),(5,194,2052),(9,194,3076),(4097,208,432593886280258804617248),(16385,208,505716851847102658056224),(7,194,1028),(11,194,1028),(4099,194,1028),(16387,194,1028),(13,194,2052),(4101,194,2052),(16389,194,2052),(4105,194,3076),(16393,194,3076),(20481,3178477271817,0)]⟩

private def certRow123 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,7),(2,11),(7,12),(3,8),(3,13)], 8, [32872,65640,131176,1192,197800,400552,1479856390248,1449585089704,1415225351336], [(40,244,0),(168,194,7336),(8232,194,13416)]⟩

private def certRow124 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,7),(2,11),(7,12)], 3, [164867,197635,362499,231427,1449590491139,1415230752771], [(1,212,14589548678357931068448),(3,194,1027),(5,194,2051),(17,194,4099),(257,246,0),(4097,232,421260279447369616416),(7,194,1027),(19,194,1027),(259,194,1027),(4099,194,1027),(21,194,2051),(261,194,2051),(4101,194,2051),(273,194,4099),(4113,194,4099),(4353,3038823655943,0)]⟩

private def certRow125 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,7),(2,11),(7,9),(9,12),(8,13),(8,14),(10,11),(10,15)], 15, [77135,39247,301391,1379791875407,1345432137039,1554953350479,1589313088847,1100760558927,1306918989135,1278893660495,1521732327759,1479856396623,1202665593167,1237025331535], []⟩

private def certRow126 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,7),(2,11),(7,9),(9,12),(8,13),(8,14),(10,13),(10,15)], 13, [38157,234765,301389,1176055616781,1100796368141,1625856120077,1306746131725,1278893660493,1521732327757,1479856396621,1202665593165,1237025331533,1589313313101], []⟩

private def certRow127 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,7),(2,11),(7,9),(9,12),(8,13),(8,14)], 10, [1226,165066,402634,238794,1379995223242,1202665456842,1237025195210,1168270140618], [(66,194,1226),(576,194,9418),(2112,250,0),(8256,252,0),(16448,252,582562420807271773734944),(578,194,1226),(2114,194,1226),(8258,194,1226),(16450,194,1226),(2624,194,9418),(8768,194,9418),(16960,194,9418),(10304,3109893968597,0),(18496,3178613445333,0),(24640,934741,0)]⟩

private def certRow128 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,7),(2,11),(7,9),(9,12)], 8, [1192,197800,302248,72872,1521729143976,1479860749480,1202630991016,1236990729384,1449585089704], [(32,254,0),(34,194,1192),(160,194,7336),(162,194,1192)]⟩

private def certRow129 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,7),(2,11),(7,9)], 9, [1225,165065,362729,267497,38121,1202665456841,1237025195209], [(192,256,0),(196,194,2281),(1216,194,10441)]⟩

private def certRow130 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,7),(2,11)], 7, [32839,98375,131143,1191,197799], [(36,248,0),(292,194,8359),(548,258,0),(1060,258,406810753316784160),(2084,194,11335)]⟩

private def certRow131 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,7),(2,9),(7,11),(9,12)], 3, [164867,197635,296963,231427,1521566778371,1485061686275,1379798386691,1449590491139], [(1,236,14589548678357931068448),(3,194,1027),(5,194,2051),(17,194,4099),(7,194,1027),(19,194,1027),(21,194,2051)]⟩

private def certRow132 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,7),(2,9),(7,11)], 9, [32841,98377,131145,367689,171081,1225,1379995223241], [(68,262,0),(196,194,7241),(1092,194,10441)]⟩

private def certRow133 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10),(2,7),(2,9)], 7, [32839,98375,131143,205895,1191,1449855550631], [(36,264,0),(292,194,8359),(548,194,9287)]⟩

private def certRow134 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8),(6,9),(6,10)], 2, [164866,197634], [(1,242,0),(3,194,1026),(9,194,3074),(17,194,4098),(129,260,0),(257,260,407900403699648544),(513,260,405581566996219936),(1025,260,405580501844330528),(11,194,1026),(19,194,1026),(131,194,1026),(259,194,1026),(515,194,1026),(1027,194,1026),(25,194,3074),(137,194,3074),(265,194,3074),(521,194,3074),(1033,194,3074),(145,194,4098),(273,194,4098),(529,194,4098),(1041,194,4098),(385,534981,0),(641,266,0),(1153,266,10493986108180512),(769,266,11583636491044896),(1281,266,10492920956291104),(1537,668229,0)]⟩

private def certRow135 : QuotientRow :=
  ⟨9, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(5,7),(5,8)], 6, [65574,98342,131110,267302,234534], [(2,268,0),(3,194,38),(34,194,5158),(35,194,38)]⟩

private def certRow136 : QuotientRow :=
  ⟨7, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6)], 5, [65573,98341,131109], [(2,270,0),(3,194,37),(66,194,6181),(67,194,37)]⟩

private def certRow137 : QuotientRow :=
  ⟨5, [(0,1),(0,2),(0,3),(0,4)], 1, [], [(1,272,0),(5,194,2049),(9,194,3073),(17,194,4097),(13,194,2049),(21,194,2049),(25,194,3073)]⟩

private def certificateRows : Array QuotientRow := #[
  certRow0,certRow1,certRow2,certRow3,certRow4,certRow5,certRow6,certRow7,
  certRow8,certRow9,certRow10,certRow11,certRow12,certRow13,certRow14,certRow15,
  certRow16,certRow17,certRow18,certRow19,certRow20,certRow21,certRow22,certRow23,
  certRow24,certRow25,certRow26,certRow27,certRow28,certRow29,certRow30,certRow31,
  certRow32,certRow33,certRow34,certRow35,certRow36,certRow37,certRow38,certRow39,
  certRow40,certRow41,certRow42,certRow43,certRow44,certRow45,certRow46,certRow47,
  certRow48,certRow49,certRow50,certRow51,certRow52,certRow53,certRow54,certRow55,
  certRow56,certRow57,certRow58,certRow59,certRow60,certRow61,certRow62,certRow63,
  certRow64,certRow65,certRow66,certRow67,certRow68,certRow69,certRow70,certRow71,
  certRow72,certRow73,certRow74,certRow75,certRow76,certRow77,certRow78,certRow79,
  certRow80,certRow81,certRow82,certRow83,certRow84,certRow85,certRow86,certRow87,
  certRow88,certRow89,certRow90,certRow91,certRow92,certRow93,certRow94,certRow95,
  certRow96,certRow97,certRow98,certRow99,certRow100,certRow101,certRow102,certRow103,
  certRow104,certRow105,certRow106,certRow107,certRow108,certRow109,certRow110,certRow111,
  certRow112,certRow113,certRow114,certRow115,certRow116,certRow117,certRow118,certRow119,
  certRow120,certRow121,certRow122,certRow123,certRow124,certRow125,certRow126,certRow127,
  certRow128,certRow129,certRow130,certRow131,certRow132,certRow133,certRow134,certRow135,
  certRow136,certRow137]

private def certificateDB (i : Nat) : QuotientRow := certificateRows.getD i default

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem certAllChecked (i : Fin 138) : quotientOK certificateDB i = true := by
  -- Check one row at a time so that each kernel reduction can release its working memory.
  fin_cases i <;> decide +kernel

theorem result : OMA.R_Erdos64_erdos_64_R4_H1_R1_H2_R1.H1 :=
  complete certificateDB 138 137 (by decide) (by decide +kernel) (by decide +kernel) certAllChecked

end Erdos64Star

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H1_R1_H2_R1.H1 := Erdos64Star.result
