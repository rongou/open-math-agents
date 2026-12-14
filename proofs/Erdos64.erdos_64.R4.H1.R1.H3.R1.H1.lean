import OMAReductions.R_Erdos64_erdos_64_R4_H1_R1_H3_R1

/-!
# Small orders for cubic graphs in Erdős problem 64

The reduction cites a nauty enumeration for the small-order bound. Here the enumeration
is certified directly by Lean. We build a partial cubic graph by completing one vertex at a
time. An edge between two old vertices is discarded if a simple path of length three or
seven already joins them. Fresh neighbors can be assigned consecutive labels. Each row of
the certificate gives a partial graph and, for each legal continuation, supplies a relabeling
of another partial graph into that continuation. The indices increase along the transitions.
The empty graph on one introduced vertex is the initial row.
-/


open SimpleGraph Finset

namespace SmallCubic

abbrev Rows := Array (List ℕ)

def nbr (g : Rows) (v : ℕ) : List ℕ := g[v]?.getD []

def addEdge (g : Rows) (v u : ℕ) : Rows :=
  (g.modify v (u :: ·)).modify u (v :: ·)

def path (g : Rows) (targetNeighbors : List ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | 1, v, _ => targetNeighbors.contains v
  | k + 2, v, seen => (nbr g v).any fun u =>
      !(seen.contains u) && path g targetNeighbors (k + 1) u (u :: seen)

def goodEdge (g : Rows) (v u : ℕ) : Bool :=
  let targets := nbr g u
  !(path g targets 3 v [v, u]) && !(path g targets 7 v [v, u])

abbrev State := ℕ × Rows

def attach (v : ℕ) : ℕ → ℕ → List ℕ → Rows → List State
  | 0, d, _, g => [(d, g)]
  | k + 1, d, old, g =>
      (if d < 20 then attach v k (d + 1) [] (addEdge g v d) else []) ++
      old.flatMap (fun u =>
        if (nbr g u).length < 3 ∧ u ∉ nbr g v ∧ goodEdge g v u then
          attach v k d (old.filter fun x => decide (u < x)) (addEdge g v u)
        else [])

def advance (v : ℕ) (s : State) : List State :=
  if s.1 ≤ v then [s]
  else attach v (3 - (nbr s.2 v).length) s.1
    (List.range' (v + 1) (s.1 - (v + 1))) s.2

/-- The recorded edges embed into the proposed graph under the current labels. -/
structure Valid {V : Type} (G : SimpleGraph V) (d : ℕ) (g : Rows) (label : ℕ → V) : Prop where
  size : g.size = 20
  bound : d ≤ 20
  inj : ∀ i < d, ∀ j < d, label i = label j → i = j
  nodup : ∀ i, (nbr g i).Nodup
  symm : ∀ i j, j ∈ nbr g i ↔ i ∈ nbr g j
  edge : ∀ {i j}, j ∈ nbr g i → i < d ∧ j < d ∧ G.Adj (label i) (label j)

theorem nbr_addEdge {g : Rows} (hs : g.size = 20) {v u : ℕ}
    (hv : v < 20) (hu : u < 20) (hne : v ≠ u) (i : ℕ) :
    nbr (addEdge g v u) i =
      if i = v then u :: nbr g i else if i = u then v :: nbr g i else nbr g i := by
  have hv' : v < g.size := by omega
  have hu' : u < g.size := by omega
  by_cases h1 : i = v
  · subst i
    simp [nbr, addEdge, Array.getElem?_modify, hne.symm, Array.getElem?_eq_getElem hv']
  by_cases h2 : i = u
  · subst i
    simp [nbr, addEdge, Array.getElem?_modify, h1, hne, Array.getElem?_eq_getElem hu']
  · simp [nbr, addEdge, Array.getElem?_modify, h1, Ne.symm h1, h2, Ne.symm h2]

theorem Valid.insertEdge {V : Type} {G : SimpleGraph V} {d : ℕ} {g : Rows} {label : ℕ → V}
    (s : Valid G d g label) {v u : ℕ} (hv : v < d) (hu : u < d)
    (ha : G.Adj (label v) (label u)) (hf : u ∉ nbr g v) : Valid G d (addEdge g v u) label := by
  have hne : v ≠ u := fun h => ha.ne (congrArg label h)
  have hfu : v ∉ nbr g u := fun h => hf ((s.symm v u).mpr h)
  have hr := nbr_addEdge s.size (show v < 20 by have := s.bound; omega)
    (show u < 20 by have := s.bound; omega) hne
  have hm (i j : ℕ) : j ∈ nbr (addEdge g v u) i ↔
      (i = v ∧ j = u) ∨ (i = u ∧ j = v) ∨ j ∈ nbr g i := by
    by_cases ei : i = v
    · subst i
      simp [hr, hne, eq_comm]
    by_cases ej : i = u
    · subst i
      simp [hr, hne.symm, eq_comm]
    · simp [hr, ei, ej]
  refine ⟨by simpa [addEdge] using s.size, s.bound, s.inj, ?_, ?_, ?_⟩
  · intro i
    rw [hr]
    split_ifs with h1 h2
    · subst i
      exact List.nodup_cons.mpr ⟨hf, s.nodup v⟩
    · subst i
      exact List.nodup_cons.mpr ⟨hfu, s.nodup u⟩
    · exact s.nodup i
  · intro i j
    rw [hm, hm, s.symm i j]
    tauto
  · intro i j he
    rcases (hm i j).mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | he
    · exact ⟨hv, hu, ha⟩
    · exact ⟨hu, hv, ha.symm⟩
    · exact s.edge he

def newLabel {V : Type} (label : ℕ → V) (d : ℕ) (w : V) (i : ℕ) : V :=
  if i = d then w else label i

theorem Valid.extend {V : Type} {G : SimpleGraph V} {d : ℕ} {g : Rows} {label : ℕ → V}
    (s : Valid G d g label) (hd : d < 20) (w : V) (hw : ∀ i < d, label i ≠ w) :
    Valid G (d + 1) g (newLabel label d w) := by
  refine ⟨s.size, by omega, ?_, s.nodup, s.symm, ?_⟩
  · intro i hi j hj hij
    unfold newLabel at hij
    split_ifs at hij with ei ej ej
    · omega
    · exact ((hw j (by omega)) hij.symm).elim
    · exact ((hw i (by omega)) hij).elim
    · exact s.inj i (by omega) j (by omega) hij
  · intro i j hm
    obtain ⟨hi, hj, ha⟩ := s.edge hm
    refine ⟨by omega, by omega, ?_⟩
    simpa [newLabel, hi.ne, hj.ne] using ha

theorem Valid.underCap {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ} {g : Rows}
    {label : ℕ → V} (s : Valid G d g label) (hcard : Fintype.card V ≤ 20)
    (w : V) (hw : ∀ i < d, label i ≠ w) : d < 20 := by
  have injective : Function.Injective (fun i : Fin (d+1) => newLabel label d w i.val) := by
    intro i j hij
    apply Fin.ext
    simp only [newLabel] at hij
    have hi := i.isLt
    have hj := j.isLt
    split_ifs at hij with ei ej ej
    · omega
    · exact ((hw j (by omega)) hij.symm).elim
    · exact ((hw i (by omega)) hij).elim
    · exact s.inj i (by omega) j (by omega) hij
  have h := Fintype.card_le_of_injective _ injective
  rw [Fintype.card_fin] at h
  omega

section NeighborCount

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {g : Rows} {label : ℕ → V}

private noncomputable def knownNeighbors (g : Rows) (label : ℕ → V) (i : ℕ) : Finset V :=
  open Classical in (nbr g i).toFinset.image label

omit [Fintype V] in theorem mem_knownNeighbors {i : ℕ} {w : V} :
    w ∈ knownNeighbors g label i ↔ ∃ j ∈ nbr g i, label j = w := by
  classical
  simp only [knownNeighbors, Finset.mem_image, List.mem_toFinset]

theorem Valid.neighbors_subset (s : Valid G d g label) (i : ℕ) :
    knownNeighbors g label i ⊆ G.neighborFinset (label i) := by
  intro w hw
  obtain ⟨j, hj, rfl⟩ := mem_knownNeighbors.mp hw
  exact (G.mem_neighborFinset _ _).mpr (s.edge hj).2.2

omit [Fintype V] [DecidableRel G.Adj] in theorem Valid.neighbors_card
    (s : Valid G d g label) (i : ℕ) :
    (knownNeighbors g label i).card = (nbr g i).length := by
  classical
  unfold knownNeighbors
  rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup (s.nodup i)]
  intro a ha b hb h
  exact s.inj a (s.edge (List.mem_toFinset.mp ha)).2.1 b
    (s.edge (List.mem_toFinset.mp hb)).2.1 h

theorem Valid.degree_bound (s : Valid G d g label) (cubic : ∀ w, G.degree w = 3) (i : ℕ) :
    (nbr g i).length ≤ 3 := by
  have h := Finset.card_le_card (s.neighbors_subset i)
  rwa [s.neighbors_card, G.card_neighborFinset_eq_degree, cubic] at h

theorem Valid.missing (s : Valid G d g label) (cubic : ∀ w, G.degree w = 3) {i : ℕ}
    (h : (nbr g i).length < 3) : ∃ w, G.Adj (label i) w ∧ ∀ j ∈ nbr g i, label j ≠ w := by
  have hlt : (knownNeighbors g label i).card < (G.neighborFinset (label i)).card := by
    rwa [s.neighbors_card, G.card_neighborFinset_eq_degree, cubic]
  obtain ⟨w, hw, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨w, (G.mem_neighborFinset _ _).mp hw, fun j hj he => hn (mem_knownNeighbors.mpr ⟨j, hj, he⟩)⟩

theorem Valid.degree_lt_of_missing (s : Valid G d g label) (cubic : ∀ w, G.degree w = 3)
    {i : ℕ} {w : V} (ha : G.Adj (label i) w) (hf : ∀ j ∈ nbr g i, label j ≠ w) :
    (nbr g i).length < 3 := by
  have hne : knownNeighbors g label i ≠ G.neighborFinset (label i) := by
    intro eq
    have hm := (G.mem_neighborFinset _ _).mpr ha
    rw [← eq] at hm
    obtain ⟨j, hj, he⟩ := mem_knownNeighbors.mp hm
    exact hf j hj he
  have h := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨s.neighbors_subset i, hne⟩)
  rwa [s.neighbors_card, G.card_neighborFinset_eq_degree, cubic] at h

end NeighborCount

theorem path_data {V : Type} {G : SimpleGraph V} {d : ℕ} {g : Rows} {label : ℕ → V}
    (s : Valid G d g label) {dst : ℕ} (hd : dst < d) (fuel v : ℕ) (seen : List ℕ)
    (hv : v < d) (hne : v ≠ dst) (hs : v ∈ seen) (ht : dst ∈ seen)
    (h : path g (nbr g dst) fuel v seen = true) :
    ∃ xs : List ℕ, xs.length = fuel + 1 ∧ xs.head? = some v ∧ xs.getLast? = some dst ∧
      xs.Nodup ∧ xs.IsChain (fun a b => b ∈ nbr g a) ∧
      (∀ x ∈ xs, x < d) ∧ (∀ x ∈ xs, x ∈ seen → x = v ∨ x = dst) := by
  induction fuel generalizing v seen with
  | zero => simp [path] at h
  | succ fuel ih =>
    cases fuel with
    | zero =>
      have he : dst ∈ nbr g v := (s.symm v dst).mpr (by simpa [path] using h)
      exact ⟨[v, dst], rfl, rfl, rfl, by simp [hne], by simpa [List.isChain_cons_cons],
        by simp [hv, hd], by simp⟩
    | succ fuel =>
      rw [path] at h
      obtain ⟨u, hu, hsplit⟩ := List.any_eq_true.mp h
      have hun : u ∉ seen := by simpa using (Bool.and_eq_true_iff.mp hsplit).1
      have huv : u ≠ v := fun e => hun (e ▸ hs)
      have hud : u ≠ dst := fun e => hun (e ▸ ht)
      obtain ⟨xs, hlen, hhead, hlast, nodup, hchain, hbound, hseen⟩ :=
        ih u (u :: seen) (s.edge hu).2.1 hud (by simp) (by simp [ht])
          (Bool.and_eq_true_iff.mp hsplit).2
      refine ⟨v :: xs, by simp [hlen, Nat.add_assoc], rfl, ?_, ?_, ?_, ?_, ?_⟩
      · cases xs with
        | nil => simp at hlast
        | cons a tail => exact hlast
      · apply List.nodup_cons.mpr
        refine ⟨?_, nodup⟩
        intro hm
        rcases hseen v hm (by simp [hs]) with h | h
        · exact huv h.symm
        · exact hne h
      · apply hchain.cons
        intro z hz
        have he : u = z := by simpa [hhead] using hz
        simpa only [he] using hu
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | he
        · exact hv
        · exact hbound x he
      · intro x hx hxseen
        rcases List.mem_cons.mp hx with rfl | he
        · exact Or.inl rfl
        rcases hseen x he (by simp [hxseen]) with rfl | hd
        · exact (hun hxseen).elim
        · exact Or.inr hd

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/247550
private theorem copy_of_cycle_list {V : Type} {G : SimpleGraph V} (L : List V)
    (hsize : 3 ≤ L.length) (hnodup : L.Nodup) (hchain : L.IsChain G.Adj)
    (hclose : ∀ x ∈ L.getLast?, ∀ y ∈ L.head?, G.Adj x y) : cycleGraph L.length ⊑ G := by
  have ordered {i j : Fin L.length} (hij : i.val < j.val)
      (hadj : (cycleGraph L.length).Adj i j) : G.Adj (L.get i) (L.get j) := by
    rcases cycleGraph_adj'.mp hadj with hwrap | hsucc
    · rw [Fin.coe_sub_iff_lt.mpr hij] at hwrap
      have hj : L.length - 1 = j.val := by have := j.isLt; omega
      have hi : i.val = 0 := by have := j.isLt; omega
      have hl : L.get j ∈ L.getLast? := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        simp [List.get_eq_getElem, hj]
      have hh : L.get i ∈ L.head? := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        simp [List.get_eq_getElem, hi]
      exact (hclose _ hl _ hh).symm
    · rw [Fin.sub_val_of_le hij.le] at hsucc
      have hj : i.val + 1 < L.length := by have := j.isLt; omega
      have ej : j = ⟨i.val + 1, hj⟩ := by
        apply Fin.ext
        change j.val = i.val + 1
        omega
      rw [ej]
      exact (List.isChain_iff_getElem.mp hchain) i.val hj
  refine ⟨⟨⟨L.get, ?_⟩, List.nodup_iff_injective_get.mp hnodup⟩⟩
  intro i j hadj
  rcases lt_or_gt_of_ne (fun h => hadj.ne (Fin.ext h)) with hij | hji
  · exact ordered hij hadj
  · exact (ordered hji hadj.symm).symm

theorem Valid.good_edge {V : Type} {G : SimpleGraph V} {d : ℕ} {g : Rows} {label : ℕ → V}
    (s : Valid G d g label) {v u : ℕ} (hv : v < d) (hu : u < d)
    (ha : G.Adj (label v) (label u)) (h4 : ¬ cycleGraph 4 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) : goodEdge g v u = true := by
  have hne : v ≠ u := fun e => ha.ne (congrArg label e)
  have no_path (k : ℕ) (hsize : 3 ≤ k + 1) (hcyc : ¬ cycleGraph (k+1) ⊑ G) :
      path g (nbr g u) k v [v, u] = false := by
    apply Bool.eq_false_iff.mpr
    intro hp
    obtain ⟨xs, length, first, last, nodup, chain, bound, _⟩ :=
      path_data s hu k v [v, u] hv hne (by simp) (by simp) hp
    let ys := xs.map label
    have hlen : ys.length = k+1 := by simp [ys, length]
    have hnodup : ys.Nodup := nodup.map_on
      (fun a ha b hb h => s.inj a (bound a ha) b (bound b hb) h)
    have hchain : ys.IsChain G.Adj := by
      rw [show ys = xs.map label from rfl, List.isChain_map]
      exact chain.imp fun a b h => (s.edge h).2.2
    have hclose : ∀ a ∈ ys.getLast?, ∀ b ∈ ys.head?, G.Adj a b := by
      intro a ha' b hb'
      simp [ys, last] at ha'
      simp [ys, first] at hb'
      subst a b
      exact ha.symm
    apply hcyc
    exact Eq.mp (congrArg (fun n => cycleGraph n ⊑ G) hlen)
      (copy_of_cycle_list ys (hlen ▸ hsize) hnodup hchain hclose)
  simp [goodEdge, no_path 3 (by decide) h4, no_path 7 (by decide) h8]

section Completeness

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Valid.degree_lt_of_unlisted {d : ℕ} {g : Rows} {label : ℕ → V}
    (s : Valid G d g label) (cubic : ∀ w, G.degree w = 3) {v u : ℕ} (hv : v < d)
    (ha : G.Adj (label v) (label u)) (hf : u ∉ nbr g v) : (nbr g u).length < 3 := by
  apply s.degree_lt_of_missing cubic ha.symm
  intro j hj he
  have : j = v := s.inj j (s.edge hj).2.1 v hv he
  subst j
  exact hf ((s.symm v u).mpr hj)

theorem attach_complete (hcard : Fintype.card V ≤ 20) (cubic : ∀ w, G.degree w = 3)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h8 : ¬ cycleGraph 8 ⊑ G) (v k : ℕ)
    (d : ℕ) (g : Rows) (label : ℕ → V) (old : List ℕ)
    (s : Valid G d g label) (hv : v < d) (hneed : (nbr g v).length + k = 3)
    (before : ∀ i < v, (nbr g i).length = 3)
    (oldBound : ∀ u ∈ old, v < u ∧ u < d)
    (covers : ∀ u < d, G.Adj (label v) (label u) → u ∉ nbr g v → u ∈ old) :
    ∃ result ∈ attach v k d old g, ∃ new : ℕ → V,
      Valid G result.1 result.2 new ∧ v < result.1 ∧
        ∀ i < v + 1, (nbr result.2 i).length = 3 := by
  classical
  induction k generalizing d g label old with
  | zero =>
    refine ⟨(d, g), by simp [attach], label, s, hv, ?_⟩
    intro i hi
    by_cases e : i = v
    · subst i
      simpa using hneed
    · exact before i (by omega)
  | succ k ih =>
    let missing (u : ℕ) := u < d ∧ G.Adj (label v) (label u) ∧ u ∉ nbr g v
    by_cases hOld : ∃ u, missing u
    · let u := Nat.find hOld
      obtain ⟨hu, ha, hf⟩ := Nat.find_spec hOld
      have huold := covers u hu ha hf
      have hvu := (oldBound u huold).1
      have hc := s.degree_lt_of_unlisted cubic hv ha hf
      have hgood := s.good_edge hv hu ha h4 h8
      let gn := addEdge g v u
      have sn := s.insertEdge hv hu ha hf
      have rows := nbr_addEdge s.size (show v < 20 by have := s.bound; omega)
        (show u < 20 by have := s.bound; omega) (Nat.ne_of_lt hvu)
      have rowV : nbr gn v = u :: nbr g v := by simpa [gn] using rows v
      have hcount : (nbr gn v).length + k = 3 := by
        rw [rowV, List.length_cons]
        omega
      have hb (i : ℕ) (hi : i < v) : (nbr gn i).length = 3 := by
        simpa only [gn, rows, if_neg (by omega : i ≠ v), if_neg (by omega : i ≠ u)] using before i hi
      let rest := old.filter fun x => decide (u < x)
      have hrest (i : ℕ) (hi : i ∈ rest) : v < i ∧ i < d :=
        oldBound i (List.mem_filter.mp hi).1
      have hcovers (i : ℕ) (hi : i < d) (ha' : G.Adj (label v) (label i))
          (hf' : i ∉ nbr gn v) : i ∈ rest := by
        have hn : i ∉ nbr g v := by
          intro hm
          apply hf'
          rw [rowV]
          exact List.mem_cons_of_mem _ hm
        have hne : u ≠ i := by
          rintro rfl
          apply hf'
          simp [rowV]
        have hle : u ≤ i := Nat.find_min' hOld ⟨hi, ha', hn⟩
        simp only [rest, List.mem_filter, decide_eq_true_eq]
        exact ⟨covers i hi ha' hn, lt_of_le_of_ne hle hne⟩
      obtain ⟨result, hr, l, hl, hv', hw⟩ := ih d gn label rest sn hv hcount hb hrest hcovers
      refine ⟨result, List.mem_append_right _ ?_, l, hl, hv', hw⟩
      apply List.mem_flatMap.mpr
      refine ⟨u, huold, ?_⟩
      rw [if_pos (show (nbr g u).length < 3 ∧ u ∉ nbr g v ∧ goodEdge g v u from ⟨hc, hf, hgood⟩)]
      exact hr
    · obtain ⟨w, ha, hw⟩ := s.missing cubic (by omega : (nbr g v).length < 3)
      have fresh (i : ℕ) (hi : i < d) : label i ≠ w := by
        intro eq
        apply hOld
        exact ⟨i, hi, by simpa only [eq] using ha, fun hm => hw i hm eq⟩
      have hd := s.underCap hcard w fresh
      let l := newLabel label d w
      have ss := s.extend hd w fresh
      have ha' : G.Adj (l v) (l d) := by simpa [l, newLabel, hv.ne] using ha
      have hf : d ∉ nbr g v := fun hm => (Nat.lt_irrefl d) (s.edge hm).2.1
      let gn := addEdge g v d
      have sn := ss.insertEdge (by omega : v < d+1) (by omega : d < d+1) ha' hf
      have rows := nbr_addEdge s.size (show v < 20 by omega) hd hv.ne
      have rowV : nbr gn v = d :: nbr g v := by simpa [gn] using rows v
      have hcount : (nbr gn v).length + k = 3 := by
        rw [rowV, List.length_cons]
        omega
      have hb (i : ℕ) (hi : i < v) : (nbr gn i).length = 3 := by
        simpa only [gn, rows, if_neg (by omega : i ≠ v), if_neg (by omega : i ≠ d)] using before i hi
      have hz (i : ℕ) (hi : i < d+1) (hai : G.Adj (l v) (l i))
          (hfi : i ∉ nbr gn v) : i ∈ ([] : List ℕ) := by
        by_cases e : i = d
        · subst i
          exact (hfi (by simp [rowV])).elim
        · have hn : i ∉ nbr g v := by
            intro hm
            apply hfi
            rw [rowV]
            exact List.mem_cons_of_mem _ hm
          have ha' : G.Adj (label v) (label i) := by simpa [l, newLabel, hv.ne, e] using hai
          exact (hOld ⟨i, by omega, ha', hn⟩).elim
      obtain ⟨result, hr, l', hl, hv', hw'⟩ := ih (d+1) gn l [] sn (by omega) hcount
        hb (by simp) hz
      refine ⟨result, List.mem_append_left _ ?_, l', hl, hv', hw'⟩
      simpa [hd, l, gn] using hr

theorem advance_complete (hcard : Fintype.card V ≤ 20) (cubic : ∀ w, G.degree w = 3)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h8 : ¬ cycleGraph 8 ⊑ G) {v d : ℕ} {g : Rows}
    {label : ℕ → V} (s : Valid G d g label) (hv : v < d)
    (before : ∀ i < v, (nbr g i).length = 3) :
    ∃ result ∈ advance v (d, g), ∃ l : ℕ → V,
      Valid G result.1 result.2 l ∧ ∀ i < v + 1, (nbr result.2 i).length = 3 := by
  let old := List.range' (v + 1) (d - (v+1))
  have oldBound (u : ℕ) (hu : u ∈ old) : v < u ∧ u < d := by
    have hh := List.mem_range'_1.mp hu
    omega
  have covers (u : ℕ) (hu : u < d) (ha : G.Adj (label v) (label u))
      (hf : u ∉ nbr g v) : u ∈ old := by
    have hne : v ≠ u := fun hm => ha.ne (congrArg label hm)
    have hlt : v < u := by
      by_contra! hh
      have hle := s.degree_lt_of_unlisted cubic hv ha hf
      have := before u (by omega)
      omega
    apply List.mem_range'_1.mpr
    omega
  have needed : (nbr g v).length + (3 - (nbr g v).length) = 3 := by
    have := s.degree_bound cubic v
    omega
  obtain ⟨result, hr, l, hs, _, hb⟩ := attach_complete hcard cubic h4 h8 v _ d g label
    old s hv needed before oldBound covers
  exact ⟨result, by simpa [advance, Nat.not_le_of_gt hv, old] using hr, l, hs, hb⟩

end Completeness

def shapeOK (v : ℕ) (s : State) : Prop :=
  s.2.size = 20 ∧ s.1 ≤ 20 ∧
    (∀ i : Fin 20, (nbr s.2 i.val).Nodup ∧
      ∀ j ∈ nbr s.2 i.val, i.val < s.1 ∧ j < s.1 ∧ i.val ∈ nbr s.2 j) ∧
    (∀ i : Fin v, (nbr s.2 i.val).length = 3)

instance (v : ℕ) (s : State) : Decidable (shapeOK v s) := by
  unfold shapeOK
  infer_instance

def relabelOK (old new : State) (perm : List ℕ) : Prop :=
  let index := fun i : ℕ => perm.getD i 0
  ((List.range new.1).map index).Nodup ∧
    ∀ i ∈ List.range new.1, index i < old.1 ∧
      ∀ j ∈ nbr new.2 i, index j ∈ nbr old.2 (index i)

instance (old new : State) (perm : List ℕ) : Decidable (relabelOK old new perm) := by
  unfold relabelOK
  infer_instance

theorem Valid.relabel {V : Type} {G : SimpleGraph V} {old : State} {label : ℕ → V}
    (h : Valid G old.1 old.2 label) (new : State) (perm : List ℕ)
    {v : ℕ} (shape : shapeOK v new) (ok : relabelOK old new perm) :
    Valid G new.1 new.2 (fun i => label (perm.getD i 0)) := by
  obtain ⟨hs, hd, local_shape, _⟩ := shape
  obtain ⟨hp, hperm⟩ := ok
  have lookup (i : ℕ) (hi : 20 ≤ i) : nbr new.2 i = [] := by
    have hn : new.2[i]? = none := Array.getElem?_eq_none (by omega)
    simp [nbr, hn]
  have rows (i j : ℕ) (m : j ∈ nbr new.2 i) : i < new.1 ∧ j < new.1 ∧ i ∈ nbr new.2 j := by
    have hi : i < 20 := by
      by_contra! ht
      simp [lookup i ht] at m
    exact (local_shape ⟨i, hi⟩).2 j m
  refine ⟨hs, hd, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj he
    have hi' := List.mem_range.mpr hi
    have hj' := List.mem_range.mpr hj
    apply List.inj_on_of_nodup_map hp hi' hj'
    exact h.inj _ (hperm i hi').1 _ (hperm j hj').1 he
  · intro i
    by_cases hi : i < 20
    · exact (local_shape ⟨i, hi⟩).1
    · simp [lookup i (by omega)]
  · exact fun i j => ⟨fun hij => (rows i j hij).2.2, fun hji => (rows j i hji).2.2⟩
  · intro i j hij
    obtain ⟨hi, hj, _⟩ := rows i j hij
    exact ⟨hi, hj, (h.edge ((hperm i (List.mem_range.mpr hi)).2 j hij)).2.2⟩


private abbrev Link := ℕ × List ℕ
private abbrev Entry := ℕ × State × List Link
private abbrev Certificate := Array (Array Entry)

private def entry (c : Certificate) (i : ℕ) : Entry :=
  let block := (getElem? c (i / 16)).getD #[]
  (getElem? block (i % 16)).getD (0, (0, #[]), [])

/-- Match each actual continuation with a certified successor and its relabeling. -/
private def covers (c : Certificate) (count i : ℕ) : List State → List Link → Prop
  | [], [] => True
  | s :: states, (j, perm) :: links =>
      (i < j ∧ j < count ∧ relabelOK s (entry c j).2.1 perm) ∧ covers c count i states links
  | _, _ => False

private instance coversDecidable (c : Certificate) (count i : ℕ) (states : List State) (links : List Link) :
    Decidable (covers c count i states links) :=
  match states, links with
  | [], [] => isTrue True.intro
  | s :: states, (j, perm) :: links =>
      letI := coversDecidable c count i states links
      inferInstanceAs (Decidable ((i < j ∧ j < count ∧ relabelOK s (entry c j).2.1 perm) ∧
        covers c count i states links))
  | [], _ :: _ | _ :: _, [] => isFalse id

private theorem covered {c : Certificate} {count i : ℕ} {states : List State} {links : List Link}
    (ok : covers c count i states links) {s : State} (hs : s ∈ states) :
    ∃ j perm, i < j ∧ j < count ∧ relabelOK s (entry c j).2.1 perm := by
  induction states generalizing links with
  | nil => simp at hs
  | cons a states ih =>
    cases links with
    | nil => exact False.elim ok
    | cons link links =>
      obtain ⟨j, perm⟩ := link
      rw [covers] at ok
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨j, perm, ok.1⟩
      · exact ih ok.2 hs'

private def entryOK (c : Certificate) (count i : ℕ) : Prop :=
  let e := entry c i
  shapeOK e.1 e.2.1 ∧ e.1 < e.2.1.1 ∧ covers c count i (advance e.1 e.2.1) e.2.2

private instance (c : Certificate) (count i : ℕ) : Decidable (entryOK c count i) := by
  unfold entryOK
  infer_instance

private def checkEntries (c : Certificate) (count start length : ℕ) : Bool :=
  (List.range' start length).all fun i => decide (entryOK c count i)

private theorem checkEntries_append {c : Certificate} {count start a b : ℕ}
    (ha : checkEntries c count start a = true) (hb : checkEntries c count (start + a) b = true) :
    checkEntries c count start (a + b) = true := by
  unfold checkEntries at *
  rw [← List.range'_append_1, List.all_append, ha, hb]
  rfl

private theorem certificate_sound {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (c : Certificate) (count : ℕ) (hcheck : checkEntries c count 0 count = true)
    (hcubic : ∀ x, G.degree x = 3) (h4 : ¬ cycleGraph 4 ⊑ G) (h8 : ¬ cycleGraph 8 ⊑ G)
    (hcard : Fintype.card V ≤ 20) :
    ∀ i < count, ∀ label : ℕ → V, ¬ Valid G (entry c i).2.1.1 (entry c i).2.1.2 label := by
  have verified (i : ℕ) (hi : i < count) : entryOK c count i := by
    refine of_decide_eq_true (List.all_eq_true.mp hcheck i ?_)
    exact List.mem_range'.mpr ⟨i, hi, by simp⟩
  have exclude (n : ℕ) : ∀ i, count - i = n → i < count →
      ∀ label : ℕ → V, ¬ Valid G (entry c i).2.1.1 (entry c i).2.1.2 label := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hin hi label hvalid
      let v := (entry c i).1
      let s := (entry c i).2.1
      obtain ⟨shape, hv, ahead⟩ : shapeOK v s ∧ v < s.1 ∧
          covers c count i (advance v s) (entry c i).2.2 := by
        simpa only [entryOK] using verified i hi
      have full (j : ℕ) (hj : j < v) : (nbr s.2 j).length = 3 := shape.2.2.2 ⟨j, hj⟩
      obtain ⟨child, hs, nextLabel, hv', _⟩ := advance_complete hcard hcubic h4 h8 hvalid hv full
      have hs' : child ∈ advance v s := by simpa using hs
      obtain ⟨j, perm, hij, hj, ok⟩ := covered ahead hs'
      have nextShape : shapeOK (entry c j).1 (entry c j).2.1 := by
        have verifiedNext := verified j hj
        change shapeOK (entry c j).1 (entry c j).2.1 ∧ _ at verifiedNext
        exact verifiedNext.1
      exact ih (count - j) (by omega) j rfl hj _ (hv'.relabel _ perm nextShape ok)
  exact fun i hi => exclude (count - i) i rfl hi

private def entries00 : Array Entry := #[
  (0, (1, #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]), [(1, [0, 1, 2, 3])]),
  (1, (4, #[[1, 2, 3], [0], [0], [0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]), [(2, [0, 1, 2, 3, 4, 5]), (3, [0, 1, 2, 3, 4]), (3, [0, 1, 3, 2, 4])]),
  (2, (6, #[[1, 2, 3], [0, 4, 5], [0], [0], [1], [1], [], [], [], [], [], [], [], [], [], [], [], [], [], []]), [(5, [0, 1, 2, 3, 4, 5, 6, 7]), (6, [0, 1, 2, 3, 4, 5, 6])]),
  (2, (5, #[[1, 2, 3], [0, 2, 4], [0, 1], [0], [1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]), [(4, [0, 1, 2, 3, 4, 5])]),
  (3, (6, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0], [1], [2], [], [], [], [], [], [], [], [], [], [], [], [], [], []]), [(7, [0, 1, 2, 3, 4, 5, 6, 7])]),
  (3, (8, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0], [1], [1], [2], [2], [], [], [], [], [], [], [], [], [], [], [], []]), [(8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])]),
  (3, (7, #[[1, 2, 3], [0, 4, 5], [0, 3, 6], [0, 2], [1], [1], [2], [], [], [], [], [], [], [], [], [], [], [], [], []]), [(7, [0, 2, 3, 1, 6, 7, 4, 5])]),
  (4, (8, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1], [2], [3], [3], [], [], [], [], [], [], [], [], [], [], [], []]), [(9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]), (10, [0, 1, 2, 3, 4, 5, 6, 7, 8]), (10, [0, 1, 2, 3, 4, 5, 7, 6, 8])]),
  (4, (10, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1], [1], [2], [2], [3], [3], [], [], [], [], [], [], [], [], [], []]), [(11, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (12, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]), (13, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]), (13, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9]), (13, [0, 1, 3, 2, 4, 5, 8, 9, 6, 7]), (13, [0, 1, 3, 2, 4, 5, 9, 8, 6, 7]), (14, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]), (15, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]), (15, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8]), (14, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]), (15, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9]), (15, [0, 1, 2, 3, 4, 5, 7, 6, 9, 8]), (14, [0, 1, 3, 2, 4, 5, 8, 9, 6, 7, 10]), (14, [0, 1, 3, 2, 4, 5, 9, 8, 6, 7, 10])]),
  (5, (10, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 8, 9], [2], [3], [3], [4], [4], [], [], [], [], [], [], [], [], [], []]), [(16, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (17, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]), (17, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]), (17, [1, 0, 2, 4, 3, 5, 9, 8, 6, 7, 10]), (17, [1, 0, 2, 4, 3, 5, 8, 9, 6, 7, 10])]),
  (5, (9, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 6, 8], [2], [3, 4], [3], [4], [], [], [], [], [], [], [], [], [], [], []]), [(17, [0, 2, 1, 3, 5, 4, 7, 6, 9, 10, 8]), (18, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])]),
  (5, (12, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 10, 11], [1], [2], [2], [3], [3], [4], [4], [], [], [], [], [], [], [], []]), [(22, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]), (23, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]), (24, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (24, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (23, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 12]), (24, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (24, [0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (23, [0, 1, 3, 2, 4, 5, 8, 9, 6, 7, 10, 11, 12]), (23, [0, 1, 3, 2, 4, 5, 9, 8, 6, 7, 10, 11, 12])]),
  (5, (11, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 5, 10], [1, 4], [2], [2], [3], [3], [4], [], [], [], [], [], [], [], [], []]), [(19, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (20, [0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9]), (20, [0, 1, 2, 3, 4, 5, 10, 7, 6, 8, 9]), (20, [0, 1, 3, 2, 4, 5, 10, 8, 9, 6, 7]), (20, [0, 1, 3, 2, 4, 5, 10, 9, 8, 6, 7])]),
  (5, (10, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 5, 6], [1, 4], [2, 4], [2], [3], [3], [], [], [], [], [], [], [], [], [], []]), [(20, [0, 1, 2, 3, 5, 4, 10, 6, 7, 8, 9]), (21, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])]),
  (5, (11, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 6, 10], [1], [2, 4], [2], [3], [3], [4], [], [], [], [], [], [], [], [], []]), [(23, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 12, 10]), (24, [1, 0, 4, 5, 3, 2, 6, 10, 7, 11, 8, 9])]),
  (5, (10, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 6, 8], [1], [2, 4], [2], [3, 4], [3], [], [], [], [], [], [], [], [], [], []]), [(24, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11])])]

private def entries01 : Array Entry := #[
  (6, (12, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 8, 9], [2, 10, 11], [3], [3], [4], [4], [5], [5], [], [], [], [], [], [], [], []]), [(26, [0, 1, 2, 3, 4, 5, 6, 12, 7, 8, 9, 10, 11, 13]), (27, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]), (28, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]), (28, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11, 12]), (28, [0, 2, 1, 3, 5, 4, 6, 10, 7, 11, 8, 9, 12]), (28, [0, 2, 1, 3, 5, 4, 6, 11, 7, 10, 8, 9, 12])]),
  (6, (11, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 8, 9], [2, 7, 10], [3], [3, 5], [4], [4], [5], [], [], [], [], [], [], [], [], []]), [(29, [0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11, 12]), (30, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (31, [0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11])]),
  (7, (10, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 6, 8], [2, 6, 9], [3, 4, 5], [3], [4], [5], [], [], [], [], [], [], [], [], [], []]), [(32, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]),
  (6, (12, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 5, 10], [1, 4, 11], [2], [2], [3], [3], [4], [5], [], [], [], [], [], [], [], []]), [(33, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]), (34, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]), (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (35, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (36, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]), (36, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11, 12]), (37, [0, 1, 2, 3, 4, 5, 6, 12, 7, 8, 9, 10, 11]), (38, [0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (37, [0, 1, 2, 3, 5, 4, 6, 12, 7, 8, 9, 11, 10])]),
  (6, (11, #[[1, 2, 3], [0, 4, 5], [0, 7, 8], [0, 9, 10], [1, 5, 6], [1, 4, 7], [4], [2, 5], [2], [3], [3], [], [], [], [], [], [], [], [], []]), [(39, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]), (40, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11])]),
  (6, (10, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 5, 6], [1, 4, 7], [2, 4], [2, 5], [3], [3], [], [], [], [], [], [], [], [], [], []]), [(25, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]),
  (6, (14, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 10, 11], [1, 12, 13], [2], [2], [3], [3], [4], [4], [5], [5], [], [], [], [], [], []]), [(46, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]), (47, [0, 1, 2, 3, 4, 5, 6, 14, 7, 8, 9, 10, 11, 12, 13]), (48, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]), (48, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13]), (49, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]), (49, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13]), (49, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 12, 13, 10, 11]), (49, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 13, 12, 10, 11]), (50, [0, 1, 2, 3, 4, 5, 6, 14, 7, 8, 9, 10, 11, 12, 13]), (51, [0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11, 12, 13]), (51, [0, 1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10, 12, 13]), (51, [0, 1, 2, 3, 5, 4, 6, 12, 7, 8, 9, 13, 10, 11]), (51, [0, 1, 2, 3, 5, 4, 6, 13, 7, 8, 9, 12, 10, 11]), (50, [0, 1, 2, 3, 4, 5, 6, 14, 7, 9, 8, 10, 11, 12, 13]), (51, [0, 1, 2, 3, 4, 5, 6, 10, 7, 9, 8, 11, 12, 13]), (51, [0, 1, 2, 3, 4, 5, 6, 11, 7, 9, 8, 10, 12, 13]), (51, [0, 1, 2, 3, 5, 4, 6, 12, 7, 9, 8, 13, 10, 11]), (51, [0, 1, 2, 3, 5, 4, 6, 13, 7, 9, 8, 12, 10, 11]), (52, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), (53, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]), (53, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12]), (52, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14]), (53, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13]), (53, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 13, 12]), (52, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 12, 13, 10, 11, 14]), (52, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 13, 12, 10, 11, 14])]),
  (6, (13, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 10, 11], [1, 6, 12], [2, 5], [2], [3], [3], [4], [4], [5], [], [], [], [], [], [], []]), [(41, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]), (42, [0, 1, 2, 3, 4, 5, 6, 12, 7, 8, 9, 10, 11]), (43, [0, 1, 2, 3, 4, 5, 6, 12, 7, 8, 9, 10, 11]), (43, [0, 1, 2, 3, 4, 5, 6, 12, 7, 9, 8, 10, 11]), (43, [1, 0, 5, 4, 3, 2, 6, 7, 12, 10, 11, 8, 9]), (43, [1, 0, 5, 4, 3, 2, 6, 7, 12, 11, 10, 8, 9]), (42, [1, 0, 5, 4, 3, 2, 6, 7, 12, 10, 11, 8, 9])]),
  (6, (12, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 10, 11], [1, 6, 8], [2, 5], [2], [3, 5], [3], [4], [4], [], [], [], [], [], [], [], []]), [(44, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]), (45, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (32, [5, 6, 8, 1, 2, 3, 0, 4, 7, 9, 10, 11])]),
  (7, (11, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 5, 6], [1, 4, 7], [2, 4, 10], [2, 5], [3], [3], [6], [], [], [], [], [], [], [], [], []]), [(32, [1, 4, 5, 0, 6, 7, 2, 3, 10, 11, 8, 9])]),
  (7, (14, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 8], [1, 9, 10], [2, 11, 12], [3, 7, 13], [6], [3], [4], [4], [5], [5], [6], [], [], [], [], [], []]), [(67, [0, 1, 2, 3, 4, 5, 6, 7, 13, 8, 9, 10, 11, 12, 14, 15]), (68, [0, 1, 2, 3, 4, 5, 6, 7, 13, 8, 9, 10, 11, 12, 14])]),
  (7, (13, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 8, 9], [2, 10, 11], [3, 7, 12], [3, 6], [4], [4], [5], [5], [6], [], [], [], [], [], [], []]), [(54, [0, 1, 2, 3, 4, 5, 6, 7, 12, 8, 9, 10, 11, 13])]),
  (7, (13, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 8], [1, 7, 9], [2, 10, 11], [3, 7, 12], [4, 6], [3], [4], [5], [5], [6], [], [], [], [], [], [], []]), [(55, [0, 1, 2, 3, 4, 5, 6, 7, 12, 8, 9, 10, 11, 13])]),
  (7, (13, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 8], [1, 9, 10], [2, 7, 8], [3, 11, 12], [5], [3, 5], [4], [4], [6], [6], [], [], [], [], [], [], []]), [(69, [0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10, 12, 13, 14]), (70, [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 9, 10, 11, 12])]),
  (8, (12, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 9, 10], [2, 7, 8], [3, 7, 11], [3, 5, 6], [5], [4], [4], [6], [], [], [], [], [], [], [], []]), [(70, [2, 1, 0, 5, 4, 3, 8, 6, 7, 11, 9, 10, 12, 13])]),
  (7, (12, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 8], [1, 9, 10], [2, 7, 8], [3, 7, 11], [5, 6], [3, 5], [4], [4], [6], [], [], [], [], [], [], [], []]), [(56, [0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10, 12])])]

private def entries02 : Array Entry := #[
  (8, (12, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 6, 8], [2, 6, 9], [3, 4, 5], [3, 10, 11], [4], [5], [7], [7], [], [], [], [], [], [], [], []]), [(71, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])]),
  (7, (14, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 5, 10], [1, 4, 11], [2, 12, 13], [2], [3], [3], [4], [5], [6], [6], [], [], [], [], [], []]), [(72, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11, 12, 13, 14, 15]), (73, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11, 12, 13, 14]), (73, [0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8, 11, 12, 13, 14]), (74, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11, 12, 13, 14]), (75, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11, 12, 13]), (74, [0, 1, 2, 3, 5, 4, 6, 7, 11, 8, 9, 10, 12, 13, 14])]),
  (7, (13, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 5, 10], [1, 4, 11], [2, 7, 12], [2, 6], [3], [3], [4], [5], [6], [], [], [], [], [], [], []]), [(57, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11, 12, 13]), (58, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]), (58, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12])]),
  (7, (12, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 5, 10], [1, 4, 11], [2, 7, 8], [2, 6], [3, 6], [3], [4], [5], [], [], [], [], [], [], [], []]), [(58, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 12]), (59, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]),
  (7, (13, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 7, 9], [1, 5, 10], [1, 4, 11], [2, 7, 12], [3, 6], [2], [3], [4], [5], [6], [], [], [], [], [], [], []]), [(60, [0, 1, 2, 3, 5, 4, 6, 7, 12, 8, 9, 11, 10, 13]), (61, [0, 1, 2, 3, 5, 4, 6, 7, 12, 8, 9, 11, 10]), (62, [0, 1, 2, 3, 5, 4, 6, 7, 12, 8, 9, 11, 10])]),
  (7, (13, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 9, 10], [1, 5, 11], [1, 4, 12], [2, 7, 11], [6], [2], [3], [3], [4, 6], [5], [], [], [], [], [], [], []]), [(76, [0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10, 12, 13, 14])]),
  (7, (12, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 9, 10], [1, 5, 7], [1, 4, 11], [2, 7, 11], [4, 6], [2], [3], [3], [5, 6], [], [], [], [], [], [], [], []]), [(63, [0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10, 12])]),
  (7, (13, #[[1, 2, 3], [0, 4, 5], [0, 7, 8], [0, 9, 10], [1, 5, 6], [1, 4, 8], [4, 11, 12], [2], [2, 5], [3], [3], [6], [6], [], [], [], [], [], [], []]), [(77, [0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10, 12, 13, 14]), (70, [1, 4, 5, 0, 6, 8, 3, 7, 2, 13, 11, 12, 9, 10])]),
  (7, (12, #[[1, 2, 3], [0, 4, 5], [0, 7, 8], [0, 9, 10], [1, 5, 6], [1, 4, 8], [4, 7, 11], [2, 6], [2, 5], [3], [3], [6], [], [], [], [], [], [], [], []]), [(64, [0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10, 12])]),
  (7, (14, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 10, 11], [1, 6, 12], [2, 5, 13], [2], [3], [3], [4], [4], [5], [6], [], [], [], [], [], []]), [(78, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11, 12, 13, 14, 15]), (79, [0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10, 12, 13, 14]), (80, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11, 12, 13]), (79, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11, 12, 13, 14]), (80, [0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10, 12, 13]), (81, [0, 1, 2, 3, 4, 5, 6, 7, 14, 8, 9, 10, 11, 12, 13])]),
  (7, (13, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 9, 10], [1, 11, 12], [1, 6, 7], [2, 5, 8], [5], [2, 6], [3], [3], [4], [4], [], [], [], [], [], [], []]), [(82, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])]),
  (7, (13, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 9, 10], [1, 11, 12], [1, 6, 7], [2, 5, 9], [5], [2], [3, 6], [3], [4], [4], [], [], [], [], [], [], []]), [(81, [1, 5, 0, 4, 7, 6, 2, 3, 10, 11, 12, 13, 14, 9, 8]), (80, [1, 5, 0, 4, 7, 6, 2, 3, 10, 11, 12, 13, 9, 8])]),
  (7, (13, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 7, 9], [1, 10, 11], [1, 6, 7], [2, 5, 12], [3, 5], [2], [3], [4], [4], [6], [], [], [], [], [], [], []]), [(65, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]), (66, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12])]),
  (7, (12, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 7, 9], [1, 10, 11], [1, 6, 7], [2, 5, 8], [3, 5], [2, 6], [3], [4], [4], [], [], [], [], [], [], [], []]), [(66, [0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11, 12])]),
  (7, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 10, 11], [1, 12, 13], [2, 14, 15], [2], [3], [3], [4], [4], [5], [5], [6], [6], [], [], [], []]), [(95, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]), (96, [0, 1, 2, 3, 4, 5, 6, 7, 16, 8, 9, 10, 11, 12, 13, 15, 14]), (97, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11, 12, 13, 14, 15]), (97, [0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10, 12, 13, 14, 15]), (97, [0, 1, 2, 3, 5, 4, 6, 7, 12, 8, 9, 13, 10, 11, 14, 15]), (97, [0, 1, 2, 3, 5, 4, 6, 7, 13, 8, 9, 12, 10, 11, 14, 15]), (96, [0, 1, 2, 3, 4, 5, 6, 7, 16, 9, 8, 10, 11, 12, 13, 15, 14]), (97, [0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8, 11, 12, 13, 14, 15]), (97, [0, 1, 2, 3, 4, 5, 6, 7, 11, 9, 8, 10, 12, 13, 14, 15]), (97, [0, 1, 2, 3, 5, 4, 6, 7, 12, 9, 8, 13, 10, 11, 14, 15]), (97, [0, 1, 2, 3, 5, 4, 6, 7, 13, 9, 8, 12, 10, 11, 14, 15]), (98, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11, 12, 13, 14, 15, 16]), (99, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11, 12, 13, 14, 15]), (99, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11, 13, 12, 14, 15]), (98, [0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10, 12, 13, 14, 15, 16]), (99, [0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10, 12, 13, 14, 15]), (99, [0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10, 13, 12, 14, 15]), (98, [0, 1, 2, 3, 5, 4, 6, 7, 12, 8, 9, 13, 10, 11, 14, 15, 16]), (98, [0, 1, 2, 3, 5, 4, 6, 7, 13, 8, 9, 12, 10, 11, 14, 15, 16])]),
  (7, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 9, 10], [1, 11, 12], [1, 13, 14], [2, 7, 8], [6], [2, 6], [3], [3], [4], [4], [5], [5], [], [], [], [], []]), [(100, [0, 1, 2, 3, 4, 5, 6, 7, 15, 8, 9, 10, 11, 12, 13, 14, 16]), (101, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13, 14, 15]), (101, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11, 12, 13, 14, 15])])]

private def entries03 : Array Entry := #[
  (7, (14, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 10, 11], [1, 12, 13], [2, 7, 8], [2, 6], [3, 6], [3], [4], [4], [5], [5], [], [], [], [], [], []]), [(83, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), (84, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])]),
  (7, (14, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 10, 11], [1, 12, 13], [2, 7, 10], [2, 6], [3], [3], [4, 6], [4], [5], [5], [], [], [], [], [], []]), [(74, [0, 2, 1, 3, 6, 7, 5, 4, 10, 8, 9, 14, 12, 13, 11]), (75, [0, 2, 1, 3, 6, 7, 5, 4, 10, 8, 9, 11, 12, 13])]),
  (7, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 9, 10], [1, 11, 12], [1, 13, 14], [2, 7, 9], [6], [2], [3, 6], [3], [4], [4], [5], [5], [], [], [], [], []]), [(102, [0, 1, 2, 3, 4, 5, 6, 7, 15, 8, 9, 10, 11, 12, 13, 14, 16]), (103, [0, 1, 2, 3, 4, 5, 6, 7, 9, 15, 8, 10, 11, 12, 13, 14]), (104, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11, 12, 13, 14, 15])]),
  (7, (14, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 9, 10], [1, 7, 11], [1, 12, 13], [2, 7, 9], [4, 6], [2], [3, 6], [3], [4], [5], [5], [], [], [], [], [], []]), [(85, [0, 1, 2, 3, 4, 5, 6, 7, 14, 8, 9, 10, 11, 12, 13]), (86, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13]), (87, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13])]),
  (7, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 10, 11], [1, 12, 13], [2, 10, 14], [2], [3], [3], [4, 6], [4], [5], [5], [6], [], [], [], [], []]), [(98, [0, 1, 2, 3, 4, 5, 7, 6, 10, 8, 9, 11, 12, 13, 15, 16, 14]), (105, [0, 1, 2, 3, 4, 5, 6, 7, 15, 8, 9, 10, 11, 12, 13, 14]), (106, [0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10, 12, 13, 14]), (105, [0, 1, 2, 3, 4, 5, 6, 7, 15, 9, 8, 10, 11, 12, 13, 14]), (106, [0, 1, 2, 3, 4, 5, 6, 7, 11, 9, 8, 10, 12, 13, 14]), (99, [0, 2, 1, 3, 6, 7, 5, 4, 10, 8, 9, 14, 11, 15, 12, 13])]),
  (7, (14, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 10, 11], [1, 12, 13], [2, 10, 12], [2], [3], [3], [4, 6], [4], [5, 6], [5], [], [], [], [], [], []]), [(99, [0, 1, 2, 3, 4, 5, 7, 6, 10, 8, 9, 11, 12, 13, 14, 15]), (107, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), (107, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13, 14])]),
  (8, (14, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 9, 10], [2, 11, 12], [3, 7, 8], [3, 6, 13], [6], [4], [4], [5], [5], [7], [], [], [], [], [], []]), [(108, [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 9, 10, 11, 12, 14, 15])]),
  (8, (14, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 9], [1, 7, 10], [2, 11, 12], [3, 7, 8], [4, 6, 13], [6], [3], [4], [5], [5], [7], [], [], [], [], [], []]), [(109, [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 9, 10, 11, 12, 14, 15])]),
  (8, (13, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 9], [1, 10, 11], [2, 7, 9], [3, 7, 8], [5, 6, 12], [6], [3, 5], [4], [4], [7], [], [], [], [], [], [], []]), [(110, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11, 13, 14])]),
  (8, (14, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 5, 8], [1, 4, 11], [2, 7, 12], [2, 6, 13], [4], [3], [3], [5], [6], [7], [], [], [], [], [], []]), [(111, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11, 13, 14, 15]), (112, [0, 1, 2, 3, 4, 5, 7, 6, 8, 14, 9, 10, 11, 13, 12]), (112, [0, 1, 2, 3, 4, 5, 7, 6, 8, 14, 10, 9, 11, 13, 12])]),
  (8, (13, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 5, 10], [1, 4, 11], [2, 7, 12], [2, 6, 8], [3, 7], [3], [4], [5], [6], [], [], [], [], [], [], []]), [(88, [0, 1, 2, 3, 5, 4, 6, 7, 8, 13, 9, 11, 10, 12]), (89, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])]),
  (8, (12, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 5, 10], [1, 4, 11], [2, 7, 8], [2, 6, 9], [3, 6], [3, 7], [4], [5], [], [], [], [], [], [], [], []]), [(90, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])]),
  (8, (14, #[[1, 2, 3], [0, 4, 5], [0, 6, 9], [0, 7, 10], [1, 5, 11], [1, 4, 12], [2, 7, 8], [3, 6, 13], [6], [2], [3], [4], [5], [7], [], [], [], [], [], []]), [(113, [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 9, 10, 11, 12, 14, 15]), (114, [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 9, 10, 11, 12, 14])]),
  (8, (13, #[[1, 2, 3], [0, 4, 5], [0, 6, 9], [0, 7, 10], [1, 5, 11], [1, 4, 12], [2, 7, 8], [3, 6, 10], [6], [2], [3, 7], [4], [5], [], [], [], [], [], [], []]), [(115, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12, 13, 14])]),
  (8, (13, #[[1, 2, 3], [0, 4, 5], [0, 6, 9], [0, 7, 10], [1, 5, 11], [1, 4, 12], [2, 7, 8], [3, 6, 8], [6, 7], [2], [3], [4], [5], [], [], [], [], [], [], []]), [(91, [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 9, 10, 11, 12])]),
  (8, (13, #[[1, 2, 3], [0, 4, 5], [0, 6, 9], [0, 10, 11], [1, 5, 7], [1, 4, 8], [2, 7, 8], [4, 6, 12], [5, 6], [2], [3], [3], [7], [], [], [], [], [], [], []]), [(92, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11, 13])])]

private def entries04 : Array Entry := #[
  (8, (13, #[[1, 2, 3], [0, 4, 5], [0, 7, 9], [0, 10, 11], [1, 5, 6], [1, 4, 9], [4, 7, 8], [2, 6, 12], [6], [2, 5], [3], [3], [7], [], [], [], [], [], [], []]), [(116, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])]),
  (8, (14, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 7, 9], [1, 10, 11], [1, 6, 7], [2, 5, 12], [3, 5, 13], [2], [3], [4], [4], [6], [7], [], [], [], [], [], []]), [(117, [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 9, 10, 11, 12, 13, 15]), (118, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12, 13, 14]), (118, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 12, 13, 14]), (119, [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 9, 10, 11, 12, 14])]),
  (8, (13, #[[1, 2, 3], [0, 4, 5], [0, 6, 9], [0, 7, 8], [1, 10, 11], [1, 6, 7], [2, 5, 12], [3, 5, 8], [3, 7], [2], [4], [4], [6], [], [], [], [], [], [], []]), [(93, [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 9, 10, 11, 12]), (94, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12]), (94, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 12])]),
  (8, (16, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 9], [1, 10, 11], [2, 12, 13], [3, 7, 8], [6, 14, 15], [6], [3], [4], [4], [5], [5], [7], [7], [], [], [], []]), [(136, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12, 13, 14, 15, 16, 17])]),
  (8, (15, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 9], [1, 10, 11], [2, 12, 13], [3, 7, 8], [6, 8, 14], [6, 7], [3], [4], [4], [5], [5], [7], [], [], [], [], []]), [(120, [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 9, 10, 11, 12, 13, 15])]),
  (8, (15, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 9], [1, 10, 11], [2, 7, 9], [3, 8, 12], [5, 13, 14], [6], [3, 5], [4], [4], [6], [7], [7], [], [], [], [], []]), [(137, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11, 13, 14, 16, 15]), (138, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11, 13, 14, 15])]),
  (9, (14, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 8], [1, 10, 11], [2, 7, 8], [3, 12, 13], [5, 8, 9], [3, 5, 7], [7], [4], [4], [6], [6], [], [], [], [], [], []]), [(139, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])]),
  (9, (14, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 6, 8], [2, 6, 9], [3, 4, 5], [3, 10, 11], [4, 12, 13], [5], [7], [7], [8], [8], [], [], [], [], [], []]), [(140, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])]),
  (8, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 5, 8], [1, 4, 11], [2, 12, 13], [2, 14, 15], [4], [3], [3], [5], [6], [6], [7], [7], [], [], [], []]), [(141, [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 9, 10, 11, 12, 13, 15, 14, 17]), (142, [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 9, 10, 11, 12, 13, 15, 14]), (142, [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 10, 9, 11, 12, 13, 15, 14])]),
  (8, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 5, 8], [1, 4, 11], [2, 12, 13], [2, 9, 14], [4], [3, 7], [3], [5], [6], [6], [7], [], [], [], [], []]), [(143, [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 9, 10, 11, 12, 13, 16, 15]), (144, [0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 9, 10, 11, 12, 13, 14])]),
  (8, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 5, 8], [1, 4, 11], [2, 12, 13], [2, 8, 14], [4, 7], [3], [3], [5], [6], [6], [7], [], [], [], [], []]), [(121, [0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 9, 10, 11, 12, 13, 14]), (122, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), (122, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12, 13, 14])]),
  (8, (14, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 5, 8], [1, 4, 11], [2, 12, 13], [2, 8, 11], [4, 7], [3], [3], [5, 7], [6], [6], [], [], [], [], [], []]), [(123, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 12, 13, 14])]),
  (8, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 9], [0, 10, 11], [1, 5, 8], [1, 4, 12], [2, 7, 8], [6, 13, 14], [4, 6], [2], [3], [3], [5], [7], [7], [], [], [], [], []]), [(124, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11, 13, 14, 15]), (125, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11, 13, 14]), (125, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 9, 11, 10, 13, 14])]),
  (8, (15, #[[1, 2, 3], [0, 4, 5], [0, 7, 9], [0, 10, 11], [1, 5, 6], [1, 4, 9], [4, 8, 12], [2, 13, 14], [6], [2, 5], [3], [3], [6], [7], [7], [], [], [], [], []]), [(145, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11, 13, 14, 16, 15]), (146, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11, 13, 14, 15])]),
  (8, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 8, 11], [1, 6, 12], [2, 5, 13], [2, 14, 15], [4], [3], [3], [4], [5], [6], [7], [7], [], [], [], []]), [(147, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 12, 13, 14, 15, 16, 17]), (148, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 12, 13, 14, 15, 16]), (149, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]), (148, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 10, 9, 12, 13, 14, 15, 16]), (149, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12, 13, 14, 15]), (150, [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 9, 10, 11, 12, 13, 15, 14]), (151, [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 9, 10, 11, 12, 13, 15, 14])]),
  (8, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 8, 11], [1, 6, 12], [2, 5, 13], [2, 11, 14], [4], [3], [3], [4, 7], [5], [6], [7], [], [], [], [], []]), [(152, [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 9, 10, 11, 12, 13, 16, 15]), (153, [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 9, 10, 11, 12, 13, 15])])]

private def entries05 : Array Entry := #[
  (8, (14, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 8, 11], [1, 6, 12], [2, 5, 13], [2, 8, 12], [4, 7], [3], [3], [4], [5, 7], [6], [], [], [], [], [], []]), [(126, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11, 13, 14])]),
  (8, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 11, 12], [1, 6, 13], [2, 5, 14], [2, 8, 13], [7], [3], [3], [4], [4], [5, 7], [6], [], [], [], [], []]), [(154, [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 9, 10, 11, 12, 14, 16, 15]), (155, [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 15, 9, 10, 11, 12, 14])]),
  (8, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 9, 10], [1, 11, 12], [1, 6, 7], [2, 5, 8], [5, 13, 14], [2, 6], [3], [3], [4], [4], [7], [7], [], [], [], [], []]), [(127, [0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 9, 10, 11, 12, 13, 14]), (128, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 12, 13, 14]), (128, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11, 13, 14])]),
  (8, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 10, 11], [1, 12, 13], [2, 7, 8], [2, 6, 14], [3, 6], [3], [4], [4], [5], [5], [7], [], [], [], [], []]), [(129, [0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 9, 10, 11, 12, 13, 14]), (130, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])]),
  (8, (14, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 10, 11], [1, 12, 13], [2, 7, 8], [2, 6, 9], [3, 6], [3, 7], [4], [4], [5], [5], [], [], [], [], [], []]), [(131, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])]),
  (8, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 9], [0, 10, 11], [1, 7, 12], [1, 13, 14], [2, 7, 10], [4, 6, 8], [7], [2], [3, 6], [3], [4], [5], [5], [], [], [], [], []]), [(156, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12, 13, 14, 16, 15]), (157, [0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 9, 10, 11, 12, 13, 14])]),
  (9, (14, #[[1, 2, 3], [0, 4, 5], [0, 6, 9], [0, 8, 10], [1, 7, 11], [1, 12, 13], [2, 7, 8], [4, 6, 8], [3, 6, 7], [2], [3], [4], [5], [5], [], [], [], [], [], []]), [(158, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]), (159, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])]),
  (8, (14, #[[1, 2, 3], [0, 4, 5], [0, 6, 9], [0, 8, 10], [1, 7, 11], [1, 12, 13], [2, 7, 8], [4, 6, 10], [3, 6], [2], [3, 7], [4], [5], [5], [], [], [], [], [], []]), [(132, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12, 13, 14])]),
  (9, (14, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 10], [1, 5, 11], [1, 4, 12], [2, 7, 13], [2, 6, 8], [3, 7, 9], [8], [3], [4], [5], [6], [], [], [], [], [], []]), [(160, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15])]),
  (9, (13, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 5, 10], [1, 4, 11], [2, 7, 12], [2, 6, 8], [3, 7, 9], [3, 8], [4], [5], [6], [], [], [], [], [], [], []]), [(133, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])]),
  (9, (13, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 5, 10], [1, 4, 11], [2, 7, 8], [2, 6, 9], [3, 6, 12], [3, 7], [4], [5], [8], [], [], [], [], [], [], []]), [(134, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])]),
  (9, (14, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 11], [1, 5, 12], [1, 4, 13], [2, 7, 8], [3, 6, 8], [6, 7, 9], [8], [2], [3], [4], [5], [], [], [], [], [], []]), [(161, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])]),
  (9, (14, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 11, 12], [1, 5, 7], [1, 4, 8], [2, 7, 8], [4, 6, 9], [5, 6, 13], [7], [2], [3], [3], [8], [], [], [], [], [], []]), [(162, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 10, 11, 12, 14, 15]), (163, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 10, 11, 12, 14])]),
  (9, (14, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 8], [1, 11, 12], [1, 6, 7], [2, 5, 13], [3, 5, 8], [3, 7, 9], [8], [2], [4], [4], [6], [], [], [], [], [], []]), [(164, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 10, 11, 12, 13, 15])]),
  (9, (13, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 8], [1, 9, 11], [1, 6, 7], [2, 5, 12], [3, 5, 8], [3, 7, 9], [4, 8], [2], [4], [6], [], [], [], [], [], [], []]), [(135, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])]),
  (8, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 10, 11], [1, 12, 13], [2, 14, 15], [2, 16, 17], [3], [3], [4], [4], [5], [5], [6], [6], [7], [7], [], []]), [(192, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (193, [0, 1, 2, 3, 4, 5, 6, 7, 8, 18, 9, 10, 11, 12, 13, 15, 14, 16, 17]), (194, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12, 13, 14, 15, 16, 17]), (194, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 12, 13, 14, 15, 16, 17]), (194, [0, 1, 2, 3, 5, 4, 6, 7, 8, 12, 9, 13, 10, 11, 14, 15, 16, 17]), (194, [0, 1, 2, 3, 5, 4, 6, 7, 8, 13, 9, 12, 10, 11, 14, 15, 16, 17]), (194, [0, 2, 1, 3, 6, 7, 4, 5, 8, 14, 9, 15, 16, 17, 10, 11, 12, 13]), (194, [0, 2, 1, 3, 6, 7, 4, 5, 8, 15, 9, 14, 16, 17, 10, 11, 12, 13]), (194, [0, 2, 1, 3, 7, 6, 4, 5, 8, 16, 9, 17, 14, 15, 10, 11, 12, 13]), (194, [0, 2, 1, 3, 7, 6, 4, 5, 8, 17, 9, 16, 14, 15, 10, 11, 12, 13]), (195, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12, 13, 14, 15, 16, 17, 18]), (196, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12, 13, 14, 15, 16, 17]), (196, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 13, 12, 14, 15, 16, 17]), (195, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 12, 13, 14, 15, 16, 17, 18]), (196, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 12, 13, 14, 15, 16, 17]), (196, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 13, 12, 14, 15, 16, 17]), (195, [0, 1, 2, 3, 5, 4, 6, 7, 8, 12, 9, 13, 10, 11, 14, 15, 16, 17, 18]), (195, [0, 1, 2, 3, 5, 4, 6, 7, 8, 13, 9, 12, 10, 11, 14, 15, 16, 17, 18]), (195, [0, 2, 1, 3, 6, 7, 4, 5, 8, 14, 9, 15, 16, 17, 10, 11, 12, 13, 18]), (196, [0, 2, 1, 3, 6, 7, 4, 5, 8, 14, 9, 15, 16, 17, 10, 11, 12, 13]), (196, [0, 2, 1, 3, 6, 7, 4, 5, 8, 14, 9, 15, 17, 16, 10, 11, 12, 13]), (195, [0, 2, 1, 3, 6, 7, 4, 5, 8, 15, 9, 14, 16, 17, 10, 11, 12, 13, 18]), (196, [0, 2, 1, 3, 6, 7, 4, 5, 8, 15, 9, 14, 16, 17, 10, 11, 12, 13]), (196, [0, 2, 1, 3, 6, 7, 4, 5, 8, 15, 9, 14, 17, 16, 10, 11, 12, 13]), (195, [0, 2, 1, 3, 7, 6, 4, 5, 8, 16, 9, 17, 14, 15, 10, 11, 12, 13, 18]), (195, [0, 2, 1, 3, 7, 6, 4, 5, 8, 17, 9, 16, 14, 15, 10, 11, 12, 13, 18])])]

private def entries06 : Array Entry := #[
  (8, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 11, 12], [1, 13, 14], [2, 15, 16], [2, 8, 9], [7], [3, 7], [3], [4], [4], [5], [5], [6], [6], [], [], []]), [(197, [0, 1, 2, 3, 4, 5, 6, 7, 8, 17, 9, 10, 11, 12, 13, 14, 15, 16, 18]), (198, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 10, 11, 12, 13, 14, 15, 16]), (199, [0, 1, 2, 3, 4, 5, 6, 7, 8, 17, 9, 10, 11, 12, 13, 14, 15, 16])]),
  (8, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 8, 11], [1, 12, 13], [2, 14, 15], [2, 8, 9], [4, 7], [3, 7], [3], [4], [5], [5], [6], [6], [], [], [], []]), [(165, [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 9, 10, 11, 12, 13, 15, 14]), (158, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11, 12, 13, 14, 15]), (166, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])]),
  (8, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 8, 11], [1, 12, 13], [2, 14, 15], [2, 8, 16], [4, 7], [3], [3], [4], [5], [5], [6], [6], [7], [], [], []]), [(167, [0, 1, 2, 3, 4, 5, 6, 7, 8, 17, 9, 10, 11, 12, 13, 15, 14, 16]), (168, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]), (168, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12, 13, 14, 15, 16]), (169, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 12, 13, 14, 15, 16]), (170, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11, 13, 14, 15, 16]), (170, [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 9, 10, 11, 12, 14, 15, 16]), (170, [0, 2, 1, 3, 7, 6, 5, 4, 8, 14, 9, 10, 16, 15, 12, 13, 11]), (170, [0, 2, 1, 3, 7, 6, 5, 4, 8, 15, 9, 10, 16, 14, 12, 13, 11]), (169, [0, 2, 1, 3, 7, 6, 5, 4, 8, 16, 9, 10, 14, 15, 12, 13, 11])]),
  (8, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 8, 11], [1, 12, 13], [2, 14, 15], [2, 8, 12], [4, 7], [3], [3], [4], [5, 7], [5], [6], [6], [], [], [], []]), [(171, [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 9, 10, 11, 12, 13, 15, 14]), (172, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10, 12, 13, 14, 15]), (173, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 11, 9, 10, 13, 14, 15]), (174, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11, 13, 14, 15]), (175, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11, 13, 14, 15]), (175, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11, 13, 15, 14])]),
  (8, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 9], [0, 10, 11], [1, 12, 13], [1, 14, 15], [2, 7, 9], [6, 8, 16], [7], [2, 6], [3], [3], [4], [4], [5], [5], [7], [], [], []]), [(200, [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 9, 10, 11, 12, 13, 15, 14, 17, 18]), (201, [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 9, 10, 11, 12, 13, 15, 14, 17])]),
  (8, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 9], [0, 8, 10], [1, 11, 12], [1, 13, 14], [2, 7, 9], [6, 8, 15], [3, 7], [2, 6], [3], [4], [4], [5], [5], [7], [], [], [], []]), [(176, [0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 9, 10, 11, 12, 13, 14, 16])]),
  (8, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 9], [0, 10, 11], [1, 12, 13], [1, 14, 15], [2, 7, 10], [6, 8, 16], [7], [2], [3, 6], [3], [4], [4], [5], [5], [7], [], [], []]), [(202, [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 9, 10, 11, 12, 13, 15, 14, 17, 18]), (203, [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 9, 10, 11, 12, 13, 15, 14, 17]), (204, [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 9, 10, 11, 12, 13, 15, 14, 17])]),
  (9, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 8, 11], [1, 12, 13], [1, 14, 15], [2, 7, 8], [6, 8, 9], [3, 6, 7], [7], [2], [3], [4], [4], [5], [5], [], [], [], []]), [(205, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17])]),
  (8, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 9], [0, 8, 10], [1, 11, 12], [1, 13, 14], [2, 7, 10], [6, 8, 15], [3, 7], [2], [3, 6], [4], [4], [5], [5], [7], [], [], [], []]), [(177, [0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 9, 10, 11, 12, 13, 14, 16]), (178, [0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 9, 10, 11, 12, 13, 14])]),
  (8, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 11, 12], [1, 13, 14], [2, 11, 15], [2, 8, 9], [7], [3, 7], [3], [4, 6], [4], [5], [5], [6], [], [], [], []]), [(206, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]), (207, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 10, 11, 12, 13, 14, 15]), (208, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12, 13, 14, 15, 16])]),
  (8, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 8, 11], [1, 12, 13], [2, 11, 14], [2, 8, 9], [4, 7], [3, 7], [3], [4, 6], [5], [5], [6], [], [], [], [], []]), [(179, [0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 9, 10, 11, 12, 13, 14])]),
  (8, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 10, 11], [1, 12, 13], [2, 10, 12], [2, 8, 14], [3, 7], [3], [4, 6], [4], [5, 6], [5], [7], [], [], [], [], []]), [(180, [0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 9, 10, 11, 12, 13, 14]), (181, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), (182, [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 9, 10, 11, 12, 13])]),
  (9, (16, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 10, 11], [2, 12, 13], [3, 7, 8], [3, 6, 9], [6, 14, 15], [7], [4], [4], [5], [5], [8], [8], [], [], [], []]), [(209, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]), (210, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 10, 11, 12, 13, 15, 16]), (210, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 10, 11, 12, 13, 14, 16])]),
  (9, (16, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 10], [1, 7, 11], [2, 12, 13], [3, 7, 8], [4, 6, 9], [6, 14, 15], [7], [3], [4], [5], [5], [8], [8], [], [], [], []]), [(211, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11, 13, 14, 15, 16, 17]), (212, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 10, 11, 12, 13, 15, 16]), (212, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 10, 11, 12, 13, 14, 16])]),
  (9, (15, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 10], [1, 11, 12], [2, 7, 10], [3, 7, 8], [5, 6, 9], [6, 13, 14], [7], [3, 5], [4], [4], [8], [8], [], [], [], [], []]), [(213, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15])]),
  (9, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 5, 8], [1, 4, 12], [2, 7, 9], [2, 6, 13], [4, 14, 15], [6], [3], [3], [5], [7], [8], [8], [], [], [], []]), [(214, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]), (215, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]), (215, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15, 16])])]

private def entries07 : Array Entry := #[
  (9, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 5, 8], [1, 4, 12], [2, 7, 13], [2, 6, 14], [4, 9, 10], [8], [3, 8], [3], [5], [6], [7], [], [], [], [], []]), [(216, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15])]),
  (9, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 11], [1, 5, 12], [1, 4, 13], [2, 7, 8], [3, 6, 9], [6, 14, 15], [7], [2], [3], [4], [5], [8], [8], [], [], [], []]), [(217, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11, 13, 14, 15, 16, 17]), (218, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16])]),
  (9, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 11], [1, 5, 12], [1, 4, 13], [2, 7, 8], [3, 6, 9], [6, 11, 14], [7], [2], [3, 8], [4], [5], [8], [], [], [], [], []]), [(218, [0, 1, 3, 2, 4, 5, 7, 6, 9, 8, 11, 10, 12, 13, 15, 16, 14])]),
  (9, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 9], [1, 5, 11], [1, 4, 12], [2, 7, 8], [3, 6, 9], [6, 13, 14], [3, 7], [2], [4], [5], [8], [8], [], [], [], [], []]), [(160, [0, 1, 3, 2, 4, 5, 9, 7, 6, 8, 11, 10, 12, 15, 13, 14]), (183, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])]),
  (9, (15, #[[1, 2, 3], [0, 4, 5], [0, 7, 9], [0, 10, 11], [1, 5, 6], [1, 4, 9], [4, 7, 8], [2, 6, 12], [6, 13, 14], [2, 5], [3], [3], [7], [8], [8], [], [], [], [], []]), [(162, [6, 4, 7, 8, 1, 5, 2, 0, 9, 3, 15, 12, 13, 14, 10, 11]), (163, [6, 4, 7, 8, 1, 5, 2, 0, 9, 3, 10, 12, 13, 14, 11]), (163, [6, 4, 7, 8, 1, 5, 2, 0, 9, 3, 11, 12, 13, 14, 10])]),
  (9, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 7, 10], [1, 11, 12], [1, 6, 7], [2, 5, 13], [3, 5, 14], [2, 9, 15], [8], [3], [4], [4], [6], [7], [8], [], [], [], []]), [(219, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 10, 11, 12, 13, 14, 16, 17]), (220, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 10, 11, 12, 13, 14, 16])]),
  (9, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 7, 10], [1, 9, 11], [1, 6, 7], [2, 5, 12], [3, 5, 13], [2, 9, 14], [4, 8], [3], [4], [6], [7], [8], [], [], [], [], []]), [(184, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 10, 11, 12, 13, 15])]),
  (9, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 7, 10], [1, 11, 12], [1, 6, 7], [2, 5, 13], [3, 5, 9], [2, 9, 14], [7, 8], [3], [4], [4], [6], [8], [], [], [], [], []]), [(185, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 10, 11, 12, 13, 15])]),
  (9, (16, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 10], [1, 11, 12], [2, 13, 14], [3, 7, 8], [6, 8, 9], [6, 7, 15], [7], [3], [4], [4], [5], [5], [8], [], [], [], []]), [(221, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 10, 11, 12, 13, 14, 16, 17]), (222, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 10, 11, 12, 13, 14, 16])]),
  (9, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 5, 8], [1, 4, 12], [2, 13, 14], [2, 8, 15], [4, 7, 9], [8], [3], [3], [5], [6], [6], [7], [], [], [], []]), [(223, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 10, 11, 12, 13, 14, 16, 17])]),
  (9, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 5, 8], [1, 4, 11], [2, 12, 13], [2, 8, 14], [4, 7, 9], [3, 8], [3], [5], [6], [6], [7], [], [], [], [], []]), [(186, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])]),
  (9, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 5, 8], [1, 4, 9], [2, 12, 13], [2, 8, 9], [4, 7, 14], [5, 7], [3], [3], [6], [6], [8], [], [], [], [], []]), [(173, [2, 7, 0, 6, 8, 9, 3, 1, 4, 5, 14, 12, 13, 15, 10, 11])]),
  (9, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 11, 12], [1, 5, 8], [1, 4, 9], [2, 7, 8], [6, 13, 14], [4, 6, 15], [5], [2], [3], [3], [7], [7], [8], [], [], [], []]), [(224, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 10, 11, 12, 13, 14, 15, 17]), (225, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15, 16]), (225, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11, 13, 14, 15, 16])]),
  (9, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 11, 12], [1, 5, 8], [1, 4, 9], [2, 7, 8], [6, 13, 14], [4, 6, 11], [5], [2], [3, 8], [3], [7], [7], [], [], [], [], []]), [(226, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 10, 11, 12, 13, 14, 15])]),
  (9, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 12], [1, 6, 9], [2, 5, 13], [2, 8, 9], [4, 7, 14], [5, 7], [3], [3], [4], [6], [8], [], [], [], [], []]), [(187, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11, 13, 14, 15])]),
  (9, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 10, 11], [1, 12, 13], [1, 6, 7], [2, 5, 8], [5, 14, 15], [2, 6, 9], [8], [3], [3], [4], [4], [7], [7], [], [], [], []]), [(227, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 10, 11, 12, 13, 15, 14, 17])])]

private def entries08 : Array Entry := #[
  (9, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 10, 11], [1, 9, 12], [1, 6, 7], [2, 5, 8], [5, 13, 14], [2, 6, 9], [4, 8], [3], [3], [4], [7], [7], [], [], [], [], []]), [(188, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11, 13, 14, 15])]),
  (9, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 10], [1, 11, 12], [1, 13, 14], [2, 7, 8], [2, 6, 15], [3, 6, 9], [8], [3], [4], [4], [5], [5], [7], [], [], [], []]), [(228, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 10, 11, 12, 13, 14, 16, 17])]),
  (9, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 10, 11], [1, 12, 13], [2, 7, 8], [2, 6, 14], [3, 6, 9], [3, 8], [4], [4], [5], [5], [7], [], [], [], [], []]), [(189, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 10, 11, 12, 13, 15])]),
  (9, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 10, 11], [1, 12, 13], [2, 7, 8], [2, 6, 9], [3, 6, 14], [3, 7], [4], [4], [5], [5], [8], [], [], [], [], []]), [(190, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 10, 11, 12, 13, 15])]),
  (9, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 8, 9], [1, 7, 11], [1, 12, 13], [2, 7, 8], [4, 6, 9], [3, 6, 14], [3, 7], [2], [4], [5], [5], [8], [], [], [], [], []]), [(191, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])]),
  (10, (14, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 5, 10], [1, 4, 11], [2, 7, 12], [2, 6, 8], [3, 7, 9], [3, 8, 13], [4], [5], [6], [9], [], [], [], [], [], []]), [(229, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15])]),
  (10, (14, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 5, 10], [1, 4, 11], [2, 7, 8], [2, 6, 9], [3, 6, 12], [3, 7, 13], [4], [5], [8], [9], [], [], [], [], [], []]), [(230, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15])]),
  (10, (14, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 8], [1, 9, 11], [1, 6, 7], [2, 5, 12], [3, 5, 8], [3, 7, 9], [4, 8, 13], [2], [4], [6], [9], [], [], [], [], [], []]), [(231, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])]),
  (9, (18, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 10], [1, 9, 11], [2, 12, 13], [3, 7, 8], [6, 14, 15], [6, 16, 17], [4], [3], [4], [5], [5], [7], [7], [8], [8], [], []]), [(256, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15, 16, 17, 18, 19]), (257, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15, 16, 17, 18]), (258, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15, 16, 17, 18]), (259, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11, 13, 14, 15, 16, 17, 18]), (259, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 10, 11, 12, 14, 15, 16, 17, 18])]),
  (9, (17, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 10], [1, 11, 12], [2, 7, 10], [3, 8, 9], [5, 13, 14], [6, 15, 16], [6], [3, 5], [4], [4], [7], [7], [8], [8], [], [], []]), [(260, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 10, 11, 12, 14, 16, 15, 17, 18])]),
  (9, (16, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 10], [1, 11, 12], [2, 7, 10], [3, 8, 9], [5, 13, 14], [6, 9, 15], [6, 8], [3, 5], [4], [4], [7], [7], [8], [], [], [], []]), [(232, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 10, 11, 12, 13, 14, 16])]),
  (10, (16, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 8], [1, 10, 11], [2, 7, 8], [3, 12, 13], [5, 8, 9], [3, 5, 7], [7, 14, 15], [4], [4], [6], [6], [9], [9], [], [], [], []]), [(261, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]), (262, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16])]),
  (10, (16, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 6, 8], [2, 6, 9], [3, 4, 5], [3, 10, 11], [4, 12, 13], [5, 14, 15], [7], [7], [8], [8], [9], [9], [], [], [], []]), [(263, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]), (264, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16])]),
  (9, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 5, 8], [1, 4, 12], [2, 13, 14], [2, 15, 16], [4, 9, 17], [8], [3], [3], [5], [6], [6], [7], [7], [8], [], []]), [(265, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 10, 11, 12, 13, 14, 15, 16, 18, 19]), (266, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 10, 11, 12, 13, 14, 15, 16, 18]), (267, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11, 13, 14, 16, 15, 17]), (268, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 10, 11, 12, 13, 14, 15, 16, 18])]),
  (9, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 5, 8], [1, 4, 12], [2, 13, 14], [2, 15, 16], [4, 9, 10], [8], [3, 8], [3], [5], [6], [6], [7], [7], [], [], []]), [(269, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18])]),
  (9, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 5, 8], [1, 4, 12], [2, 13, 14], [2, 9, 10], [4, 15, 16], [7], [3, 7], [3], [5], [6], [6], [8], [8], [], [], []]), [(270, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11, 13, 14, 16, 15, 17, 18]), (271, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17]), (272, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17])])]

private def entries09 : Array Entry := #[
  (9, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 5, 8], [1, 4, 12], [2, 13, 14], [2, 10, 15], [4, 9, 11], [8], [3, 7], [3, 8], [5], [6], [6], [7], [], [], [], []]), [(273, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15, 16, 17])]),
  (9, (17, #[[1, 2, 3], [0, 4, 5], [0, 7, 10], [0, 11, 12], [1, 5, 6], [1, 4, 10], [4, 8, 9], [2, 13, 14], [6, 15, 16], [6], [2, 5], [3], [3], [7], [7], [8], [8], [], [], []]), [(274, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18])]),
  (9, (16, #[[1, 2, 3], [0, 4, 5], [0, 7, 10], [0, 11, 12], [1, 5, 6], [1, 4, 10], [4, 8, 9], [2, 13, 14], [6, 9, 15], [6, 8], [2, 5], [3], [3], [7], [7], [8], [], [], [], []]), [(233, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16])]),
  (9, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 9], [1, 6, 12], [2, 5, 13], [2, 14, 15], [4, 16, 17], [4], [3], [3], [5], [6], [7], [7], [8], [8], [], []]), [(275, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 10, 11, 12, 14, 15, 16, 17, 18, 19]), (276, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 10, 11, 12, 14, 15, 16, 17, 18]), (276, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 11, 10, 12, 14, 15, 16, 17, 18]), (277, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 10, 11, 12, 14, 15, 16, 17, 18])]),
  (9, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 9], [1, 6, 12], [2, 5, 13], [2, 14, 15], [4, 10, 16], [4], [3, 8], [3], [5], [6], [7], [7], [8], [], [], []]), [(276, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 13, 10, 11, 12, 14, 15, 17, 18, 16]), (278, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 10, 11, 12, 14, 15, 16, 17]), (279, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 10, 11, 12, 14, 15, 16, 17])]),
  (9, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 8, 11], [1, 6, 12], [2, 5, 13], [2, 14, 15], [4, 9, 11], [3, 8], [3], [4, 8], [5], [6], [7], [7], [], [], [], []]), [(234, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15, 16]), (235, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15])]),
  (9, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 12], [1, 6, 13], [2, 5, 14], [2, 15, 16], [4, 9, 12], [8], [3], [3], [4, 8], [5], [6], [7], [7], [], [], []]), [(280, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 10, 11, 12, 13, 16, 15, 17, 18]), (281, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 10, 11, 12, 13, 14, 15, 16])]),
  (9, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 12], [1, 6, 13], [2, 5, 14], [2, 15, 16], [4, 9, 14], [8], [3], [3], [4], [5], [6, 8], [7], [7], [], [], []]), [(282, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 10, 11, 12, 13, 16, 15, 17, 18]), (283, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 10, 11, 12, 14, 16, 15, 17])]),
  (9, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 12], [1, 6, 13], [2, 5, 14], [2, 9, 12], [4, 15, 16], [7], [3], [3], [4, 7], [5], [6], [8], [8], [], [], []]), [(284, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11, 13, 14, 16, 15, 17, 18]), (285, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 10, 11, 12, 13, 14, 15, 16])]),
  (9, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 12], [1, 6, 13], [2, 5, 14], [2, 9, 12], [4, 14, 15], [7], [3], [3], [4, 7], [5], [6, 8], [8], [], [], [], []]), [(285, [0, 2, 1, 3, 7, 6, 5, 4, 9, 8, 15, 10, 11, 12, 14, 13, 16, 17]), (286, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 10, 11, 12, 13, 14, 16])]),
  (9, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 12, 13], [1, 6, 9], [2, 5, 14], [2, 8, 9], [7, 15, 16], [5, 7], [3], [3], [4], [4], [6], [8], [8], [], [], []]), [(236, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 10, 11, 12, 13, 14, 15, 16]), (237, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15]), (237, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 16, 15])]),
  (10, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 13, 14], [1, 6, 9], [2, 5, 15], [2, 8, 9], [7, 9, 10], [5, 7, 8], [8], [3], [3], [4], [4], [6], [], [], [], []]), [(287, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 11, 12, 13, 14, 15, 17]), (288, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 11, 12, 13, 14, 16])]),
  (9, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 9, 11], [1, 7, 12], [1, 13, 14], [2, 7, 9], [4, 6, 8], [7, 15, 16], [3, 6], [2], [3], [4], [5], [5], [8], [8], [], [], []]), [(238, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17]), (239, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 10, 11, 12, 13, 16, 15]), (239, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 10, 11, 12, 14, 16, 15])]),
  (9, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 11, 12], [1, 7, 13], [1, 14, 15], [2, 7, 11], [4, 6, 8], [7, 9, 12], [8], [2], [3, 6], [3, 8], [4], [5], [5], [], [], [], []]), [(289, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17])]),
  (10, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 9], [0, 8, 10], [1, 7, 11], [1, 12, 13], [2, 7, 8], [4, 6, 8], [3, 6, 7], [2, 14, 15], [3], [4], [5], [5], [9], [9], [], [], [], []]), [(290, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17])]),
  (10, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 9], [0, 8, 10], [1, 7, 11], [1, 12, 13], [2, 7, 8], [4, 6, 8], [3, 6, 7], [2, 10, 14], [3, 9], [4], [5], [5], [9], [], [], [], [], []]), [(240, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 11, 12, 13, 15])])]

private def entries10 : Array Entry := #[
  (10, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 5, 10], [1, 4, 12], [2, 7, 13], [2, 6, 8], [3, 7, 9], [8, 14, 15], [4], [3], [5], [6], [9], [9], [], [], [], []]), [(291, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16, 17]), (292, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16])]),
  (10, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 11], [1, 5, 12], [1, 4, 13], [2, 7, 8], [3, 6, 8], [6, 7, 9], [8, 14, 15], [2], [3], [4], [5], [9], [9], [], [], [], []]), [(293, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 11, 12, 13, 15, 14, 16]), (294, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]), (295, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16]), (296, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15]), (295, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16])]),
  (10, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 11], [0, 12, 13], [1, 5, 7], [1, 4, 8], [2, 7, 8], [4, 6, 9], [5, 6, 10], [7, 14, 15], [8], [2], [3], [3], [9], [9], [], [], [], []]), [(297, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 11, 12, 13, 15, 16, 17])]),
  (10, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 11], [0, 12, 13], [1, 5, 7], [1, 4, 8], [2, 7, 8], [4, 6, 9], [5, 6, 10], [7, 10, 14], [8, 9], [2], [3], [3], [9], [], [], [], [], []]), [(241, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 11, 12, 13, 15])]),
  (10, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 11], [0, 7, 8], [1, 12, 13], [1, 6, 7], [2, 5, 14], [3, 5, 8], [3, 7, 9], [8, 10, 15], [9], [2], [4], [4], [6], [9], [], [], [], []]), [(298, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 11, 12, 13, 14, 16, 17]), (299, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 11, 12, 13, 14, 16])]),
  (9, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 12], [1, 13, 14], [2, 15, 16], [2, 8, 10], [4, 7, 9], [8], [3, 7], [3], [4], [5], [5], [6], [6], [], [], []]), [(300, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 16, 15, 17, 18]), (301, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 10, 11, 12, 13, 14, 15, 16])]),
  (9, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 8, 11], [1, 12, 13], [2, 14, 15], [2, 8, 9], [4, 7, 10], [3, 7], [3, 8], [4], [5], [5], [6], [6], [], [], [], []]), [(242, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16])]),
  (9, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 12], [1, 13, 14], [2, 15, 16], [2, 8, 17], [4, 7, 9], [8], [3], [3], [4], [5], [5], [6], [6], [7], [], []]), [(302, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18, 19]), (303, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 18, 10, 11, 12, 13, 14, 15, 16, 17]), (303, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 18, 11, 10, 12, 13, 14, 15, 16, 17])]),
  (9, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 8, 11], [1, 12, 13], [2, 14, 15], [2, 8, 16], [4, 7, 9], [3, 8], [3], [4], [5], [5], [6], [6], [7], [], [], []]), [(243, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]), (244, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16])]),
  (9, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 9], [1, 12, 13], [2, 14, 15], [2, 8, 16], [4, 7, 9], [4, 8], [3], [3], [5], [5], [6], [6], [7], [], [], []]), [(245, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 10, 11, 12, 13, 15, 14, 17])]),
  (9, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 12], [1, 9, 13], [2, 14, 15], [2, 8, 16], [4, 7, 9], [5, 8], [3], [3], [4], [5], [6], [6], [7], [], [], []]), [(246, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 10, 11, 12, 13, 15, 14, 16]), (247, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]), (247, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15, 16])]),
  (9, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 12], [1, 13, 14], [2, 15, 16], [2, 8, 13], [4, 7, 9], [8], [3], [3], [4], [5, 7], [5], [6], [6], [], [], []]), [(304, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18]), (305, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 10, 11, 12, 13, 14, 15, 16]), (305, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 11, 10, 12, 13, 14, 15, 16])]),
  (9, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 9], [1, 12, 13], [2, 14, 15], [2, 8, 12], [4, 7, 9], [4, 8], [3], [3], [5, 7], [5], [6], [6], [], [], [], []]), [(248, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 10, 11, 12, 13, 15, 14])]),
  (10, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 10], [1, 9, 13], [2, 14, 15], [2, 8, 9], [4, 7, 9], [5, 7, 8], [4], [3], [3], [5], [6], [6], [], [], [], []]), [(306, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16, 17]), (307, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16])]),
  (9, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 12], [1, 9, 13], [2, 14, 15], [2, 8, 9], [4, 7, 13], [5, 7], [3], [3], [4], [5, 8], [6], [6], [], [], [], []]), [(249, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 10, 11, 12, 14, 15, 16])]),
  (9, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 12], [1, 9, 13], [2, 14, 15], [2, 8, 9], [4, 7, 14], [5, 7], [3], [3], [4], [5], [6, 8], [6], [], [], [], []]), [(250, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 10, 11, 12, 14, 15, 16]), (251, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 10, 11, 12, 14, 15])])]

private def entries11 : Array Entry := #[
  (9, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 8, 11], [1, 12, 13], [1, 14, 15], [2, 7, 10], [6, 8, 9], [3, 7, 16], [7], [2, 6], [3], [4], [4], [5], [5], [8], [], [], []]), [(308, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18])]),
  (9, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 8, 11], [1, 12, 13], [1, 14, 15], [2, 7, 11], [6, 8, 9], [3, 7, 16], [7], [2], [3, 6], [4], [4], [5], [5], [8], [], [], []]), [(309, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15, 16, 17, 18])]),
  (9, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 8, 11], [1, 12, 13], [1, 14, 15], [2, 7, 11], [6, 8, 9], [3, 7, 9], [7, 8], [2], [3, 6], [4], [4], [5], [5], [], [], [], []]), [(252, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 10, 11, 12, 13, 15, 14])]),
  (9, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 12], [1, 13, 14], [2, 12, 15], [2, 8, 10], [4, 7, 9], [8], [3, 7], [3], [4, 6], [5], [5], [6], [], [], [], []]), [(310, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]), (311, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 10, 11, 12, 13, 14, 15])]),
  (9, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 10], [1, 11, 12], [1, 13, 14], [2, 11, 13], [2, 8, 15], [3, 7, 9], [8], [3], [4, 6], [4], [5, 6], [5], [7], [], [], [], []]), [(312, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17])]),
  (9, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 10, 11], [1, 12, 13], [2, 10, 12], [2, 8, 14], [3, 7, 9], [3, 8], [4, 6], [4], [5, 6], [5], [7], [], [], [], [], []]), [(253, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 10, 11, 12, 13, 15])]),
  (9, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 10], [1, 11, 12], [1, 13, 14], [2, 11, 13], [2, 8, 9], [3, 7, 9], [7, 8], [3], [4, 6], [4], [5, 6], [5], [], [], [], [], []]), [(254, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])]),
  (10, (15, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 9], [1, 5, 11], [1, 4, 12], [2, 7, 8], [3, 6, 9], [6, 13, 14], [3, 7, 10], [2, 9], [4], [5], [8], [8], [], [], [], [], []]), [(255, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])]),
  (10, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 7, 11], [1, 9, 12], [1, 6, 7], [2, 5, 13], [3, 5, 14], [2, 9, 10], [4, 8, 15], [8], [3], [4], [6], [7], [9], [], [], [], []]), [(313, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 11, 12, 13, 15, 16, 17])]),
  (10, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 7, 11], [1, 12, 13], [1, 6, 7], [2, 5, 14], [3, 5, 9], [2, 9, 10], [7, 8, 15], [8], [3], [4], [4], [6], [9], [], [], [], []]), [(314, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 11, 12, 13, 15, 16, 17])]),
  (10, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 5, 8], [1, 4, 11], [2, 12, 13], [2, 8, 14], [4, 7, 9], [3, 8, 15], [3], [5], [6], [6], [7], [9], [], [], [], []]), [(315, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17])]),
  (10, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 10], [1, 6, 9], [2, 5, 13], [2, 8, 9], [4, 7, 14], [5, 7, 15], [4], [3], [3], [6], [8], [9], [], [], [], []]), [(316, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16, 17])]),
  (10, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 11, 12], [1, 9, 10], [1, 6, 7], [2, 5, 8], [5, 13, 14], [2, 6, 9], [4, 8, 15], [4], [3], [3], [7], [7], [9], [], [], [], []]), [(290, [1, 4, 0, 5, 9, 10, 2, 8, 6, 3, 7, 15, 16, 17, 11, 12, 13, 14])]),
  (10, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 11, 12], [1, 13, 14], [2, 7, 8], [2, 6, 10], [3, 6, 9], [3, 8, 15], [7], [4], [4], [5], [5], [9], [], [], [], []]), [(317, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 11, 12, 13, 14, 16, 17])]),
  (10, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 11, 12], [1, 13, 14], [2, 7, 8], [2, 6, 9], [3, 6, 10], [3, 7, 15], [8], [4], [4], [5], [5], [9], [], [], [], []]), [(318, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 11, 12, 13, 14, 16, 17])]),
  (10, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 8, 9], [1, 7, 11], [1, 12, 13], [2, 7, 8], [4, 6, 9], [3, 6, 14], [3, 7, 15], [2], [4], [5], [5], [8], [9], [], [], [], []]), [(316, [2, 0, 6, 10, 1, 3, 8, 7, 4, 9, 5, 14, 16, 17, 11, 15, 12, 13])])]

private def entries12 : Array Entry := #[
  (9, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 10, 11], [1, 12, 13], [2, 14, 15], [2, 16, 17], [3, 18, 19], [3], [4], [4], [5], [5], [6], [6], [7], [7], [8], [8]]), [(355, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 10, 11, 12, 13, 15, 16, 17, 18, 19]), (355, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 10, 11, 13, 12, 15, 16, 17, 18, 19]), (355, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 11, 10, 12, 13, 15, 16, 17, 18, 19]), (355, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 11, 10, 13, 12, 15, 16, 17, 18, 19]), (355, [0, 2, 1, 3, 6, 7, 4, 5, 8, 9, 10, 14, 15, 16, 17, 11, 12, 13, 18, 19]), (355, [0, 2, 1, 3, 6, 7, 4, 5, 8, 9, 10, 14, 15, 17, 16, 11, 12, 13, 18, 19]), (355, [0, 2, 1, 3, 6, 7, 4, 5, 8, 9, 10, 15, 14, 16, 17, 11, 12, 13, 18, 19]), (355, [0, 2, 1, 3, 6, 7, 4, 5, 8, 9, 10, 15, 14, 17, 16, 11, 12, 13, 18, 19])]),
  (9, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 10], [1, 11, 12], [1, 13, 14], [2, 15, 16], [2, 17, 18], [3, 9, 10], [8], [3, 8], [4], [4], [5], [5], [6], [6], [7], [7], []]), []),
  (9, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 10], [1, 9, 11], [1, 12, 13], [2, 14, 15], [2, 16, 17], [3, 9, 10], [4, 8], [3, 8], [4], [5], [5], [6], [6], [7], [7], [], []]), [(319, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 18, 10, 11, 12, 13, 15, 14, 16, 17])]),
  (9, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 10], [1, 9, 11], [1, 12, 13], [2, 14, 15], [2, 16, 17], [3, 9, 18], [4, 8], [3], [4], [5], [5], [6], [6], [7], [7], [8], []]), [(320, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 19, 10, 11, 12, 13, 15, 14, 16, 17, 18]), (321, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15, 16, 17, 18]), (322, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11, 13, 14, 15, 16, 17, 18]), (322, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 10, 11, 12, 14, 15, 16, 17, 18]), (323, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 10, 11, 12, 13, 15, 16, 17, 18]), (323, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 10, 11, 12, 13, 14, 16, 17, 18]), (323, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 16, 10, 11, 12, 13, 17, 14, 15, 18]), (323, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 17, 10, 11, 12, 13, 16, 14, 15, 18]), (324, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 18, 10, 11, 12, 13, 15, 14, 16, 17])]),
  (9, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 10], [1, 9, 11], [1, 12, 13], [2, 14, 15], [2, 16, 17], [3, 9, 12], [4, 8], [3], [4], [5, 8], [5], [6], [6], [7], [7], [], []]), [(325, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 18, 10, 11, 12, 13, 15, 14, 16, 17]), (326, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15, 16, 17]), (327, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11, 13, 14, 15, 16, 17]), (328, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 10, 11, 12, 14, 15, 16, 17]), (329, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 10, 11, 12, 13, 15, 16, 17]), (329, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 10, 11, 12, 13, 14, 16, 17]), (329, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 16, 10, 11, 12, 13, 17, 14, 15]), (329, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 17, 10, 11, 12, 13, 16, 14, 15])]),
  (9, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 12, 13], [1, 14, 15], [2, 16, 17], [2, 8, 10], [7, 9, 18], [8], [3, 7], [3], [4], [4], [5], [5], [6], [6], [8], []]), [(356, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 18, 10, 11, 12, 13, 15, 14, 16, 17, 19]), (357, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 18, 10, 11, 12, 13, 15, 14, 16, 17, 19]), (358, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 18, 10, 11, 12, 13, 15, 14, 16, 17]), (357, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 18, 10, 11, 12, 13, 15, 14, 17, 16, 19]), (358, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 18, 10, 11, 12, 13, 15, 14, 17, 16]), (359, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 18, 10, 11, 12, 13, 15, 14, 16, 17, 19])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 11], [1, 12, 13], [1, 14, 15], [2, 16, 17], [2, 8, 9], [7, 9, 10], [3, 7, 8], [8], [3], [4], [4], [5], [5], [6], [6], [], []]), [(360, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (9, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 12, 13], [1, 14, 15], [2, 16, 17], [2, 8, 10], [7, 9, 11], [8], [3, 7], [3, 8], [4], [4], [5], [5], [6], [6], [], []]), [(361, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15, 16, 17, 18, 19]), (362, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18, 10, 12, 13, 15, 14, 16, 17])]),
  (9, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 11, 12], [1, 13, 14], [1, 15, 16], [2, 7, 10], [6, 8, 9], [7, 17, 18], [7], [2, 6], [3], [3], [4], [4], [5], [5], [8], [8], []]), []),
  (9, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 11, 12], [1, 13, 14], [1, 15, 16], [2, 7, 10], [6, 8, 9], [7, 9, 17], [7, 8], [2, 6], [3], [3], [4], [4], [5], [5], [8], [], []]), [(330, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18])]),
  (9, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 11, 12], [1, 13, 14], [1, 15, 16], [2, 7, 11], [6, 8, 9], [7, 17, 18], [7], [2], [3, 6], [3], [4], [4], [5], [5], [8], [8], []]), [(363, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 19, 10, 11, 12, 13, 14, 15, 16, 17, 18])]),
  (9, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 11, 12], [1, 13, 14], [1, 15, 16], [2, 7, 11], [6, 8, 9], [7, 12, 17], [7], [2], [3, 6], [3, 8], [4], [4], [5], [5], [8], [], []]), [(363, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 17, 10, 11, 12, 13, 14, 15, 16, 18, 19])]),
  (9, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 11, 12], [1, 13, 14], [1, 15, 16], [2, 7, 11], [6, 8, 9], [7, 9, 17], [7, 8], [2], [3, 6], [3], [4], [4], [5], [5], [8], [], []]), [(331, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 16, 15, 17, 18])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 8, 11], [1, 12, 13], [1, 14, 15], [2, 7, 8], [6, 8, 9], [3, 6, 7], [7, 16, 17], [2], [3], [4], [4], [5], [5], [9], [9], [], []]), [(360, [0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11, 12, 13, 14, 15, 18, 19, 16, 17]), (364, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 11, 12, 13, 15, 14, 16, 17]), (365, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16, 17]), (365, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16, 17]), (365, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 14, 11, 15, 12, 13, 16, 17]), (365, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 15, 11, 14, 12, 13, 16, 17]), (366, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]), (367, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]), (367, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 14, 16, 17]), (366, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18]), (367, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17]), (367, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 15, 14, 16, 17]), (366, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 14, 15, 12, 13, 16, 17, 18]), (366, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 15, 14, 12, 13, 16, 17, 18])]),
  (9, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 11, 12], [1, 13, 14], [2, 11, 15], [2, 8, 9], [7, 16, 17], [3, 7], [3], [4, 6], [4], [5], [5], [6], [8], [8], [], []]), [(276, [2, 0, 7, 6, 1, 3, 9, 8, 5, 4, 18, 11, 15, 10, 16, 17, 13, 14, 12]), (332, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]), (314, [2, 7, 0, 6, 8, 9, 3, 11, 1, 4, 5, 10, 15, 16, 17, 12, 13, 14]), (279, [2, 0, 7, 6, 1, 3, 9, 8, 4, 5, 13, 11, 15, 10, 16, 17, 12, 14]), (279, [2, 0, 7, 6, 1, 3, 9, 8, 4, 5, 14, 11, 15, 10, 16, 17, 12, 13])]),
  (10, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 11], [1, 12, 13], [1, 14, 15], [2, 12, 16], [2, 8, 9], [7, 9, 10], [3, 7, 8], [8], [3], [4, 6], [4], [5], [5], [6], [], [], []]), [(366, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11, 12, 13, 14, 15, 17, 18, 16])])]

private def entries13 : Array Entry := #[
  (9, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 11, 12], [1, 13, 14], [2, 11, 15], [2, 8, 10], [7, 9, 16], [3, 8], [3, 7], [4, 6], [4], [5], [5], [6], [8], [], [], []]), [(333, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 10, 11, 12, 13, 14, 15, 17]), (334, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 10, 11, 12, 13, 14, 15])]),
  (10, (18, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 10, 11], [2, 12, 13], [3, 7, 8], [3, 6, 9], [6, 14, 15], [7, 16, 17], [4], [4], [5], [5], [8], [8], [9], [9], [], []]), [(368, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (369, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]), (370, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16, 17, 18]), (370, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16, 17, 18])]),
  (10, (17, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 11, 12], [2, 13, 14], [3, 7, 8], [3, 6, 9], [6, 10, 15], [7, 10, 16], [8, 9], [4], [4], [5], [5], [8], [9], [], [], []]), [(335, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 11, 12, 13, 14, 16, 17]), (336, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 11, 12, 13, 14, 16]), (336, [0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 16, 11, 12, 13, 14, 15])]),
  (10, (18, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 11], [1, 7, 12], [2, 10, 13], [3, 7, 8], [4, 6, 9], [6, 14, 15], [7, 16, 17], [5], [3], [4], [5], [8], [8], [9], [9], [], []]), [(371, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16, 17, 18, 19]), (372, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16, 17, 18]), (372, [1, 0, 2, 4, 3, 5, 7, 6, 9, 8, 10, 13, 12, 11, 16, 17, 14, 15, 18]), (373, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16, 17, 18])]),
  (10, (17, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 11], [1, 7, 12], [2, 13, 14], [3, 7, 8], [4, 6, 9], [6, 10, 15], [7, 10, 16], [8, 9], [3], [4], [5], [5], [8], [9], [], [], []]), [(337, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 11, 12, 13, 14, 16, 17]), (338, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 11, 12, 13, 14, 16]), (338, [1, 0, 2, 4, 3, 5, 7, 6, 9, 8, 10, 16, 12, 11, 13, 14, 15])]),
  (10, (17, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 10], [1, 11, 12], [2, 7, 10], [3, 7, 8], [5, 6, 9], [6, 13, 14], [7, 15, 16], [3, 5], [4], [4], [8], [8], [9], [9], [], [], []]), [(287, [6, 7, 3, 8, 9, 5, 10, 0, 1, 2, 4, 11, 13, 14, 15, 16, 17, 12]), (288, [6, 7, 3, 8, 9, 5, 10, 0, 1, 2, 4, 11, 13, 14, 15, 16, 12]), (288, [6, 7, 3, 8, 9, 5, 10, 0, 1, 2, 4, 12, 13, 14, 15, 16, 11])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 5, 8], [1, 4, 12], [2, 7, 9], [2, 6, 13], [4, 14, 15], [6, 16, 17], [3], [3], [5], [7], [8], [8], [9], [9], [], []]), [(374, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (375, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 11, 12, 13, 15, 14, 16, 17]), (376, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 11, 12, 13, 15, 14, 16, 17]), (376, [0, 2, 1, 3, 6, 7, 4, 5, 9, 8, 10, 18, 11, 13, 12, 17, 16, 14, 15])]),
  (10, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 5, 8], [1, 4, 12], [2, 7, 9], [2, 6, 13], [4, 14, 15], [6, 10, 16], [3, 9], [3], [5], [7], [8], [8], [9], [], [], []]), [(339, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16, 17]), (340, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16])]),
  (10, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 5, 8], [1, 4, 12], [2, 7, 13], [2, 6, 14], [4, 9, 10], [8, 15, 16], [3, 8], [3], [5], [6], [7], [9], [9], [], [], []]), [(341, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 16, 15, 17]), (342, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 16, 15])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 11], [0, 7, 12], [1, 5, 10], [1, 4, 13], [2, 7, 8], [3, 6, 9], [6, 14, 15], [7, 16, 17], [4], [2], [3], [5], [8], [8], [9], [9], [], []]), [(377, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16, 17, 18, 19]), (378, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16, 17, 18]), (379, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16, 17]), (378, [0, 1, 3, 2, 4, 5, 7, 6, 9, 8, 10, 13, 12, 11, 16, 17, 14, 15, 18])]),
  (10, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 11], [1, 5, 12], [1, 4, 13], [2, 7, 8], [3, 6, 9], [6, 14, 15], [7, 10, 16], [2, 9], [3], [4], [5], [8], [8], [9], [], [], []]), [(343, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16, 17]), (344, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 7, 11], [1, 12, 13], [1, 6, 7], [2, 5, 14], [3, 5, 15], [2, 9, 10], [8, 16, 17], [8], [3], [4], [4], [6], [7], [9], [9], [], []]), [(380, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16, 17, 18, 19])]),
  (10, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 7, 11], [1, 12, 13], [1, 6, 7], [2, 5, 14], [3, 5, 15], [2, 9, 10], [8, 10, 16], [8, 9], [3], [4], [4], [6], [7], [9], [], [], []]), [(343, [2, 8, 0, 6, 9, 10, 1, 5, 4, 7, 3, 16, 14, 17, 12, 13, 15, 11])]),
  (10, (18, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 11], [1, 12, 13], [2, 14, 15], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 16, 17], [8], [3], [4], [4], [5], [5], [9], [9], [], []]), [(381, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16, 17, 18, 19]), (382, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 11, 12, 13, 15, 14, 16, 17]), (383, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 11, 12, 13, 15, 14, 17, 18]), (383, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 11, 12, 13, 15, 14, 16, 18])]),
  (10, (17, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 11], [1, 12, 13], [2, 14, 15], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 11, 16], [8], [3, 9], [4], [4], [5], [5], [9], [], [], []]), [(382, [0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9, 16, 11, 12, 13, 15, 14, 17, 18]), (384, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 12, 13, 15, 14, 17])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 5, 8], [1, 4, 13], [2, 14, 15], [2, 8, 10], [4, 7, 9], [8, 16, 17], [7], [3], [3], [5], [6], [6], [9], [9], [], []]), [(385, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16, 17, 18, 19]), (386, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 11, 12, 13, 14, 16, 17, 18]), (386, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 11, 12, 13, 15, 16, 17, 18]), (387, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 11, 12, 13, 15, 14, 16, 18]), (387, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 11, 12, 13, 15, 14, 17, 18])])]

private def entries14 : Array Entry := #[
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 11], [0, 12, 13], [1, 5, 8], [1, 4, 9], [2, 7, 8], [6, 14, 15], [4, 6, 16], [5, 10, 17], [9], [2], [3], [3], [7], [7], [8], [9], [], []]), [(388, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (389, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 11, 12, 13, 15, 14, 16, 18]), (390, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 11, 12, 13, 15, 14, 16, 18])]),
  (10, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 11], [0, 10, 12], [1, 5, 8], [1, 4, 9], [2, 7, 8], [6, 13, 14], [4, 6, 15], [5, 10, 16], [3, 9], [2], [3], [7], [7], [8], [9], [], [], []]), [(345, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 11, 12, 13, 14, 15, 16])]),
  (10, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 11], [0, 12, 13], [1, 5, 8], [1, 4, 9], [2, 7, 8], [6, 14, 15], [4, 6, 12], [5, 10, 16], [9], [2], [3, 8], [3], [7], [7], [9], [], [], []]), [(391, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 11, 12, 13, 15, 14, 17, 18]), (392, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 11, 12, 13, 15, 14, 17])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 11, 12], [1, 13, 14], [1, 6, 7], [2, 5, 8], [5, 15, 16], [2, 6, 9], [8, 10, 17], [9], [3], [3], [4], [4], [7], [7], [9], [], []]), [(393, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 11, 12, 13, 14, 15, 16, 18, 19]), (394, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 11, 12, 13, 14, 15, 16, 18])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 12, 13], [1, 14, 15], [2, 7, 8], [2, 6, 10], [3, 6, 9], [8, 16, 17], [7], [3], [4], [4], [5], [5], [9], [9], [], []]), [(395, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 11, 12, 13, 15, 14, 17, 18, 19]), (396, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 11, 12, 13, 15, 14, 16, 17])]),
  (11, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 5, 10], [1, 4, 12], [2, 7, 11], [2, 6, 8], [3, 7, 9], [3, 8, 13], [4, 14, 15], [6], [5], [9], [10], [10], [], [], [], []]), [(397, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17])]),
  (11, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 5, 10], [1, 4, 12], [2, 7, 8], [2, 6, 9], [3, 6, 11], [3, 7, 13], [4, 14, 15], [8], [5], [9], [10], [10], [], [], [], []]), [(398, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17])]),
  (11, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 8], [1, 9, 11], [1, 6, 7], [2, 5, 12], [3, 5, 8], [3, 7, 9], [4, 8, 13], [2, 14, 15], [4], [6], [9], [10], [10], [], [], [], []]), [(399, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17])]),
  (10, (17, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 11], [1, 12, 13], [2, 7, 11], [3, 8, 9], [5, 14, 15], [6, 9, 10], [6, 8, 16], [8], [3, 5], [4], [4], [7], [7], [9], [], [], []]), [(400, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 11, 12, 13, 15, 14, 17, 18])]),
  (10, (17, #[[1, 2, 3], [0, 4, 5], [0, 7, 10], [0, 11, 12], [1, 5, 6], [1, 4, 10], [4, 8, 9], [2, 13, 14], [6, 9, 15], [6, 8, 16], [2, 5], [3], [3], [7], [7], [8], [9], [], [], []]), [(346, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 11, 12, 13, 14, 15, 16]), (347, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]), (347, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16])]),
  (10, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 11], [1, 8, 10], [1, 6, 12], [2, 5, 13], [2, 14, 15], [4, 9, 10], [3, 8, 16], [4, 8], [3], [5], [6], [7], [7], [9], [], [], []]), [(348, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16, 17]), (349, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16])]),
  (10, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 11], [1, 8, 10], [1, 6, 12], [2, 5, 13], [2, 14, 15], [4, 9, 10], [3, 8, 12], [4, 8], [3], [5, 9], [6], [7], [7], [], [], [], []]), [(350, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 11, 12, 13, 15, 14])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 13, 14], [1, 6, 9], [2, 5, 15], [2, 8, 9], [7, 16, 17], [5, 7, 10], [9], [3], [3], [4], [4], [6], [8], [8], [], []]), [(401, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (10, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 12, 13], [1, 6, 9], [2, 5, 14], [2, 8, 9], [7, 15, 16], [5, 7, 10], [3, 9], [3], [4], [4], [6], [8], [8], [], [], []]), [(351, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 9, 11], [1, 7, 12], [1, 13, 14], [2, 7, 9], [4, 6, 8], [7, 15, 16], [3, 6, 17], [2], [3], [4], [5], [5], [8], [8], [9], [], []]), [(402, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18, 19]), (403, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 11, 12, 13, 14, 15, 16, 18]), (404, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18]), (403, [6, 7, 2, 9, 4, 8, 0, 1, 5, 3, 10, 11, 17, 12, 15, 16, 13, 14, 18])]),
  (10, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 11], [0, 9, 12], [1, 7, 13], [1, 10, 14], [2, 7, 9], [4, 6, 8], [7, 15, 16], [3, 6, 14], [5], [2], [3], [4], [5, 9], [8], [8], [], [], []]), [(405, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18]), (406, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 16, 15, 17])])]

private def entries15 : Array Entry := #[
  (11, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 9], [0, 8, 10], [1, 7, 12], [1, 13, 14], [2, 7, 8], [4, 6, 8], [3, 6, 7], [2, 10, 11], [3, 9, 15], [9], [4], [5], [5], [10], [], [], [], []]), [(399, [2, 0, 9, 6, 1, 3, 10, 8, 7, 4, 11, 5, 15, 12, 16, 17, 13, 14])]),
  (11, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 13, 14], [1, 5, 7], [1, 4, 8], [2, 7, 8], [4, 6, 9], [5, 6, 10], [7, 10, 11], [8, 9, 15], [9], [2], [3], [3], [10], [], [], [], []]), [(407, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 12, 13, 14, 16, 17])]),
  (10, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 8, 11], [1, 12, 13], [2, 14, 15], [2, 8, 9], [4, 7, 10], [3, 7, 16], [3, 8], [4], [5], [5], [6], [6], [9], [], [], []]), [(316, [2, 0, 7, 6, 1, 3, 9, 8, 4, 10, 5, 16, 14, 15, 11, 17, 12, 13])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 8, 11], [1, 12, 13], [2, 14, 15], [2, 8, 16], [4, 7, 9], [3, 8, 17], [3], [4], [5], [5], [6], [6], [7], [9], [], []]), [(408, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (10, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 8, 11], [1, 12, 13], [2, 14, 15], [2, 8, 16], [4, 7, 9], [3, 8, 10], [3, 9], [4], [5], [5], [6], [6], [7], [], [], []]), [(315, [0, 3, 1, 2, 9, 10, 5, 4, 8, 7, 6, 17, 12, 13, 11, 16, 14, 15])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 9], [1, 13, 14], [2, 15, 16], [2, 8, 10], [4, 7, 9], [4, 8, 17], [7], [3], [3], [5], [5], [6], [6], [9], [], []]), [(385, [1, 4, 0, 5, 8, 9, 3, 2, 7, 10, 6, 17, 13, 14, 11, 12, 18, 19, 15, 16]), (387, [1, 4, 0, 5, 8, 9, 3, 2, 7, 10, 6, 18, 13, 14, 17, 12, 11, 15, 16]), (387, [1, 4, 0, 5, 8, 9, 3, 2, 7, 10, 6, 18, 13, 14, 17, 12, 11, 16, 15])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 13], [1, 9, 14], [2, 15, 16], [2, 8, 17], [4, 7, 9], [5, 8, 10], [9], [3], [3], [4], [5], [6], [6], [7], [], []]), [(409, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 11, 12, 13, 14, 15, 16, 17, 19]), (410, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 16, 15, 17, 18])]),
  (10, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 12], [1, 9, 13], [2, 14, 15], [2, 8, 16], [4, 7, 9], [5, 8, 10], [3, 9], [3], [4], [5], [6], [6], [7], [], [], []]), [(352, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 11, 12, 13, 15, 14, 16])]),
  (10, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 9], [1, 13, 14], [2, 15, 16], [2, 8, 13], [4, 7, 9], [4, 8, 10], [9], [3], [3], [5, 7], [5], [6], [6], [], [], []]), [(411, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 11, 12, 13, 14, 15, 16, 18])]),
  (10, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 13], [1, 9, 10], [2, 14, 15], [2, 8, 9], [4, 7, 10], [5, 7, 16], [5, 8], [3], [3], [4], [6], [6], [9], [], [], []]), [(353, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 11, 12, 13, 15, 14, 16])]),
  (10, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 13], [1, 9, 10], [2, 14, 15], [2, 8, 9], [4, 7, 14], [5, 7, 16], [5], [3], [3], [4], [6, 8], [6], [9], [], [], []]), [(412, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16, 17, 18]), (413, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16, 17])]),
  (10, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 13], [1, 9, 10], [2, 14, 15], [2, 8, 9], [4, 7, 14], [5, 7, 10], [5, 9], [3], [3], [4], [6, 8], [6], [], [], [], []]), [(354, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 11, 12, 13, 14, 15])]),
  (10, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 11], [0, 8, 12], [1, 13, 14], [1, 15, 16], [2, 7, 12], [6, 8, 9], [3, 7, 9], [7, 8, 10], [9], [2], [3, 6], [4], [4], [5], [5], [], [], []]), [(414, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 16, 15, 17, 18])]),
  (10, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 11, 12], [1, 13, 14], [2, 11, 13], [2, 8, 10], [3, 7, 9], [3, 8, 15], [7], [4, 6], [4], [5, 6], [5], [9], [], [], [], []]), [(415, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 11, 12, 13, 14, 16, 17])]),
  (10, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 10], [1, 11, 12], [1, 13, 14], [2, 11, 13], [2, 8, 9], [3, 7, 9], [7, 8, 15], [3], [4, 6], [4], [5, 6], [5], [9], [], [], [], []]), [(416, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 11, 12, 13, 14, 16, 17])]),
  (11, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 9], [1, 5, 11], [1, 4, 12], [2, 7, 8], [3, 6, 9], [6, 13, 14], [3, 7, 10], [2, 9, 15], [4], [5], [8], [8], [10], [], [], [], []]), [(398, [0, 1, 3, 2, 4, 5, 7, 9, 6, 10, 11, 8, 15, 12, 16, 17, 13, 14])])]

private def entries16 : Array Entry := #[
  (10, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 11], [1, 9, 10], [2, 12, 13], [3, 7, 8], [6, 14, 15], [6, 16, 17], [4, 18, 19], [4], [3], [5], [5], [7], [7], [8], [8], [9], [9]]), []),
  (10, (19, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 11], [1, 9, 10], [2, 12, 13], [3, 7, 8], [6, 14, 15], [6, 16, 17], [4, 11, 18], [4], [3, 9], [5], [5], [7], [7], [8], [8], [9], []]), [(473, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16, 17, 18, 19]), (473, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16, 17, 18, 19])]),
  (10, (19, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 11], [1, 9, 10], [2, 12, 13], [3, 7, 8], [6, 14, 15], [6, 16, 17], [4, 10, 18], [4, 9], [3], [5], [5], [7], [7], [8], [8], [9], []]), [(417, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16, 17, 18, 19])]),
  (10, (19, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 11], [1, 9, 12], [2, 10, 13], [3, 7, 8], [6, 14, 15], [6, 16, 17], [4, 10, 18], [5, 9], [3], [4], [5], [7], [7], [8], [8], [9], []]), [(418, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16, 17, 18, 19])]),
  (10, (19, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 11], [1, 12, 13], [2, 7, 11], [3, 8, 9], [5, 10, 14], [6, 15, 16], [6, 17, 18], [7], [3, 5], [4], [4], [7], [8], [8], [9], [9], []]), [(474, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 11, 12, 13, 16, 15, 17, 18, 19])]),
  (11, (18, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 8], [1, 10, 11], [2, 7, 8], [3, 12, 13], [5, 8, 9], [3, 5, 7], [7, 14, 15], [4, 16, 17], [4], [6], [6], [9], [9], [10], [10], [], []]), [(475, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (11, (17, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 8], [1, 10, 11], [2, 7, 8], [3, 12, 13], [5, 8, 9], [3, 5, 7], [7, 14, 15], [4, 11, 16], [4, 10], [6], [6], [9], [9], [10], [], [], []]), [(419, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17])]),
  (11, (18, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 6, 8], [2, 6, 9], [3, 4, 5], [3, 10, 11], [4, 12, 13], [5, 14, 15], [7, 16, 17], [7], [8], [8], [9], [9], [10], [10], [], []]), [(476, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (11, (17, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 6, 8], [2, 6, 9], [3, 4, 5], [3, 10, 11], [4, 12, 13], [5, 14, 15], [7, 11, 16], [7, 10], [8], [8], [9], [9], [10], [], [], []]), [(420, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 12, 13, 15, 14, 17])]),
  (10, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 5, 8], [1, 4, 13], [2, 14, 15], [2, 16, 17], [4, 9, 10], [8, 18, 19], [8], [3], [3], [5], [6], [6], [7], [7], [9], [9]]), []),
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 5, 8], [1, 4, 13], [2, 14, 15], [2, 16, 17], [4, 9, 10], [8, 13, 18], [8], [3], [3], [5, 9], [6], [6], [7], [7], [9], []]), []),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 5, 8], [1, 4, 10], [2, 13, 14], [2, 15, 16], [4, 9, 17], [8, 10, 17], [5, 9], [3], [3], [6], [6], [7], [7], [8, 9], [], []]), [(421, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 11, 12, 13, 14, 15, 16, 17])]),
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 5, 8], [1, 4, 13], [2, 14, 15], [2, 16, 17], [4, 9, 10], [8, 10, 18], [8, 9], [3], [3], [5], [6], [6], [7], [7], [9], []]), [(422, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16, 17, 18, 19]), (423, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16, 17, 18])]),
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 5, 8], [1, 4, 12], [2, 13, 14], [2, 15, 16], [4, 9, 10], [8, 17, 18], [3, 8], [3], [5], [6], [6], [7], [7], [9], [9], []]), [(424, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 16, 15, 17, 18, 19]), (425, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 16, 15, 17, 18])]),
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 5, 8], [1, 4, 10], [2, 13, 14], [2, 9, 11], [4, 15, 16], [7, 17, 18], [5], [3, 7], [3], [6], [6], [8], [8], [9], [9], []]), [(477, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 11, 12, 13, 14, 15, 16, 17, 18]), (478, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (478, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18, 19])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 5, 8], [1, 4, 12], [2, 13, 14], [2, 9, 10], [4, 15, 16], [7, 10, 17], [3, 7, 9], [3], [5], [6], [6], [8], [8], [9], [], []]), [(479, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18, 19]), (480, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 14, 15, 16, 17])])]

private def entries17 : Array Entry := #[
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 5, 8], [1, 4, 12], [2, 13, 14], [2, 9, 10], [4, 15, 16], [7, 11, 17], [3, 7], [3, 9], [5], [6], [6], [8], [8], [9], [], []]), [(426, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 16, 15, 17, 18])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 5, 8], [1, 4, 12], [2, 13, 14], [2, 11, 15], [4, 9, 10], [8, 16, 17], [3, 8], [3, 7], [5], [6], [6], [7], [9], [9], [], []]), [(427, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16, 17, 18]), (428, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 11, 12, 13, 14, 16, 17])]),
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 7, 10], [0, 11, 12], [1, 5, 6], [1, 4, 10], [4, 8, 9], [2, 13, 14], [6, 15, 16], [6, 17, 18], [2, 5], [3], [3], [7], [7], [8], [8], [9], [9], []]), [(429, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 11, 12, 13, 14, 15, 16, 17, 18]), (430, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18]), (430, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 16, 15, 17, 18])]),
  (10, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 9], [1, 6, 13], [2, 5, 10], [2, 14, 15], [4, 16, 17], [4, 18, 19], [6], [3], [3], [5], [7], [7], [8], [8], [9], [9]]), []),
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 9], [1, 6, 13], [2, 5, 10], [2, 14, 15], [4, 16, 17], [4, 11, 18], [6], [3, 9], [3], [5], [7], [7], [8], [8], [9], []]), [(481, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 11, 12, 13, 15, 14, 16, 17, 19])]),
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 9], [1, 6, 13], [2, 5, 10], [2, 14, 15], [4, 16, 17], [4, 10, 18], [6, 9], [3], [3], [5], [7], [7], [8], [8], [9], []]), [(431, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 11, 12, 13, 15, 14, 16, 17, 18]), (432, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16, 17, 18]), (432, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 9], [1, 6, 13], [2, 5, 10], [2, 14, 15], [4, 11, 16], [4, 12, 17], [6], [3, 8], [3, 9], [5], [7], [7], [8], [9], [], []]), [(482, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16, 17, 18, 19])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 9], [1, 6, 13], [2, 5, 10], [2, 14, 15], [4, 11, 16], [4, 10, 17], [6, 9], [3, 8], [3], [5], [7], [7], [8], [9], [], []]), [(433, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 11, 12, 13, 15, 14, 16, 17]), (434, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17])]),
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 13], [1, 6, 14], [2, 5, 10], [2, 15, 16], [4, 9, 13], [8, 17, 18], [6], [3], [3], [4, 8], [5], [7], [7], [9], [9], []]), [(483, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 11, 12, 13, 14, 15, 16, 17, 18]), (483, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 12, 11, 13, 14, 15, 16, 17, 18])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 13], [1, 6, 14], [2, 5, 15], [2, 16, 17], [4, 9, 13], [8, 10, 14], [9], [3], [3], [4, 8], [5, 9], [6], [7], [7], [], []]), [(484, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16, 17, 18, 19])]),
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 13], [1, 6, 14], [2, 5, 10], [2, 15, 16], [4, 9, 10], [8, 17, 18], [6, 8], [3], [3], [4], [5], [7], [7], [9], [9], []]), [(435, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 11, 12, 13, 14, 15, 16, 18, 19]), (436, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 16, 15, 17, 18]), (436, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 13], [1, 6, 10], [2, 5, 14], [2, 15, 16], [4, 9, 14], [8, 10, 17], [5, 9], [3], [3], [4], [6, 8], [7], [7], [9], [], []]), [(437, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 11, 12, 13, 14, 15, 16, 17]), (438, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 11, 12, 13, 14, 15, 16])]),
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 10], [1, 6, 13], [2, 5, 14], [2, 9, 10], [4, 15, 16], [7, 17, 18], [4, 7], [3], [3], [5], [6], [8], [8], [9], [9], []]), [(402, [1, 4, 0, 5, 10, 8, 2, 7, 9, 6, 3, 13, 19, 15, 16, 18, 17, 14, 11, 12]), (404, [1, 4, 0, 5, 10, 8, 2, 7, 9, 6, 3, 13, 11, 15, 16, 18, 17, 14, 12]), (404, [1, 4, 0, 5, 10, 8, 2, 7, 9, 6, 3, 13, 12, 15, 16, 18, 17, 14, 11])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 13], [1, 6, 14], [2, 5, 15], [2, 9, 13], [4, 16, 17], [7, 10, 14], [9], [3], [3], [4, 7], [5, 9], [6], [8], [8], [], []]), [(485, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 11, 12, 13, 14, 15, 17, 18, 19]), (486, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 11, 12, 13, 14, 15, 16, 17])]),
  (10, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 13], [1, 6, 14], [2, 5, 15], [2, 9, 13], [4, 10, 15], [7, 14, 16], [8], [3], [3], [4, 7], [5, 9], [6, 8], [9], [], [], []]), [(487, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 11, 12, 13, 14, 15, 17, 18])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 14, 15], [1, 6, 9], [2, 5, 16], [2, 8, 9], [7, 9, 10], [5, 7, 8], [8, 11, 17], [10], [3], [3], [4], [4], [6], [10], [], []]), [(488, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 12, 13, 15, 14, 16, 18, 19]), (489, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 12, 13, 15, 14, 16, 18])])]

private def entries18 : Array Entry := #[
  (11, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 14, 15], [1, 6, 9], [2, 5, 11], [2, 8, 9], [7, 9, 10], [5, 7, 8], [8, 11, 16], [6, 10], [3], [3], [4], [4], [10], [], [], []]), [(439, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 12, 13, 15, 14, 17])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 11, 12], [1, 7, 13], [1, 14, 15], [2, 7, 11], [4, 6, 8], [7, 9, 12], [8, 16, 17], [2], [3, 6], [3, 8], [4], [5], [5], [9], [9], [], []]), [(490, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 11, 12, 13, 15, 14, 17, 18, 19]), (491, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16, 17, 18])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 9], [0, 8, 10], [1, 7, 11], [1, 12, 13], [2, 7, 8], [4, 6, 8], [3, 6, 7], [2, 14, 15], [3, 16, 17], [4], [5], [5], [9], [9], [10], [10], [], []]), [(492, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 12, 13, 15, 16, 17, 18, 19]), (493, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 12, 13, 15, 16, 17, 18]), (493, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 13, 12, 15, 16, 17, 18])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 12], [1, 5, 10], [1, 4, 13], [2, 7, 11], [2, 6, 8], [3, 7, 9], [8, 14, 15], [4, 16, 17], [6], [3], [5], [9], [9], [10], [10], [], []]), [(494, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (495, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18])]),
  (11, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 12], [1, 5, 10], [1, 4, 13], [2, 7, 11], [2, 6, 8], [3, 7, 9], [8, 14, 15], [4, 12, 16], [6], [3, 10], [5], [9], [9], [10], [], [], []]), [(496, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 12], [1, 5, 13], [1, 4, 14], [2, 7, 8], [3, 6, 8], [6, 7, 9], [8, 15, 16], [2, 11, 17], [10], [3], [4], [5], [9], [9], [10], [], []]), [(497, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 16, 15, 17, 18, 19]), (498, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 14, 15, 16, 17])]),
  (11, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 11], [1, 5, 12], [1, 4, 13], [2, 7, 8], [3, 6, 8], [6, 7, 9], [8, 14, 15], [2, 11, 16], [3, 10], [4], [5], [9], [9], [10], [], [], []]), [(440, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 12, 13, 15, 14, 17])]),
  (11, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 12], [1, 5, 11], [1, 4, 13], [2, 7, 8], [3, 6, 8], [6, 7, 9], [8, 14, 15], [2, 11, 16], [4, 10], [3], [5], [9], [9], [10], [], [], []]), [(441, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 12, 13, 15, 14, 17])]),
  (11, (16, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 12], [1, 5, 11], [1, 4, 13], [2, 7, 8], [3, 6, 8], [6, 7, 9], [8, 14, 15], [2, 11, 13], [4, 10], [3], [5, 10], [9], [9], [], [], [], []]), [(442, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 16])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 13, 14], [1, 5, 7], [1, 4, 8], [2, 7, 8], [4, 6, 9], [5, 6, 10], [7, 11, 15], [8, 16, 17], [9], [2], [3], [3], [9], [10], [10], [], []]), [(499, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 12, 13, 14, 16, 17, 18, 19]), (500, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 12, 13, 14, 16, 17, 18])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 7, 8], [1, 13, 14], [1, 6, 7], [2, 5, 15], [3, 5, 8], [3, 7, 9], [8, 10, 11], [9, 16, 17], [9], [2], [4], [4], [6], [10], [10], [], []]), [(501, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (11, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 7, 8], [1, 13, 14], [1, 6, 7], [2, 5, 15], [3, 5, 8], [3, 7, 9], [8, 10, 11], [9, 11, 16], [9, 10], [2], [4], [4], [6], [10], [], [], []]), [(443, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17])]),
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 12], [1, 13, 14], [2, 15, 16], [2, 8, 11], [4, 7, 9], [8, 17, 18], [3], [3, 7], [4], [5], [5], [6], [6], [9], [9], []]), [(502, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 16, 15, 17, 18, 19]), (502, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 14, 13, 16, 15, 17, 18, 19]), (503, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16, 17, 18, 19]), (503, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 16, 15, 17, 18, 19])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 13], [1, 14, 15], [2, 16, 17], [2, 8, 11], [4, 7, 9], [8, 10, 12], [9], [3, 7], [3, 9], [4], [5], [5], [6], [6], [], []]), [(490, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 18, 11, 12, 13, 15, 14, 19, 16, 17])]),
  (10, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 12], [1, 13, 14], [2, 15, 16], [2, 8, 17], [4, 7, 9], [8, 18, 19], [3], [3], [4], [5], [5], [6], [6], [7], [9], [9]]), [(504, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 16, 15, 17, 18, 19]), (504, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 11, 12, 13, 16, 15, 17, 18, 19]), (504, [0, 2, 1, 3, 7, 6, 5, 4, 8, 9, 10, 15, 11, 17, 16, 14, 13, 12, 18, 19]), (504, [0, 2, 1, 3, 7, 6, 5, 4, 8, 9, 10, 16, 11, 17, 15, 14, 13, 12, 18, 19])]),
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 13], [1, 14, 15], [2, 16, 17], [2, 8, 18], [4, 7, 9], [8, 10, 11], [9], [3, 9], [3], [4], [5], [5], [6], [6], [7], []]), [])]

private def entries19 : Array Entry := #[
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 12], [1, 13, 14], [2, 15, 16], [2, 8, 13], [4, 7, 9], [8, 17, 18], [3], [3], [4], [5, 7], [5], [6], [6], [9], [9], []]), [(505, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 16, 15, 17, 18, 19]), (506, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]), (506, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18]), (507, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (507, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18, 19])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 13], [1, 14, 15], [2, 16, 17], [2, 8, 14], [4, 7, 9], [8, 10, 11], [9], [3, 9], [3], [4], [5, 7], [5], [6], [6], [], []]), [(508, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 11, 12, 13, 14, 16, 17, 18, 19])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 10], [1, 9, 11], [2, 14, 15], [2, 8, 9], [4, 7, 9], [5, 7, 8], [4, 16, 17], [5], [3], [3], [6], [6], [10], [10], [], []]), [(492, [1, 0, 4, 5, 2, 3, 8, 7, 9, 10, 11, 6, 16, 12, 13, 17, 18, 19, 14, 15])]),
  (11, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 10], [1, 9, 11], [2, 14, 15], [2, 8, 9], [4, 7, 9], [5, 7, 8], [4, 11, 16], [5, 10], [3], [3], [6], [6], [10], [], [], []]), [(444, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 12, 13, 15, 14, 17])]),
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 8, 11], [1, 12, 13], [1, 14, 15], [2, 7, 10], [6, 8, 9], [3, 7, 16], [7, 17, 18], [2, 6], [3], [4], [4], [5], [5], [8], [9], [9], []]), [(424, [0, 2, 1, 3, 6, 10, 4, 5, 7, 9, 8, 19, 11, 12, 13, 15, 14, 17, 18, 16]), (445, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]), (446, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]), (446, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18]), (446, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 14, 15, 12, 13, 16, 17, 18]), (446, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 15, 14, 12, 13, 16, 17, 18]), (425, [0, 2, 1, 3, 6, 10, 4, 5, 7, 9, 8, 16, 11, 12, 13, 15, 14, 17, 18])]),
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 11], [0, 8, 10], [1, 12, 13], [1, 14, 15], [2, 7, 10], [6, 8, 9], [3, 7, 16], [7, 17, 18], [3, 6], [2], [4], [4], [5], [5], [8], [9], [9], []]), [(447, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 11, 12, 13, 15, 14, 16, 17, 18]), (448, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16, 17, 18]), (448, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16, 17, 18]), (448, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 15, 11, 14, 12, 13, 16, 17, 18]), (448, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 14, 11, 15, 12, 13, 16, 17, 18])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 12], [1, 13, 14], [2, 12, 15], [2, 8, 10], [4, 7, 9], [8, 16, 17], [3, 7], [3], [4, 6], [5], [5], [6], [9], [9], [], []]), [(404, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11, 12, 13, 14, 17, 16, 18, 15]), (449, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]), (449, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 13, 15, 16, 17])]),
  (10, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 13], [1, 14, 15], [2, 13, 16], [2, 8, 11], [4, 7, 9], [8, 10, 12], [9], [3, 7], [3, 9], [4, 6], [5], [5], [6], [], [], []]), [(491, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 12, 11, 13, 14, 15, 17, 18, 16])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 10], [1, 11, 12], [1, 13, 14], [2, 11, 13], [2, 8, 15], [3, 7, 9], [8, 16, 17], [3], [4, 6], [4], [5, 6], [5], [7], [9], [9], [], []]), [(509, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16, 17, 18, 19]), (510, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 11, 12, 13, 14, 16, 17, 18])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 7, 12], [1, 9, 13], [1, 6, 7], [2, 5, 14], [3, 5, 11], [2, 9, 10], [4, 8, 15], [8, 16, 17], [7], [3], [4], [6], [9], [10], [10], [], []]), [(511, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18, 19]), (512, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 14, 15, 16, 17])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 7, 12], [1, 13, 14], [1, 6, 7], [2, 5, 11], [3, 5, 9], [2, 9, 10], [7, 8, 15], [8, 16, 17], [6], [3], [4], [4], [9], [10], [10], [], []]), [(513, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18, 19]), (514, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18]), (514, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 12, 13, 15, 16, 17, 18])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 5, 8], [1, 4, 11], [2, 12, 13], [2, 8, 14], [4, 7, 9], [3, 8, 15], [3, 16, 17], [5], [6], [6], [7], [9], [10], [10], [], []]), [(515, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 14, 15, 16, 17, 19])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 10], [1, 6, 9], [2, 5, 11], [2, 8, 9], [4, 7, 14], [5, 7, 15], [4, 16, 17], [6], [3], [3], [8], [9], [10], [10], [], []]), [(513, [5, 6, 1, 9, 11, 2, 0, 7, 4, 8, 10, 3, 18, 15, 19, 14, 16, 17, 12, 13]), (514, [5, 6, 1, 9, 11, 2, 0, 7, 4, 8, 10, 3, 12, 15, 18, 14, 16, 17, 13]), (514, [5, 6, 1, 9, 11, 2, 0, 7, 4, 8, 10, 3, 13, 15, 18, 14, 16, 17, 12])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 12, 13], [1, 14, 15], [2, 7, 8], [2, 6, 10], [3, 6, 9], [3, 8, 11], [7, 16, 17], [9], [4], [4], [5], [5], [10], [10], [], []]), [(516, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 12, 13, 15, 14, 17, 18, 19])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 12, 13], [1, 14, 15], [2, 7, 8], [2, 6, 9], [3, 6, 10], [3, 7, 11], [8, 16, 17], [9], [4], [4], [5], [5], [10], [10], [], []]), [(476, [2, 6, 7, 0, 8, 9, 3, 1, 10, 11, 4, 5, 16, 17, 18, 19, 12, 13, 14, 15])]),
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 12], [1, 13, 14], [2, 15, 16], [2, 17, 18], [3, 9, 11], [4, 8, 10], [9], [3, 8], [4], [5], [5], [6], [6], [7], [7], []]), [])]

private def entries20 : Array Entry := #[
  (10, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 12], [1, 13, 14], [2, 15, 16], [2, 17, 18], [3, 9, 19], [4, 8, 10], [9], [3], [4], [5], [5], [6], [6], [7], [7], [8]]), []),
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 10], [1, 12, 13], [2, 14, 15], [2, 16, 17], [3, 9, 18], [4, 8, 10], [4, 9], [3], [5], [5], [6], [6], [7], [7], [8], []]), [(450, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 11, 12, 13, 15, 14, 16, 17, 18]), (451, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18])]),
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 12], [1, 10, 13], [2, 14, 15], [2, 16, 17], [3, 9, 18], [4, 8, 10], [5, 9], [3], [4], [5], [6], [6], [7], [7], [8], []]), [(452, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 11, 12, 13, 15, 14, 16, 17, 18])]),
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 12], [1, 13, 14], [2, 10, 15], [2, 16, 17], [3, 9, 18], [4, 8, 10], [6, 9], [3], [4], [5], [5], [6], [7], [7], [8], []]), [(453, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 11, 12, 13, 14, 15, 16, 17, 18]), (454, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18])]),
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 12], [1, 13, 14], [2, 15, 16], [2, 17, 18], [3, 9, 10], [4, 8, 10], [8, 9], [3], [4], [5], [5], [6], [6], [7], [7], []]), [(455, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 11, 12, 13, 14, 15, 16, 17, 18])]),
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 12], [1, 13, 14], [2, 15, 16], [2, 17, 18], [3, 9, 13], [4, 8, 10], [9], [3], [4], [5, 8], [5], [6], [6], [7], [7], []]), [(517, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 11, 12, 13, 14, 15, 16, 17, 18])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 10], [1, 12, 13], [2, 14, 15], [2, 16, 17], [3, 9, 12], [4, 8, 10], [4, 9], [3], [5, 8], [5], [6], [6], [7], [7], [], []]), [(456, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 11, 12, 13, 15, 14, 16, 17])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 12], [1, 10, 13], [2, 14, 15], [2, 16, 17], [3, 9, 10], [4, 8, 10], [5, 8, 9], [3], [4], [5], [6], [6], [7], [7], [], []]), [(518, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 12, 13, 15, 16, 17, 18, 19]), (519, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 12, 13, 15, 16, 17, 18]), (520, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 12, 13, 15, 16, 17]), (520, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 12, 13, 15, 17, 16]), (519, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 12, 13, 14, 16, 17, 18]), (520, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 12, 13, 14, 16, 17]), (520, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 12, 13, 14, 17, 16]), (519, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 16, 12, 13, 17, 14, 15, 18]), (519, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 17, 12, 13, 16, 14, 15, 18])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 12], [1, 10, 13], [2, 14, 15], [2, 16, 17], [3, 9, 13], [4, 8, 10], [5, 9], [3], [4], [5, 8], [6], [6], [7], [7], [], []]), [(457, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 11, 12, 13, 15, 14, 16, 17])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 12], [1, 13, 14], [2, 10, 15], [2, 16, 17], [3, 9, 13], [4, 8, 10], [6, 9], [3], [4], [5, 8], [5], [6], [7], [7], [], []]), [(458, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 11, 12, 13, 14, 15, 16, 17]), (459, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 15, 16, 17])]),
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 11, 12], [1, 13, 14], [1, 15, 16], [2, 7, 10], [6, 8, 9], [7, 9, 17], [7, 8, 18], [2, 6], [3], [3], [4], [4], [5], [5], [8], [9], []]), [(422, [0, 2, 1, 3, 6, 10, 4, 5, 7, 8, 9, 19, 11, 12, 13, 14, 15, 16, 17, 18]), (460, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18]), (460, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 16, 15, 17, 18]), (461, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 11, 12, 13, 16, 15, 17, 18]), (461, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 11, 12, 14, 16, 15, 17, 18]), (461, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 16, 11, 12, 15, 14, 13, 17, 18]), (461, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 15, 11, 12, 16, 14, 13, 17, 18]), (423, [0, 2, 1, 3, 6, 10, 4, 5, 7, 9, 8, 17, 11, 12, 13, 14, 15, 16, 18]), (423, [0, 2, 1, 3, 6, 10, 4, 5, 7, 8, 9, 18, 11, 12, 13, 14, 15, 16, 17])]),
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 11], [0, 10, 12], [1, 13, 14], [1, 15, 16], [2, 7, 10], [6, 8, 9], [7, 9, 17], [7, 8, 18], [3, 6], [2], [3], [4], [4], [5], [5], [8], [9], []]), [(462, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 11, 12, 13, 14, 15, 16, 17, 18]), (463, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 16, 15, 17, 18]), (464, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 16, 15, 17, 18]), (464, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 14, 13, 16, 15, 17, 18]), (464, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 12, 11, 15, 16, 14, 13, 17, 18]), (464, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 12, 11, 16, 15, 14, 13, 17, 18])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 11, 12], [1, 13, 14], [2, 11, 15], [2, 8, 9], [7, 16, 17], [3, 7, 10], [3, 9], [4, 6], [4], [5], [5], [6], [8], [8], [], []]), [(465, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 11, 12, 13, 14, 15, 16, 17])]),
  (10, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 11], [1, 12, 13], [1, 14, 15], [2, 12, 16], [2, 8, 11], [7, 9, 10], [3, 8, 17], [8], [3, 7], [4, 6], [4], [5], [5], [6], [9], [], []]), [(521, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (10, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 11], [1, 12, 13], [1, 14, 15], [2, 12, 16], [2, 8, 11], [7, 9, 10], [3, 8, 10], [8, 9], [3, 7], [4, 6], [4], [5], [5], [6], [], [], []]), [(466, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 11, 12, 13, 15, 14, 16])]),
  (11, (18, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 12, 13], [2, 14, 15], [3, 7, 8], [3, 6, 9], [6, 10, 11], [7, 10, 16], [8, 9, 17], [8], [4], [4], [5], [5], [9], [10], [], []]), [(522, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 12, 13, 15, 14, 17, 18, 19]), (523, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 12, 13, 15, 14, 17, 18])])]

private def entries21 : Array Entry := #[
  (11, (17, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 12, 13], [2, 14, 15], [3, 7, 8], [3, 6, 9], [6, 10, 11], [7, 10, 16], [8, 9, 11], [8, 10], [4], [4], [5], [5], [9], [], [], []]), [(467, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 12, 13, 15, 14, 17])]),
  (11, (18, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 7, 13], [2, 14, 15], [3, 7, 8], [4, 6, 9], [6, 10, 11], [7, 10, 16], [8, 9, 17], [8], [3], [4], [5], [5], [9], [10], [], []]), [(524, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 12, 13, 15, 14, 17, 18, 19]), (525, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 12, 13, 15, 14, 17, 18])]),
  (11, (17, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 7, 13], [2, 14, 15], [3, 7, 8], [4, 6, 9], [6, 10, 11], [7, 10, 16], [8, 9, 11], [8, 10], [3], [4], [5], [5], [9], [], [], []]), [(468, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 12, 13, 15, 14, 17])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 5, 8], [1, 4, 13], [2, 7, 9], [2, 6, 11], [4, 14, 15], [6, 10, 16], [3, 9, 17], [7], [3], [5], [8], [8], [9], [10], [], []]), [(526, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (11, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 5, 8], [1, 4, 13], [2, 7, 9], [2, 6, 11], [4, 14, 15], [6, 10, 16], [3, 9, 11], [7, 10], [3], [5], [8], [8], [9], [], [], []]), [(469, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 5, 8], [1, 4, 11], [2, 7, 13], [2, 6, 14], [4, 9, 10], [8, 15, 16], [3, 8, 17], [5], [3], [6], [7], [9], [9], [10], [], []]), [(527, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 12, 13, 14, 15, 16, 18, 19]), (528, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 14, 15, 16, 17]), (528, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 14, 16, 15, 17])]),
  (11, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 5, 8], [1, 4, 11], [2, 7, 13], [2, 6, 14], [4, 9, 10], [8, 15, 16], [3, 8, 11], [5, 10], [3], [6], [7], [9], [9], [], [], []]), [(470, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 12, 13, 14, 15, 16]), (471, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 12, 13, 14, 16]), (471, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 12, 13, 14, 15])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 12], [1, 5, 11], [1, 4, 13], [2, 7, 8], [3, 6, 9], [6, 14, 15], [7, 10, 16], [2, 9, 17], [4], [3], [5], [8], [8], [9], [10], [], []]), [(529, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18, 19]), (530, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18])]),
  (11, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 12], [1, 5, 11], [1, 4, 13], [2, 7, 8], [3, 6, 9], [6, 14, 15], [7, 10, 16], [2, 9, 16], [4], [3], [5], [8], [8], [9, 10], [], [], []]), [(531, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 12, 13, 15, 14, 17, 18]), (532, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 12, 13, 15, 14, 16])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 10, 13], [1, 5, 8], [1, 4, 9], [2, 7, 8], [6, 14, 15], [4, 6, 16], [5, 10, 17], [3, 9, 11], [10], [2], [3], [7], [7], [8], [9], [], []]), [(533, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 12, 13, 15, 14, 17, 18, 19])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 7, 10], [0, 12, 13], [1, 5, 6], [1, 4, 10], [4, 8, 9], [2, 14, 15], [6, 9, 16], [6, 8, 17], [2, 5, 11], [10], [3], [3], [7], [7], [8], [9], [], []]), [(534, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 12, 13, 15, 14, 17, 18, 19])]),
  (11, (17, #[[1, 2, 3], [0, 4, 5], [0, 7, 10], [0, 11, 12], [1, 5, 6], [1, 4, 10], [4, 8, 9], [2, 13, 14], [6, 9, 15], [6, 8, 16], [2, 5, 11], [3, 10], [3], [7], [7], [8], [9], [], [], []]), [(443, [0, 2, 3, 1, 7, 10, 11, 5, 4, 6, 8, 9, 12, 13, 14, 17, 15, 16])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 12], [1, 8, 10], [1, 6, 13], [2, 5, 11], [2, 14, 15], [4, 9, 10], [3, 8, 16], [4, 8, 17], [6], [3], [5], [7], [7], [9], [10], [], []]), [(535, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (536, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 15, 14, 16, 17])]),
  (11, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 11], [1, 8, 10], [1, 6, 12], [2, 5, 13], [2, 14, 15], [4, 9, 10], [3, 8, 16], [4, 8, 11], [3, 10], [5], [6], [7], [7], [9], [], [], []]), [(472, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17])]),
  (11, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 12], [1, 8, 10], [1, 6, 13], [2, 5, 14], [2, 15, 16], [4, 9, 10], [3, 8, 13], [4, 8, 11], [10], [3], [5, 9], [6], [7], [7], [], [], []]), [(537, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 12, 13, 16, 15, 17, 18])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 12, 13], [1, 6, 9], [2, 5, 14], [2, 8, 9], [7, 15, 16], [5, 7, 10], [3, 9, 17], [3], [4], [4], [6], [8], [8], [10], [], []]), [(538, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 12, 13, 14, 16, 17, 18, 19]), (539, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 12, 13, 14, 16, 17, 18]), (539, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 12, 13, 14, 15, 17, 18])])]

private def entries22 : Array Entry := #[
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 8, 13], [1, 9, 14], [2, 15, 16], [2, 8, 17], [4, 7, 9], [5, 8, 10], [3, 9, 11], [10], [3], [4], [5], [6], [6], [7], [], []]), [(540, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 16, 15, 17, 18, 19]), (541, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 14, 15, 16, 17]), (542, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 14, 15, 16, 17])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 14], [1, 9, 10], [2, 15, 16], [2, 8, 9], [4, 7, 10], [5, 7, 17], [5, 8, 11], [10], [3], [3], [4], [6], [6], [9], [], []]), [(543, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 14, 15, 16, 17, 19])]),
  (11, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 14], [1, 9, 10], [2, 15, 16], [2, 8, 9], [4, 7, 15], [5, 7, 10], [5, 9, 11], [10], [3], [3], [4], [6, 8], [6], [], [], []]), [(544, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 12, 13, 15, 16, 17, 18])]),
  (10, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 11, 12], [1, 13, 14], [2, 10, 15], [2, 16, 17], [3, 18, 19], [3, 11, 13], [6], [4, 9], [4], [5, 9], [5], [6], [7], [7], [8], [8]]), [(582, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16, 17, 18, 19]), (582, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 17, 16, 18, 19])]),
  (10, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 13, 14], [1, 15, 16], [2, 17, 18], [2, 8, 11], [7, 9, 10], [8, 12, 19], [8], [3, 7], [3, 9], [4], [4], [5], [5], [6], [6], [9]]), []),
  (10, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 13, 14], [1, 15, 16], [2, 17, 18], [2, 8, 11], [7, 9, 10], [8, 17, 19], [8], [3, 7], [3], [4], [4], [5], [5], [6, 9], [6], [9]]), []),
  (10, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 13, 14], [1, 15, 16], [2, 17, 18], [2, 8, 11], [7, 9, 10], [8, 10, 17], [8, 9], [3, 7], [3], [4], [4], [5], [5], [6, 9], [6], []]), [(545, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 11, 12, 13, 14, 15, 16, 18, 19]), (546, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 11, 12, 13, 14, 15, 16, 18])]),
  (10, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 13, 14], [1, 15, 16], [2, 17, 18], [2, 8, 11], [7, 9, 10], [8, 10, 19], [8, 9], [3, 7], [3], [4], [4], [5], [5], [6], [6], [9]]), [(545, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 17, 11, 12, 13, 14, 15, 16, 18, 19]), (545, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 18, 11, 12, 13, 14, 15, 16, 17, 19])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 11], [1, 12, 13], [1, 14, 15], [2, 16, 17], [2, 8, 9], [7, 9, 10], [3, 7, 8], [8, 18, 19], [3], [4], [4], [5], [5], [6], [6], [10], [10]]), [(583, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 12, 13, 14, 15, 16, 18, 19]), (583, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 12, 13, 15, 14, 16, 18, 19]), (583, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 13, 12, 14, 15, 16, 18, 19]), (583, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 13, 12, 15, 14, 16, 18, 19])]),
  (10, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 12, 13], [1, 14, 15], [2, 16, 17], [2, 8, 11], [7, 9, 10], [8, 18, 19], [3, 8], [3, 7], [4], [4], [5], [5], [6], [6], [9], [9]]), [(547, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (547, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 16, 18, 19])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 13, 14], [1, 15, 16], [2, 17, 18], [2, 8, 12], [7, 9, 10], [8, 10, 11], [3, 8, 9], [9], [3, 7], [4], [4], [5], [5], [6], [6], []]), []),
  (10, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 11], [0, 12, 13], [1, 14, 15], [1, 16, 17], [2, 7, 12], [6, 8, 9], [7, 18, 19], [7, 10, 13], [9], [2], [3, 6], [3, 9], [4], [4], [5], [5], [8], [8]]), []),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 8, 12], [1, 13, 14], [1, 15, 16], [2, 7, 8], [6, 8, 9], [3, 6, 7], [7, 17, 18], [2, 11, 12], [10], [3, 10], [4], [4], [5], [5], [9], [9], []]), []),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 8, 12], [1, 11, 13], [1, 14, 15], [2, 7, 8], [6, 8, 9], [3, 6, 7], [7, 16, 17], [2, 11, 12], [4, 10], [3, 10], [4], [5], [5], [9], [9], [], []]), [(548, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 15, 14, 16, 17])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 8, 11], [1, 12, 13], [1, 14, 15], [2, 7, 8], [6, 8, 9], [3, 6, 7], [7, 16, 17], [2, 12, 18], [3], [4, 10], [4], [5], [5], [9], [9], [10], []]), [(584, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 14, 15, 16, 17, 19]), (584, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 15, 14, 16, 17, 19])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 8, 11], [1, 12, 13], [1, 14, 15], [2, 7, 8], [6, 8, 9], [3, 6, 7], [7, 16, 17], [2, 12, 14], [3], [4, 10], [4], [5, 10], [5], [9], [9], [], []]), [(583, [0, 1, 3, 2, 4, 5, 11, 8, 7, 6, 9, 10, 19, 12, 13, 14, 15, 18, 16, 17])])]

private def entries23 : Array Entry := #[
  (11, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 10, 11], [2, 12, 13], [3, 7, 8], [3, 6, 9], [6, 14, 15], [7, 16, 17], [4, 18, 19], [4], [5], [5], [8], [8], [9], [9], [10], [10]]), []),
  (11, (19, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 10, 11], [2, 12, 13], [3, 7, 8], [3, 6, 9], [6, 14, 15], [7, 16, 17], [4, 11, 18], [4, 10], [5], [5], [8], [8], [9], [9], [10], []]), [(549, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (11, (19, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 10, 12], [2, 11, 13], [3, 7, 8], [3, 6, 9], [6, 14, 15], [7, 16, 17], [4, 11, 18], [5, 10], [4], [5], [8], [8], [9], [9], [10], []]), [(550, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (11, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 7, 13], [2, 10, 11], [3, 7, 8], [4, 6, 9], [6, 14, 15], [7, 16, 17], [5, 18, 19], [5], [3], [4], [8], [8], [9], [9], [10], [10]]), []),
  (11, (19, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 7, 13], [2, 10, 11], [3, 7, 8], [4, 6, 9], [6, 14, 15], [7, 16, 17], [5, 12, 18], [5], [3, 10], [4], [8], [8], [9], [9], [10], []]), [(585, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (11, (19, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 7, 13], [2, 10, 11], [3, 7, 8], [4, 6, 9], [6, 14, 15], [7, 16, 17], [5, 11, 18], [5, 10], [3], [4], [8], [8], [9], [9], [10], []]), [(551, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 5, 8], [1, 4, 12], [2, 7, 9], [2, 6, 13], [4, 14, 15], [6, 16, 17], [3, 18, 19], [3], [5], [7], [8], [8], [9], [9], [10], [10]]), []),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 5, 8], [1, 4, 13], [2, 7, 9], [2, 6, 14], [4, 15, 16], [6, 17, 18], [3, 11, 12], [10], [3, 10], [5], [7], [8], [8], [9], [9], []]), []),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 5, 8], [1, 4, 13], [2, 7, 9], [2, 6, 14], [4, 15, 16], [6, 17, 18], [3, 11, 13], [10], [3], [5, 10], [7], [8], [8], [9], [9], []]), []),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 7, 13], [1, 5, 10], [1, 4, 11], [2, 7, 8], [3, 6, 9], [6, 14, 15], [7, 16, 17], [4, 18, 19], [5], [2], [3], [8], [8], [9], [9], [10], [10]]), [(586, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 7, 13], [1, 5, 10], [1, 4, 11], [2, 7, 8], [3, 6, 9], [6, 14, 15], [7, 16, 17], [4, 12, 18], [5], [2, 10], [3], [8], [8], [9], [9], [10], []]), [(587, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (588, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 7, 13], [1, 5, 10], [1, 4, 11], [2, 7, 8], [3, 6, 9], [6, 14, 15], [7, 16, 17], [4, 12, 13], [5], [2, 10], [3, 10], [8], [8], [9], [9], [], []]), [(586, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 7, 12], [1, 11, 13], [1, 6, 7], [2, 5, 14], [3, 5, 15], [2, 9, 10], [8, 16, 17], [8, 18, 19], [4], [3], [4], [6], [7], [9], [9], [10], [10]]), []),
  (11, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 11, 13], [2, 14, 15], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 16, 17], [8, 18, 19], [4], [3], [4], [5], [5], [9], [9], [10], [10]]), [(589, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18, 19]), (589, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 17, 16, 18, 19]), (589, [0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11, 13, 12, 14, 15, 18, 19, 16, 17]), (589, [0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11, 13, 12, 14, 15, 19, 18, 16, 17]), (590, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 12, 13, 15, 16, 17, 18, 19]), (590, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 12, 13, 15, 17, 16, 18, 19]), (590, [0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11, 14, 12, 13, 15, 18, 19, 16, 17]), (590, [0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11, 14, 12, 13, 15, 19, 18, 16, 17]), (590, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 12, 13, 14, 16, 17, 18, 19]), (590, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 12, 13, 14, 17, 16, 18, 19]), (590, [0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11, 15, 12, 13, 14, 18, 19, 16, 17]), (590, [0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11, 15, 12, 13, 14, 19, 18, 16, 17])]),
  (11, (19, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 13, 14], [2, 15, 16], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 17, 18], [8, 11, 12], [10], [3, 10], [4], [4], [5], [5], [9], [9], []]), [(591, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 13, 14, 15, 16, 17, 18])]),
  (11, (19, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 13, 14], [2, 15, 16], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 11, 17], [8, 11, 18], [9, 10], [3], [4], [4], [5], [5], [9], [10], []]), [(552, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18, 19]), (553, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18]), (554, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18]), (554, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 13, 16, 15, 17, 18]), (554, [0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 15, 16, 14, 13, 17, 18]), (554, [0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 16, 15, 14, 13, 17, 18]), (555, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18]), (555, [0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11, 12, 13, 14, 16, 15, 18, 17])])]

private def entries24 : Array Entry := #[
  (12, (18, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 11], [1, 13, 14], [2, 15, 16], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 11, 12], [8, 11, 17], [3, 9, 10], [9], [4], [4], [5], [5], [10], [], []]), [(592, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 13, 14, 15, 16, 18, 19])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 5, 8], [1, 4, 11], [2, 14, 15], [2, 8, 10], [4, 7, 9], [8, 16, 17], [7, 18, 19], [5], [3], [3], [6], [6], [9], [9], [10], [10]]), [(593, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (593, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 16, 18, 19]), (593, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18, 19]), (593, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 17, 16, 18, 19])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 5, 8], [1, 4, 14], [2, 11, 15], [2, 8, 10], [4, 7, 9], [8, 16, 17], [7, 15, 18], [6], [3], [3], [5], [6, 10], [9], [9], [10], []]), [(594, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 12, 13, 14, 15, 16, 17, 18]), (594, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 13, 12, 14, 15, 16, 17, 18]), (595, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 12, 13, 14, 16, 17, 18, 19]), (596, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 12, 13, 14, 15, 16, 18, 19])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 5, 8], [1, 4, 14], [2, 15, 16], [2, 8, 10], [4, 7, 9], [8, 11, 17], [7, 17, 18], [9], [3], [3], [5], [6], [6], [9, 10], [10], []]), [(597, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 12, 13, 14, 15, 16, 17, 18]), (598, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 14, 12, 13, 15, 16, 18, 19]), (599, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 12, 13, 16, 15, 17, 18, 19])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 11], [0, 12, 13], [1, 5, 8], [1, 4, 9], [2, 7, 8], [6, 14, 15], [4, 6, 16], [5, 10, 17], [9, 18, 19], [2], [3], [3], [7], [7], [8], [9], [10], [10]]), []),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 13, 14], [1, 5, 8], [1, 4, 9], [2, 7, 8], [6, 15, 16], [4, 6, 17], [5, 10, 11], [9, 17, 18], [9], [2], [3], [3], [7], [7], [8, 10], [10], []]), []),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 13, 14], [1, 5, 8], [1, 4, 9], [2, 7, 8], [6, 15, 16], [4, 6, 17], [5, 10, 11], [9, 11, 18], [9, 10], [2], [3], [3], [7], [7], [8], [10], []]), [(556, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18, 19])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 13, 14], [1, 5, 8], [1, 4, 9], [2, 7, 8], [6, 15, 16], [4, 6, 13], [5, 10, 11], [9, 17, 18], [9], [2], [3, 8], [3], [7], [7], [10], [10], []]), []),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 13, 14], [1, 5, 8], [1, 4, 9], [2, 7, 8], [6, 15, 16], [4, 6, 13], [5, 10, 11], [9, 11, 17], [9, 10], [2], [3, 8], [3], [7], [7], [10], [], []]), [(557, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 12, 13, 14, 15, 16, 18])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 12, 13], [1, 14, 15], [1, 6, 7], [2, 5, 8], [5, 16, 17], [2, 6, 9], [8, 10, 11], [9, 18, 19], [9], [3], [3], [4], [4], [7], [7], [10], [10]]), []),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 12, 13], [1, 14, 15], [1, 6, 7], [2, 5, 8], [5, 16, 17], [2, 6, 9], [8, 10, 11], [9, 11, 18], [9, 10], [3], [3], [4], [4], [7], [7], [10], []]), [(534, [0, 2, 1, 3, 8, 6, 9, 4, 10, 11, 5, 7, 18, 12, 13, 15, 14, 19, 16, 17])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 12], [1, 13, 14], [1, 15, 16], [2, 7, 8], [2, 6, 10], [3, 6, 9], [8, 11, 17], [7, 18, 19], [9], [3], [4], [4], [5], [5], [9], [10], [10]]), []),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 12], [1, 13, 14], [1, 15, 16], [2, 7, 8], [2, 6, 10], [3, 6, 9], [8, 17, 18], [7, 11, 12], [10], [3, 10], [4], [4], [5], [5], [9], [9], []]), []),
  (12, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 5, 10], [1, 4, 13], [2, 7, 11], [2, 6, 8], [3, 7, 9], [3, 8, 12], [4, 14, 15], [6, 16, 17], [9], [5], [10], [10], [11], [11], [], []]), [(600, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (12, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 5, 10], [1, 4, 13], [2, 7, 8], [2, 6, 9], [3, 6, 11], [3, 7, 12], [4, 14, 15], [8, 16, 17], [9], [5], [10], [10], [11], [11], [], []]), [(601, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (12, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 8], [1, 9, 11], [1, 6, 7], [2, 5, 12], [3, 5, 8], [3, 7, 9], [4, 8, 13], [2, 14, 15], [4, 16, 17], [6], [9], [10], [10], [11], [11], [], []]), [(602, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])])]

private def entries25 : Array Entry := #[
  (11, (19, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 13, 14], [2, 7, 12], [3, 8, 9], [5, 15, 16], [6, 9, 10], [6, 8, 11], [8, 17, 18], [9], [3, 5], [4], [4], [7], [7], [10], [10], []]), [(603, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18, 19]), (603, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 18, 17, 19])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 13, 14], [1, 6, 9], [2, 5, 15], [2, 8, 9], [7, 16, 17], [5, 7, 10], [9, 18, 19], [3], [3], [4], [4], [6], [8], [8], [10], [10]]), [(604, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (604, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 13, 15, 16, 17, 18, 19]), (605, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (605, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 16, 18, 19]), (605, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 13, 15, 16, 17, 18, 19]), (605, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 13, 15, 17, 16, 18, 19])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 9, 11], [1, 7, 12], [1, 13, 14], [2, 7, 9], [4, 6, 8], [7, 15, 16], [3, 6, 17], [2, 18, 19], [3], [4], [5], [5], [8], [8], [9], [10], [10]]), []),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 9, 12], [1, 7, 13], [1, 14, 15], [2, 7, 9], [4, 6, 8], [7, 16, 17], [3, 6, 11], [2, 12, 18], [9], [3, 10], [4], [5], [5], [8], [8], [10], []]), [(606, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18, 19]), (606, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 17, 16, 18, 19]), (607, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18, 19])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 9, 11], [1, 7, 12], [1, 13, 14], [2, 7, 9], [4, 6, 8], [7, 15, 16], [3, 6, 17], [2, 12, 18], [3], [4, 10], [5], [5], [8], [8], [9], [10], []]), [(608, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 12, 13, 14, 15, 16, 18, 19]), (608, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 12, 14, 13, 15, 16, 18, 19])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 11], [0, 9, 12], [1, 7, 13], [1, 10, 14], [2, 7, 9], [4, 6, 8], [7, 15, 16], [3, 6, 14], [5, 17, 18], [2], [3], [4], [5, 9], [8], [8], [10], [10], []]), [(609, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 12, 13, 14, 15, 16, 17, 18]), (610, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18, 19])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 9, 11], [1, 7, 13], [1, 10, 14], [2, 7, 9], [4, 6, 8], [7, 15, 16], [3, 6, 14], [5, 11, 17], [3, 10], [2], [4], [5, 9], [8], [8], [10], [], []]), [(558, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 12, 13, 14, 15, 16, 18]), (559, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 12, 13, 14, 15, 16])]),
  (12, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 13], [0, 14, 15], [1, 5, 7], [1, 4, 8], [2, 7, 8], [4, 6, 9], [5, 6, 10], [7, 10, 11], [8, 9, 12], [9, 16, 17], [10], [2], [3], [3], [11], [11], [], []]), [(611, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 8, 11], [1, 12, 13], [2, 14, 15], [2, 8, 16], [4, 7, 9], [3, 8, 17], [3, 18, 19], [4], [5], [5], [6], [6], [7], [9], [10], [10]]), [(612, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 12, 13, 14, 16, 17, 18, 19]), (612, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 12, 13, 15, 16, 17, 18, 19]), (612, [0, 1, 3, 2, 4, 5, 10, 9, 8, 7, 6, 11, 19, 12, 13, 18, 17, 16, 14, 15]), (612, [0, 1, 3, 2, 4, 5, 10, 9, 8, 7, 6, 11, 18, 12, 13, 19, 17, 16, 14, 15])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 14], [1, 9, 15], [2, 16, 17], [2, 8, 18], [4, 7, 9], [5, 8, 10], [9, 11, 19], [10], [3], [3], [4], [5], [6], [6], [7], [10]]), [(613, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 12, 13, 14, 15, 16, 17, 18])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 11], [1, 9, 14], [2, 15, 16], [2, 8, 17], [4, 7, 9], [5, 8, 10], [9, 11, 18], [4, 10], [3], [3], [5], [6], [6], [7], [10], []]), [(560, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 14, 15, 16, 17, 19]), (561, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 14, 15, 16, 17])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 9], [1, 14, 15], [2, 16, 17], [2, 8, 14], [4, 7, 9], [4, 8, 10], [9, 11, 18], [10], [3], [3], [5, 7], [5], [6], [6], [10], []]), [(614, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 14, 15, 16, 17, 19])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 11], [1, 9, 10], [2, 14, 15], [2, 8, 9], [4, 7, 14], [5, 7, 16], [5, 17, 18], [4], [3], [3], [6, 8], [6], [9], [10], [10], []]), [(612, [1, 0, 4, 5, 2, 3, 11, 8, 7, 9, 10, 6, 19, 12, 13, 15, 14, 16, 17, 18])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 11], [1, 9, 10], [2, 14, 15], [2, 8, 9], [4, 7, 14], [5, 7, 16], [5, 11, 17], [4, 10], [3], [3], [6, 8], [6], [9], [10], [], []]), [(562, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 12, 13, 14, 15, 16, 18])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 8, 11], [1, 13, 14], [1, 15, 16], [2, 7, 11], [6, 8, 9], [3, 7, 9], [7, 8, 10], [9, 17, 18], [3, 6], [2], [4], [4], [5], [5], [10], [10], []]), [(563, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 12, 13, 14, 15, 16, 17, 18]), (564, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 16, 15, 17, 18]), (564, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 12, 13, 16, 15, 17, 18]), (564, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 15, 12, 16, 14, 13, 17, 18]), (564, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 16, 12, 15, 14, 13, 17, 18]), (565, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 12, 13, 14, 15, 16, 18]), (565, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 14, 15, 16, 17])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 12, 13], [1, 14, 15], [2, 12, 14], [2, 8, 10], [3, 7, 9], [3, 8, 11], [7, 16, 17], [9], [4, 6], [4], [5, 6], [5], [10], [10], [], []]), [(615, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18, 19])])]

private def entries26 : Array Entry := #[
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 10], [1, 12, 13], [1, 14, 15], [2, 12, 14], [2, 8, 9], [3, 7, 9], [7, 8, 11], [3, 16, 17], [9], [4, 6], [4], [5, 6], [5], [10], [10], [], []]), [(583, [0, 1, 3, 2, 4, 5, 10, 8, 9, 7, 11, 6, 17, 12, 13, 14, 15, 16, 18, 19])]),
  (11, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 9, 10], [2, 11, 13], [3, 7, 8], [6, 14, 15], [6, 16, 17], [4, 10, 18], [4, 9, 19], [5], [3], [5], [7], [7], [8], [8], [9], [10]]), []),
  (11, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 9, 11], [2, 10, 13], [3, 7, 8], [6, 14, 15], [6, 16, 17], [4, 10, 18], [5, 9, 19], [4], [3], [5], [7], [7], [8], [8], [9], [10]]), []),
  (12, (18, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 8], [1, 10, 11], [2, 7, 8], [3, 12, 13], [5, 8, 9], [3, 5, 7], [7, 14, 15], [4, 11, 16], [4, 10, 17], [6], [6], [9], [9], [10], [11], [], []]), [(616, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (617, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18])]),
  (12, (18, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 6, 8], [2, 6, 9], [3, 4, 5], [3, 10, 11], [4, 13, 14], [5, 15, 16], [7, 11, 12], [7, 10, 17], [10], [8], [8], [9], [9], [11], [], []]), [(601, [3, 7, 0, 6, 10, 11, 1, 2, 4, 5, 12, 8, 9, 17, 18, 19, 13, 14, 15, 16])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 5, 8], [1, 4, 10], [2, 14, 15], [2, 16, 17], [4, 9, 18], [8, 10, 18], [5, 9, 11], [10], [3], [3], [6], [6], [7], [7], [8, 9], []]), []),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 5, 8], [1, 4, 11], [2, 14, 15], [2, 16, 17], [4, 9, 10], [8, 10, 18], [8, 9, 19], [5], [3], [3], [6], [6], [7], [7], [9], [10]]), []),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 5, 8], [1, 4, 11], [2, 14, 15], [2, 16, 17], [4, 9, 10], [8, 10, 18], [8, 9, 11], [5, 10], [3], [3], [6], [6], [7], [7], [9], []]), [(566, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 12, 13, 15, 14, 16, 17, 18])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 5, 8], [1, 4, 11], [2, 13, 14], [2, 15, 16], [4, 9, 10], [8, 17, 18], [3, 8, 19], [5], [3], [6], [6], [7], [7], [9], [9], [10]]), []),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 5, 8], [1, 4, 11], [2, 13, 14], [2, 15, 16], [4, 9, 10], [8, 17, 18], [3, 8, 11], [5, 10], [3], [6], [6], [7], [7], [9], [9], []]), [(567, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 12, 13, 14, 15, 16, 17, 18]), (568, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 12, 13, 14, 15, 16, 18]), (568, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 14, 15, 16, 17])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 5, 8], [1, 4, 11], [2, 13, 14], [2, 9, 10], [4, 15, 16], [7, 12, 17], [3, 7, 18], [5], [3, 9], [6], [6], [8], [8], [9], [10], []]), [(618, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18, 19]), (618, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 16, 15, 17, 18, 19])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 5, 8], [1, 4, 11], [2, 13, 14], [2, 12, 15], [4, 9, 10], [8, 16, 17], [3, 8, 18], [5], [3, 7], [6], [6], [7], [9], [9], [10], []]), [(619, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 12, 13, 14, 15, 17, 18, 19]), (619, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 12, 13, 14, 15, 16, 18, 19])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 5, 8], [1, 4, 13], [2, 14, 15], [2, 11, 12], [4, 9, 10], [8, 16, 17], [3, 8, 13], [7], [3, 7], [5, 10], [6], [6], [9], [9], [], []]), [(620, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (621, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 13, 15, 14, 16, 17])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 7, 10], [0, 12, 13], [1, 5, 6], [1, 4, 10], [4, 8, 9], [2, 14, 15], [6, 16, 17], [6, 18, 19], [2, 5, 11], [10], [3], [3], [7], [7], [8], [8], [9], [9]]), []),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 7, 10], [0, 11, 12], [1, 5, 6], [1, 4, 10], [4, 8, 9], [2, 13, 14], [6, 15, 16], [6, 17, 18], [2, 5, 11], [3, 10], [3], [7], [7], [8], [8], [9], [9], []]), [(501, [0, 2, 3, 1, 7, 10, 11, 5, 4, 6, 8, 9, 12, 13, 14, 19, 15, 16, 17, 18])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 9], [1, 6, 14], [2, 5, 10], [2, 15, 16], [4, 17, 18], [4, 10, 19], [6, 9, 11], [10], [3], [3], [5], [7], [7], [8], [8], [9]]), [])]

private def entries27 : Array Entry := #[
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 9], [1, 6, 13], [2, 5, 10], [2, 14, 15], [4, 16, 17], [4, 10, 18], [6, 9, 12], [3], [3, 10], [5], [7], [7], [8], [8], [9], []]), [(622, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 15, 14, 16, 17, 19])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 9], [1, 6, 14], [2, 5, 10], [2, 15, 16], [4, 12, 17], [4, 10, 18], [6, 9, 11], [10], [3, 8], [3], [5], [7], [7], [8], [9], []]), [(623, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 12, 13, 15, 16, 17, 18, 19]), (623, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 12, 13, 16, 15, 17, 18, 19])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 9], [1, 6, 13], [2, 5, 10], [2, 14, 15], [4, 11, 16], [4, 10, 17], [6, 9, 12], [3, 8], [3, 10], [5], [7], [7], [8], [9], [], []]), [(569, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 12, 13, 15, 14, 17, 18])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 14], [1, 6, 15], [2, 5, 10], [2, 16, 17], [4, 9, 10], [8, 11, 18], [6, 8, 19], [9], [3], [3], [4], [5], [7], [7], [9], [10]]), [(624, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 14, 15, 16, 17, 19]), (624, [2, 6, 0, 7, 10, 5, 1, 3, 8, 9, 4, 11, 18, 16, 17, 19, 15, 12, 13, 14])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 8, 13], [1, 6, 14], [2, 5, 10], [2, 15, 16], [4, 9, 10], [8, 17, 18], [6, 8, 12], [3], [3, 10], [4], [5], [7], [7], [9], [9], []]), [(625, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 16, 15, 17, 18, 19]), (626, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 16, 15, 17, 18, 19])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 14], [1, 6, 10], [2, 5, 15], [2, 16, 17], [4, 9, 15], [8, 10, 18], [5, 9, 11], [10], [3], [3], [4], [6, 8], [7], [7], [9], []]), []),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 14], [1, 6, 10], [2, 5, 15], [2, 16, 17], [4, 9, 15], [8, 10, 11], [5, 9, 11], [9, 10], [3], [3], [4], [6, 8], [7], [7], [], []]), [(570, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 14, 15, 16, 17])]),
  (12, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 15, 16], [1, 6, 9], [2, 5, 11], [2, 8, 9], [7, 9, 10], [5, 7, 8], [8, 11, 12], [6, 10, 17], [10], [3], [3], [4], [4], [11], [], []]), [(611, [10, 8, 11, 12, 7, 9, 6, 2, 5, 0, 1, 3, 4, 17, 18, 19, 13, 14, 15, 16])]),
  (12, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 11], [1, 5, 13], [1, 4, 14], [2, 7, 8], [3, 6, 8], [6, 7, 9], [8, 15, 16], [2, 11, 12], [3, 10, 17], [10], [4], [5], [9], [9], [11], [], []]), [(627, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18, 19])]),
  (12, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 13], [1, 5, 11], [1, 4, 14], [2, 7, 8], [3, 6, 8], [6, 7, 9], [8, 15, 16], [2, 11, 12], [4, 10, 17], [10], [3], [5], [9], [9], [11], [], []]), [(628, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18, 19])]),
  (12, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 13], [1, 5, 11], [1, 4, 12], [2, 7, 8], [3, 6, 8], [6, 7, 9], [8, 14, 15], [2, 11, 12], [4, 10, 16], [5, 10], [3], [9], [9], [11], [], [], []]), [(571, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17])]),
  (12, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 7, 8], [1, 13, 14], [1, 6, 7], [2, 5, 15], [3, 5, 8], [3, 7, 9], [8, 10, 11], [9, 11, 16], [9, 10, 17], [2], [4], [4], [6], [10], [11], [], []]), [(629, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 13, 14, 16, 17, 18, 19]), (630, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 13, 14, 16, 17, 18]), (630, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 14, 13, 16, 17, 18])]),
  (12, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 8, 10], [1, 9, 11], [2, 15, 16], [2, 8, 9], [4, 7, 9], [5, 7, 8], [4, 11, 12], [5, 10, 17], [10], [3], [3], [6], [6], [11], [], []]), [(631, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 13, 14, 15, 16, 18, 19])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 8, 11], [1, 12, 13], [1, 14, 15], [2, 7, 10], [6, 8, 9], [3, 7, 16], [7, 17, 18], [2, 6, 11], [3, 10], [4], [4], [5], [5], [8], [9], [9], []]), [(572, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 12, 13, 15, 14, 16, 17, 18])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 8, 11], [1, 12, 13], [1, 14, 15], [2, 7, 10], [6, 8, 9], [3, 7, 16], [7, 17, 18], [2, 6, 12], [3], [4, 10], [4], [5], [5], [8], [9], [9], []]), [(632, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18, 19]), (632, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 15, 14, 16, 17, 18, 19])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 8, 10], [1, 13, 14], [1, 15, 16], [2, 7, 10], [6, 8, 9], [3, 7, 17], [7, 18, 19], [3, 6, 11], [10], [2], [4], [4], [5], [5], [8], [9], [9]]), [])]

private def entries28 : Array Entry := #[
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 8, 10], [1, 11, 13], [1, 14, 15], [2, 7, 10], [6, 8, 9], [3, 7, 16], [7, 17, 18], [3, 6, 13], [4], [2], [4, 10], [5], [5], [8], [9], [9], []]), [(633, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (633, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 14, 16, 17, 18, 19])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 12], [1, 13, 14], [2, 12, 15], [2, 8, 10], [4, 7, 9], [8, 16, 17], [3, 7, 13], [3], [4, 6], [5, 10], [5], [6], [9], [9], [], []]), [(634, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 12, 13, 15, 16, 17, 18, 19]), (635, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 14, 15, 16, 17])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 12], [1, 9, 10], [1, 13, 14], [2, 15, 16], [2, 17, 18], [3, 9, 19], [4, 8, 10], [4, 9, 11], [10], [3], [5], [5], [6], [6], [7], [7], [8]]), []),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 10], [1, 12, 13], [2, 14, 15], [2, 16, 17], [3, 9, 18], [4, 8, 10], [4, 9, 11], [3, 10], [5], [5], [6], [6], [7], [7], [8], []]), [(518, [0, 3, 2, 1, 8, 11, 6, 7, 4, 9, 10, 5, 14, 18, 19, 15, 16, 17, 12, 13])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 12], [1, 9, 13], [1, 10, 14], [2, 15, 16], [2, 17, 18], [3, 9, 19], [4, 8, 10], [5, 9, 11], [10], [3], [4], [5], [6], [6], [7], [7], [8]]), []),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 12], [1, 9, 13], [1, 14, 15], [2, 10, 16], [2, 17, 18], [3, 9, 19], [4, 8, 10], [6, 9, 11], [10], [3], [4], [5], [5], [6], [7], [7], [8]]), []),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 12], [1, 13, 14], [2, 10, 15], [2, 16, 17], [3, 9, 18], [4, 8, 10], [6, 9, 11], [3, 10], [4], [5], [5], [6], [7], [7], [8], []]), [(573, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (574, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 12, 13, 14, 15, 17, 18]), (574, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 12, 13, 14, 15, 16, 18])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 12], [1, 9, 13], [1, 14, 15], [2, 16, 17], [2, 18, 19], [3, 9, 10], [4, 8, 10], [8, 9, 11], [10], [3], [4], [5], [5], [6], [6], [7], [7]]), []),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 12], [1, 9, 10], [1, 13, 14], [2, 15, 16], [2, 17, 18], [3, 9, 13], [4, 8, 10], [4, 9, 11], [10], [3], [5, 8], [5], [6], [6], [7], [7], []]), []),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 12], [1, 9, 13], [1, 10, 14], [2, 15, 16], [2, 17, 18], [3, 9, 14], [4, 8, 10], [5, 9, 11], [10], [3], [4], [5, 8], [6], [6], [7], [7], []]), []),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 12], [1, 9, 13], [1, 14, 15], [2, 10, 16], [2, 17, 18], [3, 9, 14], [4, 8, 10], [6, 9, 11], [10], [3], [4], [5, 8], [5], [6], [7], [7], []]), [(636, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (636, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 17, 19])]),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 12], [1, 9, 13], [1, 11, 14], [2, 10, 15], [2, 16, 17], [3, 9, 11], [4, 8, 10], [6, 9, 12], [5, 8], [3, 10], [4], [5], [6], [7], [7], [], []]), [(575, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 14, 15, 16, 17]), (576, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 12, 13, 15, 16, 17])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 11, 12], [1, 13, 14], [1, 15, 16], [2, 7, 10], [6, 8, 9], [7, 9, 17], [7, 8, 18], [2, 6, 11], [3, 10], [3], [4], [4], [5], [5], [8], [9], []]), [(577, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 12, 13, 14, 15, 16, 17, 18]), (578, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 12, 13], [1, 11, 14], [1, 15, 16], [2, 7, 10], [6, 8, 9], [7, 9, 17], [7, 8, 18], [2, 6, 14], [4], [3], [3], [4, 10], [5], [5], [8], [9], []]), [(637, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (637, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18, 19])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 10, 13], [1, 14, 15], [1, 16, 17], [2, 7, 10], [6, 8, 9], [7, 9, 18], [7, 8, 19], [3, 6, 11], [10], [2], [3], [4], [4], [5], [5], [8], [9]]), [(638, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 15, 14, 16, 17, 19])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 10, 11], [1, 13, 14], [1, 15, 16], [2, 7, 10], [6, 8, 9], [7, 9, 17], [7, 8, 18], [3, 6, 11], [3, 10], [2], [4], [4], [5], [5], [8], [9], []]), [(579, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 12, 13, 14, 15, 16, 17, 18]), (580, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18])])]

private def entries29 : Array Entry := #[
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 10, 11], [1, 13, 14], [1, 15, 16], [2, 7, 10], [6, 8, 9], [7, 9, 17], [7, 8, 18], [3, 6, 13], [3], [2], [4, 10], [4], [5], [5], [8], [9], []]), [(639, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 12, 13, 16, 15, 17, 18, 19]), (640, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 12, 13, 14, 15, 16, 17, 18])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 12, 13], [1, 14, 15], [2, 12, 16], [2, 8, 9], [7, 17, 18], [3, 7, 10], [3, 9, 11], [10], [4, 6], [4], [5], [5], [6], [8], [8], []]), []),
  (11, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 12], [1, 13, 14], [1, 15, 16], [2, 13, 17], [2, 8, 12], [7, 9, 10], [3, 8, 10], [8, 9, 11], [10], [3, 7], [4, 6], [4], [5], [5], [6], [], []]), [(641, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 12, 13, 14, 15, 16, 18, 19])]),
  (12, (18, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 13, 14], [2, 15, 16], [3, 7, 8], [3, 6, 9], [6, 10, 11], [7, 10, 12], [8, 9, 11], [8, 10, 17], [9], [4], [4], [5], [5], [11], [], []]), [(642, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 13, 14, 15, 16, 18, 19])]),
  (12, (18, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 13], [1, 7, 14], [2, 15, 16], [3, 7, 8], [4, 6, 9], [6, 10, 11], [7, 10, 12], [8, 9, 11], [8, 10, 17], [9], [3], [4], [5], [5], [11], [], []]), [(643, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18, 19])]),
  (12, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 5, 8], [1, 4, 13], [2, 7, 9], [2, 6, 11], [4, 14, 15], [6, 10, 16], [3, 9, 11], [7, 10, 17], [3], [5], [8], [8], [9], [11], [], []]), [(644, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (645, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 13, 15, 14, 16, 17])]),
  (12, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 13], [1, 5, 8], [1, 4, 11], [2, 7, 14], [2, 6, 15], [4, 9, 10], [8, 16, 17], [3, 8, 11], [5, 10, 12], [11], [3], [6], [7], [9], [9], [], []]), [(646, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (12, (17, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 13], [1, 5, 8], [1, 4, 11], [2, 7, 14], [2, 6, 15], [4, 9, 10], [8, 12, 16], [3, 8, 11], [5, 10, 12], [9, 11], [3], [6], [7], [9], [], [], []]), [(581, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17])]),
  (12, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 11], [1, 8, 10], [1, 6, 13], [2, 5, 12], [2, 14, 15], [4, 9, 10], [3, 8, 16], [4, 8, 11], [3, 10, 17], [6], [5], [7], [7], [9], [11], [], []]), [(587, [1, 4, 0, 5, 8, 10, 2, 6, 7, 12, 9, 11, 3, 13, 14, 15, 18, 19, 16, 17])]),
  (11, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 9, 10], [2, 11, 13], [3, 7, 8], [6, 14, 15], [6, 16, 17], [4, 12, 18], [4, 11, 19], [5, 10], [3, 9], [5], [7], [7], [8], [8], [9], [10]]), []),
  (11, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 13, 14], [2, 7, 12], [3, 8, 9], [5, 10, 11], [6, 15, 16], [6, 17, 18], [7, 11, 19], [7, 10], [3, 5], [4], [4], [8], [8], [9], [9], [10]]), []),
  (12, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 8], [1, 10, 11], [2, 7, 8], [3, 12, 13], [5, 8, 9], [3, 5, 7], [7, 14, 15], [4, 16, 17], [4, 18, 19], [6], [6], [9], [9], [10], [10], [11], [11]]), []),
  (12, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 6, 8], [2, 6, 9], [3, 4, 5], [3, 10, 11], [4, 12, 13], [5, 14, 15], [7, 16, 17], [7, 18, 19], [8], [8], [9], [9], [10], [10], [11], [11]]), []),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 5, 8], [1, 4, 10], [2, 14, 15], [2, 9, 12], [4, 16, 17], [7, 18, 19], [5, 11, 13], [10], [3, 7], [3, 10], [6], [6], [8], [8], [9], [9]]), []),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 5, 8], [1, 4, 10], [2, 13, 14], [2, 9, 11], [4, 15, 16], [7, 17, 18], [5, 15, 19], [3, 7], [3], [6], [6], [8, 10], [8], [9], [9], [10]]), [(647, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (648, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (648, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 13, 15, 16, 17, 18, 19])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 5, 8], [1, 4, 12], [2, 13, 14], [2, 9, 10], [4, 15, 16], [7, 10, 17], [3, 7, 9], [3, 18, 19], [5], [6], [6], [8], [8], [9], [11], [11]]), [])]

private def entries30 : Array Entry := #[
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 5, 8], [1, 4, 13], [2, 14, 15], [2, 9, 10], [4, 16, 17], [7, 10, 18], [3, 7, 9], [3, 12, 13], [11], [5, 11], [6], [6], [8], [8], [9], []]), []),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 9], [1, 6, 14], [2, 5, 10], [2, 15, 16], [4, 17, 18], [4, 11, 12], [6, 13, 19], [9], [3, 9], [3, 10], [5], [7], [7], [8], [8], [10]]), []),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 9], [1, 6, 11], [2, 5, 10], [2, 14, 15], [4, 12, 16], [4, 13, 17], [6, 18, 19], [5], [3, 8], [3, 9], [7], [7], [8], [9], [10], [10]]), []),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 14], [1, 6, 15], [2, 5, 10], [2, 16, 17], [4, 9, 14], [8, 18, 19], [6, 11, 12], [10], [3, 10], [3], [4, 8], [5], [7], [7], [9], [9]]), []),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 11], [1, 6, 14], [2, 5, 15], [2, 16, 17], [4, 9, 11], [8, 10, 14], [9, 18, 19], [4, 8], [3], [3], [5, 9], [6], [7], [7], [10], [10]]), [(649, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (649, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18, 19])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 14], [1, 6, 15], [2, 5, 16], [2, 9, 14], [4, 11, 17], [7, 10, 15], [9, 18, 19], [8], [3], [3], [4, 7], [5, 9], [6], [8], [10], [10]]), []),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 14], [1, 6, 15], [2, 5, 16], [2, 9, 14], [4, 17, 18], [7, 10, 15], [9, 11, 16], [10], [3], [3], [4, 7], [5, 9], [6, 10], [8], [8], []]), [(692, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 19, 12, 13, 14, 15, 17, 18])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 14], [1, 6, 15], [2, 5, 16], [2, 9, 14], [4, 10, 16], [7, 11, 15], [8, 17, 18], [9], [3], [3], [4, 7], [5, 9], [6, 8], [10], [10], []]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 15, 16], [1, 6, 9], [2, 5, 17], [2, 8, 9], [7, 9, 10], [5, 7, 8], [8, 11, 12], [10, 18, 19], [10], [3], [3], [4], [4], [6], [11], [11]]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 15, 16], [1, 6, 9], [2, 5, 17], [2, 8, 9], [7, 9, 10], [5, 7, 8], [8, 11, 12], [10, 12, 18], [10, 11], [3], [3], [4], [4], [6], [11], []]), [(650, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 13, 14, 15, 16, 18, 19])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 12, 13], [1, 7, 14], [1, 15, 16], [2, 7, 12], [4, 6, 8], [7, 9, 13], [8, 11, 17], [2, 18, 19], [9], [3, 6], [3, 8], [4], [5], [5], [9], [10], [10]]), [(693, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 13, 14, 15, 16, 18, 19]), (694, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 12, 13, 14, 15, 16, 18, 19])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 11, 12], [1, 7, 13], [1, 14, 15], [2, 7, 12], [4, 6, 8], [7, 9, 11], [8, 16, 17], [2, 13, 18], [3, 8], [3, 6], [4, 10], [5], [5], [9], [9], [10], []]), [(651, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 12, 13, 15, 16, 17, 18, 19]), (652, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 12, 13, 15, 16, 17, 18]), (652, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 12, 13, 14, 16, 17, 18])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 9], [0, 8, 10], [1, 7, 11], [1, 13, 14], [2, 7, 8], [4, 6, 8], [3, 6, 7], [2, 12, 15], [3, 16, 17], [4, 18, 19], [9], [5], [5], [9], [10], [10], [11], [11]]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 9], [0, 8, 10], [1, 7, 11], [1, 13, 14], [2, 7, 8], [4, 6, 8], [3, 6, 7], [2, 12, 15], [3, 16, 17], [4, 13, 18], [9], [5, 11], [5], [9], [10], [10], [11], []]), [(695, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 13, 14, 16, 17, 18, 19]), (696, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 13, 14, 16, 17, 18, 19])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 12], [1, 5, 10], [1, 4, 13], [2, 7, 11], [2, 6, 8], [3, 7, 9], [8, 14, 15], [4, 16, 17], [6, 18, 19], [3], [5], [9], [9], [10], [10], [11], [11]]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 12], [1, 5, 10], [1, 4, 13], [2, 7, 11], [2, 6, 8], [3, 7, 9], [8, 14, 15], [4, 16, 17], [6, 12, 18], [3, 11], [5], [9], [9], [10], [10], [11], []]), [(653, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])])]

private def entries31 : Array Entry := #[
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 13], [1, 5, 10], [1, 4, 12], [2, 7, 11], [2, 6, 8], [3, 7, 9], [8, 14, 15], [4, 13, 16], [6, 17, 18], [5], [3, 10], [9], [9], [10], [11], [11], []]), [(697, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 13], [1, 5, 12], [1, 4, 14], [2, 7, 8], [3, 6, 8], [6, 7, 9], [8, 15, 16], [2, 11, 17], [10, 18, 19], [4], [3], [5], [9], [9], [10], [11], [11]]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 13], [1, 5, 14], [1, 4, 15], [2, 7, 8], [3, 6, 8], [6, 7, 9], [8, 16, 17], [2, 11, 18], [10, 12, 18], [11], [3], [4], [5], [9], [9], [10, 11], []]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 13], [0, 14, 15], [1, 5, 7], [1, 4, 8], [2, 7, 8], [4, 6, 9], [5, 6, 10], [7, 11, 12], [8, 16, 17], [9, 18, 19], [9], [2], [3], [3], [10], [10], [11], [11]]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 13], [0, 14, 15], [1, 5, 7], [1, 4, 8], [2, 7, 8], [4, 6, 9], [5, 6, 10], [7, 11, 12], [8, 16, 17], [9, 12, 18], [9, 11], [2], [3], [3], [10], [10], [11], []]), [(654, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 7, 8], [1, 13, 14], [1, 6, 7], [2, 5, 15], [3, 5, 8], [3, 7, 9], [8, 10, 11], [9, 16, 17], [9, 18, 19], [2], [4], [4], [6], [10], [10], [11], [11]]), []),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 8, 11], [1, 13, 14], [2, 15, 16], [2, 8, 12], [4, 7, 9], [8, 17, 18], [3, 13, 19], [4], [3, 7], [5, 10], [5], [6], [6], [9], [9], [10]]), []),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 8, 11], [1, 13, 14], [2, 15, 16], [2, 8, 12], [4, 7, 9], [8, 17, 18], [3, 15, 19], [4], [3, 7], [5], [5], [6, 10], [6], [9], [9], [10]]), []),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 8, 13], [1, 11, 14], [2, 15, 16], [2, 8, 17], [4, 7, 9], [8, 18, 19], [3, 11, 12], [5, 10], [3, 10], [4], [5], [6], [6], [7], [9], [9]]), [(655, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 12, 13, 14, 15, 16, 17, 19]), (655, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 12, 13, 14, 15, 16, 17, 18])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 8, 11], [1, 13, 14], [2, 15, 16], [2, 8, 13], [4, 7, 9], [8, 17, 18], [3, 12, 19], [4], [3, 10], [5, 7], [5], [6], [6], [9], [9], [10]]), []),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 12], [1, 13, 14], [2, 15, 16], [2, 8, 13], [4, 7, 9], [8, 17, 18], [3, 11, 15], [3, 10], [4], [5, 7], [5], [6, 10], [6], [9], [9], []]), [(656, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (657, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 12, 13, 14, 16, 17, 18])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 12], [1, 13, 14], [2, 15, 16], [2, 8, 13], [4, 7, 9], [8, 17, 18], [3, 15, 19], [3], [4], [5, 7], [5], [6, 10], [6], [9], [9], [10]]), []),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 14], [1, 11, 15], [2, 16, 17], [2, 8, 15], [4, 7, 9], [8, 10, 12], [9, 18, 19], [5], [3, 9], [3], [4], [5, 7], [6], [6], [10], [10]]), []),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 10], [1, 11, 12], [1, 13, 14], [2, 12, 13], [2, 8, 15], [3, 7, 9], [8, 16, 17], [3, 18, 19], [4], [4, 6], [5, 6], [5], [7], [9], [9], [10], [10]]), []),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 10], [1, 12, 13], [1, 14, 15], [2, 12, 14], [2, 8, 11], [3, 7, 9], [8, 16, 17], [3, 11, 18], [7, 10], [4, 6], [4], [5, 6], [5], [9], [9], [10], []]), [(658, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18, 19]), (659, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 12, 13, 14, 15, 16, 18])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 7, 13], [1, 9, 12], [1, 6, 7], [2, 5, 14], [3, 5, 11], [2, 9, 10], [4, 8, 15], [8, 16, 17], [7, 18, 19], [4], [3], [6], [9], [10], [10], [11], [11]]), [])]

private def entries32 : Array Entry := #[
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 7, 13], [1, 9, 14], [1, 6, 7], [2, 5, 15], [3, 5, 11], [2, 9, 10], [4, 8, 16], [8, 17, 18], [7, 12, 14], [11], [3], [4, 11], [6], [9], [10], [10], []]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 7, 13], [1, 12, 14], [1, 6, 7], [2, 5, 11], [3, 5, 9], [2, 9, 10], [7, 8, 15], [8, 16, 17], [6, 18, 19], [4], [3], [4], [9], [10], [10], [11], [11]]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 7, 13], [1, 12, 14], [1, 6, 7], [2, 5, 11], [3, 5, 9], [2, 9, 10], [7, 8, 15], [8, 16, 17], [6, 12, 18], [4, 11], [3], [4], [9], [10], [10], [11], []]), [(660, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 13, 15, 16, 17, 18, 19])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 5, 8], [1, 4, 11], [2, 13, 14], [2, 8, 15], [4, 7, 9], [3, 8, 16], [3, 17, 18], [5, 12, 19], [11], [6], [6], [7], [9], [10], [10], [11]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 13, 14], [1, 15, 16], [2, 7, 8], [2, 6, 10], [3, 6, 9], [3, 8, 11], [7, 12, 17], [9, 18, 19], [10], [4], [4], [5], [5], [10], [11], [11]]), []),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 12], [1, 9, 13], [1, 14, 15], [2, 16, 17], [2, 18, 19], [3, 9, 14], [4, 8, 10], [9, 11, 12], [10], [3, 10], [4], [5, 8], [5], [6], [6], [7], [7]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 13], [1, 10, 14], [2, 12, 15], [2, 16, 17], [3, 9, 10], [4, 8, 10], [5, 8, 9], [3, 18, 19], [6], [4], [5], [6], [7], [7], [11], [11]]), [(698, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (698, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 16, 18, 19])]),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 13], [1, 10, 14], [2, 12, 15], [2, 16, 17], [3, 9, 10], [4, 8, 10], [5, 8, 9], [3, 12, 18], [6, 11], [4], [5], [6], [7], [7], [11], []]), [(661, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 13, 14, 16, 17, 18, 19]), (662, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 13, 14, 15, 16, 17]), (663, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 13, 14, 15, 17, 18]), (663, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 13, 14, 15, 16, 18]), (664, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 13, 14, 15, 16, 17])]),
  (12, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 13], [1, 10, 14], [2, 12, 15], [2, 16, 17], [3, 9, 10], [4, 8, 10], [5, 8, 9], [3, 12, 16], [6, 11], [4], [5], [6], [7, 11], [7], [], []]), [(665, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 13, 14, 15, 16, 17]), (666, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 13, 14, 16, 17]), (667, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 13, 14, 15, 17]), (668, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 13, 14, 15, 17])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 11], [1, 12, 13], [1, 14, 15], [2, 12, 16], [2, 8, 11], [7, 9, 10], [3, 8, 17], [8, 18, 19], [3, 7], [4, 6], [4], [5], [5], [6], [9], [10], [10]]), [(669, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 12, 13, 14, 16, 17, 18, 19]), (669, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 12, 13, 15, 16, 17, 18, 19])]),
  (12, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 13, 14], [2, 15, 16], [3, 7, 8], [3, 6, 9], [6, 10, 11], [7, 10, 12], [8, 9, 17], [8, 18, 19], [9], [4], [4], [5], [5], [10], [11], [11]]), []),
  (12, (19, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 13, 14], [2, 15, 16], [3, 7, 8], [3, 6, 9], [6, 10, 11], [7, 10, 12], [8, 9, 17], [8, 12, 18], [9, 11], [4], [4], [5], [5], [10], [11], []]), [(670, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 13, 14, 15, 16, 18, 19])]),
  (12, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 13], [1, 7, 14], [2, 15, 16], [3, 7, 8], [4, 6, 9], [6, 10, 11], [7, 10, 12], [8, 9, 17], [8, 18, 19], [9], [3], [4], [5], [5], [10], [11], [11]]), []),
  (12, (19, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 13], [1, 7, 14], [2, 15, 16], [3, 7, 8], [4, 6, 9], [6, 10, 11], [7, 10, 12], [8, 9, 17], [8, 12, 18], [9, 11], [3], [4], [5], [5], [10], [11], []]), [(671, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 13, 14, 15, 16, 18, 19]), (672, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 13, 14, 15, 16, 17])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 5, 8], [1, 4, 13], [2, 7, 9], [2, 6, 11], [4, 14, 15], [6, 10, 16], [3, 9, 17], [7, 18, 19], [3], [5], [8], [8], [9], [10], [11], [11]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 13], [1, 5, 8], [1, 4, 11], [2, 7, 14], [2, 6, 15], [4, 9, 10], [8, 16, 17], [3, 8, 12], [5, 18, 19], [10], [3], [6], [7], [9], [9], [11], [11]]), [])]

private def entries33 : Array Entry := #[
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 13], [1, 5, 8], [1, 4, 11], [2, 7, 14], [2, 6, 15], [4, 9, 10], [8, 16, 17], [3, 8, 18], [5, 12, 16], [11], [3], [6], [7], [9, 11], [9], [10], []]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 13], [1, 5, 11], [1, 4, 12], [2, 7, 8], [3, 6, 9], [6, 14, 15], [7, 10, 16], [2, 9, 17], [4, 18, 19], [5], [3], [8], [8], [9], [10], [11], [11]]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 13], [1, 5, 11], [1, 4, 12], [2, 7, 8], [3, 6, 9], [6, 14, 15], [7, 10, 16], [2, 9, 17], [4, 13, 18], [5], [3, 11], [8], [8], [9], [10], [11], []]), [(699, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 13], [1, 5, 11], [1, 4, 14], [2, 7, 8], [3, 6, 9], [6, 15, 16], [7, 10, 12], [2, 9, 12], [4, 17, 18], [9, 10], [3], [5], [8], [8], [11], [11], []]), [(673, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 13, 16, 15, 17, 18, 19]), (674, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]), (674, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18])]),
  (12, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 13], [1, 5, 11], [1, 4, 14], [2, 7, 8], [3, 6, 9], [6, 15, 16], [7, 10, 17], [2, 9, 17], [4, 12, 13], [11], [3, 11], [5], [8], [8], [9, 10], [], []]), [(700, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 13, 14, 15, 16, 18, 19])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 13], [0, 10, 14], [1, 5, 8], [1, 4, 9], [2, 7, 8], [6, 15, 16], [4, 6, 12], [5, 10, 17], [3, 9, 11], [10, 18, 19], [8], [2], [3], [7], [7], [9], [11], [11]]), [(701, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 13, 14, 15, 16, 18, 19]), (701, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 13, 14, 16, 15, 18, 19])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 7, 10], [0, 13, 14], [1, 5, 6], [1, 4, 10], [4, 8, 9], [2, 15, 16], [6, 9, 12], [6, 8, 17], [2, 5, 11], [10, 18, 19], [8], [3], [3], [7], [7], [9], [11], [11]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 12], [1, 8, 10], [1, 6, 13], [2, 5, 11], [2, 14, 15], [4, 9, 10], [3, 8, 16], [4, 8, 17], [6, 18, 19], [3], [5], [7], [7], [9], [10], [11], [11]]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 13], [1, 8, 10], [1, 6, 14], [2, 5, 11], [2, 15, 16], [4, 9, 10], [3, 8, 17], [4, 8, 18], [6, 12, 13], [11], [3, 11], [5], [7], [7], [9], [10], []]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 13], [1, 8, 10], [1, 6, 14], [2, 5, 12], [2, 15, 16], [4, 9, 10], [3, 8, 14], [4, 8, 11], [10, 17, 18], [6], [3], [5, 9], [7], [7], [11], [11], []]), [(702, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 13, 14, 15, 16, 17, 18])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 13, 14], [1, 6, 9], [2, 5, 15], [2, 8, 9], [7, 12, 16], [5, 7, 10], [3, 9, 17], [3, 18, 19], [8], [4], [4], [6], [8], [10], [11], [11]]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 13, 14], [1, 6, 9], [2, 5, 15], [2, 8, 9], [7, 12, 16], [5, 7, 10], [3, 9, 17], [3, 12, 18], [8, 11], [4], [4], [6], [8], [10], [11], []]), [(675, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 13, 14, 15, 17, 18, 19])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 13], [1, 8, 12], [1, 9, 14], [2, 15, 16], [2, 8, 17], [4, 7, 9], [5, 8, 10], [3, 9, 11], [10, 18, 19], [4], [3], [5], [6], [6], [7], [11], [11]]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 13], [1, 8, 14], [1, 9, 15], [2, 16, 17], [2, 8, 18], [4, 7, 9], [5, 8, 10], [3, 9, 11], [10, 12, 14], [11], [3], [4, 11], [5], [6], [6], [7], []]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 13], [1, 8, 14], [1, 9, 15], [2, 16, 17], [2, 8, 18], [4, 7, 9], [5, 8, 10], [3, 9, 11], [10, 12, 18], [11], [3], [4], [5], [6], [6], [7, 11], []]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 8, 15], [1, 9, 10], [2, 16, 17], [2, 8, 9], [4, 7, 10], [5, 7, 18], [5, 8, 11], [10, 12, 19], [11], [3], [3], [4], [6], [6], [9], [11]]), [])]

private def entries34 : Array Entry := #[
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 8, 12], [1, 9, 10], [2, 15, 16], [2, 8, 9], [4, 7, 15], [5, 7, 10], [5, 9, 11], [10, 17, 18], [4], [3], [3], [6, 8], [6], [11], [11], []]), [(703, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 14, 15], [1, 16, 17], [2, 11, 18], [2, 8, 12], [7, 9, 10], [8, 10, 11], [8, 9, 19], [6, 9], [3, 7], [3], [4], [4], [5], [5], [6], [10]]), [(676, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 12, 13, 14, 15, 16, 17, 18]), (676, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 12, 13, 15, 14, 16, 17, 18]), (676, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 19, 12, 13, 16, 17, 14, 15, 18]), (676, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 19, 12, 13, 17, 16, 14, 15, 18])]),
  (11, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 14, 15], [1, 16, 17], [2, 11, 18], [2, 8, 12], [7, 9, 10], [8, 10, 11], [8, 9, 18], [6, 9], [3, 7], [3], [4], [4], [5], [5], [6, 10], []]), [(677, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 12, 13, 15, 14, 16, 17, 18]), (678, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 12, 13, 15, 16, 17, 18]), (678, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 12, 13, 14, 16, 17, 18]), (678, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 16, 12, 13, 17, 14, 15, 18]), (678, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 17, 12, 13, 16, 14, 15, 18])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 12, 13], [1, 14, 15], [2, 16, 17], [2, 8, 11], [7, 9, 10], [8, 18, 19], [3, 8, 16], [3, 7], [4], [4], [5], [5], [6, 10], [6], [9], [9]]), [(679, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18, 19]), (679, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (679, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 15, 14, 12, 13, 16, 17, 18, 19]), (679, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 14, 15, 12, 13, 16, 17, 18, 19])]),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 8, 13], [1, 11, 14], [1, 15, 16], [2, 7, 8], [6, 8, 9], [3, 6, 7], [7, 17, 18], [2, 11, 13], [4, 10, 12], [11], [3, 10], [4], [5], [5], [9], [9], []]), []),
  (12, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 10, 11], [2, 12, 13], [3, 7, 8], [3, 6, 9], [6, 14, 15], [7, 16, 17], [4, 11, 18], [4, 10, 19], [5], [5], [8], [8], [9], [9], [10], [11]]), []),
  (12, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 10, 12], [2, 11, 13], [3, 7, 8], [3, 6, 9], [6, 14, 15], [7, 16, 17], [4, 11, 18], [5, 10, 19], [4], [5], [8], [8], [9], [9], [10], [11]]), []),
  (12, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 7, 13], [2, 10, 11], [3, 7, 8], [4, 6, 9], [6, 14, 15], [7, 16, 17], [5, 11, 18], [5, 10, 19], [3], [4], [8], [8], [9], [9], [10], [11]]), [(704, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (704, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 14, 16, 17, 18, 19])]),
  (12, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 13, 14], [2, 15, 16], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 11, 17], [8, 11, 18], [9, 10, 19], [3], [4], [4], [5], [5], [9], [10], [11]]), []),
  (12, (19, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 13, 14], [2, 15, 16], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 11, 17], [8, 11, 18], [9, 10, 12], [3, 11], [4], [4], [5], [5], [9], [10], []]), [(680, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 13, 14, 15, 16, 17, 18]), (681, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18]), (681, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 13, 16, 15, 17, 18]), (681, [0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 15, 16, 14, 13, 17, 18]), (681, [0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 16, 15, 14, 13, 17, 18])]),
  (12, (19, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 13, 14], [2, 15, 16], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 11, 17], [8, 11, 18], [9, 10, 13], [3], [4, 11], [4], [5], [5], [9], [10], []]), [(705, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 13, 16, 15, 17, 18, 19]), (706, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 13, 14, 16, 17, 18, 19]), (706, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 13, 14, 15, 17, 18, 19])]),
  (12, (19, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 13, 14], [2, 15, 16], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 11, 17], [8, 11, 18], [9, 10, 17], [3], [4], [4], [5], [5], [9, 11], [10], []]), [(707, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18, 19]), (707, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 13, 16, 15, 17, 18, 19]), (707, [0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 15, 16, 14, 13, 17, 18, 19]), (707, [0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 16, 15, 14, 13, 17, 18, 19])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 13, 14], [1, 5, 8], [1, 4, 9], [2, 7, 8], [6, 15, 16], [4, 6, 17], [5, 10, 11], [9, 11, 18], [9, 10, 19], [2], [3], [3], [7], [7], [8], [10], [11]]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 13], [0, 14, 15], [1, 5, 8], [1, 4, 9], [2, 7, 8], [6, 16, 17], [4, 6, 14], [5, 10, 11], [9, 11, 12], [9, 10, 18], [10], [2], [3, 8], [3], [7], [7], [11], []]), [(708, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 13, 14, 15, 16, 17, 19]), (708, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 13, 14, 15, 17, 16, 19])]),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 13], [0, 9, 11], [1, 7, 14], [1, 10, 15], [2, 7, 9], [4, 6, 8], [7, 16, 17], [3, 6, 15], [5, 11, 12], [3, 10, 18], [10], [2], [4], [5, 9], [8], [8], [11], []]), []),
  (12, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 13], [0, 9, 11], [1, 7, 14], [1, 10, 15], [2, 7, 9], [4, 6, 8], [7, 16, 17], [3, 6, 15], [5, 11, 12], [3, 10, 12], [10, 11], [2], [4], [5, 9], [8], [8], [], []]), [(682, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18])])]

private def entries35 : Array Entry := #[
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 8, 11], [1, 9, 15], [2, 16, 17], [2, 8, 18], [4, 7, 9], [5, 8, 10], [9, 11, 12], [4, 10, 19], [10], [3], [3], [5], [6], [6], [7], [11]]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 8, 11], [1, 9, 15], [2, 16, 17], [2, 8, 18], [4, 7, 9], [5, 8, 10], [9, 11, 12], [4, 10, 12], [10, 11], [3], [3], [5], [6], [6], [7], []]), [(683, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 13, 14, 15, 16, 17, 19])]),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 8, 11], [1, 9, 10], [2, 15, 16], [2, 8, 9], [4, 7, 15], [5, 7, 17], [5, 11, 12], [4, 10, 18], [10], [3], [3], [6, 8], [6], [9], [11], []]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 13], [0, 8, 11], [1, 14, 15], [1, 16, 17], [2, 7, 11], [6, 8, 9], [3, 7, 9], [7, 8, 10], [9, 18, 19], [3, 6, 12], [11], [2], [4], [4], [5], [5], [10], [10]]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 13], [0, 8, 11], [1, 12, 14], [1, 15, 16], [2, 7, 11], [6, 8, 9], [3, 7, 9], [7, 8, 10], [9, 17, 18], [3, 6, 12], [4, 11], [2], [4], [5], [5], [10], [10], []]), [(684, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 13, 14, 15, 16, 17, 18])]),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 13], [0, 8, 11], [1, 14, 15], [1, 16, 17], [2, 7, 11], [6, 8, 9], [3, 7, 9], [7, 8, 10], [9, 12, 18], [3, 6, 12], [10, 11], [2], [4], [4], [5], [5], [10], []]), [(685, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 13, 15, 14, 16, 17, 18])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 5, 8], [1, 4, 11], [2, 15, 16], [2, 17, 18], [4, 9, 10], [8, 10, 19], [8, 9, 11], [5, 10, 12], [11], [3], [3], [6], [6], [7], [7], [9]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 13], [1, 5, 8], [1, 4, 11], [2, 14, 15], [2, 16, 17], [4, 9, 10], [8, 18, 19], [3, 8, 11], [5, 10, 12], [11], [3], [6], [6], [7], [7], [9], [9]]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 13], [1, 5, 8], [1, 4, 11], [2, 14, 15], [2, 16, 17], [4, 9, 10], [8, 12, 18], [3, 8, 11], [5, 10, 12], [9, 11], [3], [6], [6], [7], [7], [9], []]), [(686, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 13], [1, 8, 9], [1, 6, 14], [2, 5, 10], [2, 15, 16], [4, 11, 12], [4, 10, 17], [6, 9, 13], [3, 8, 18], [8], [3, 10], [5], [7], [7], [9], [11], []]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 8, 15], [1, 6, 10], [2, 5, 16], [2, 17, 18], [4, 9, 16], [8, 10, 11], [5, 9, 11], [9, 10, 12], [11], [3], [3], [4], [6, 8], [7], [7], []]), []),
  (13, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 13], [1, 5, 11], [1, 4, 12], [2, 7, 8], [3, 6, 8], [6, 7, 9], [8, 14, 15], [2, 11, 12], [4, 10, 16], [5, 10, 17], [3], [9], [9], [11], [12], [], []]), [(709, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 8, 11], [1, 13, 14], [1, 15, 16], [2, 7, 10], [6, 8, 9], [3, 7, 17], [7, 18, 19], [2, 6, 11], [3, 10, 12], [11], [4], [4], [5], [5], [8], [9], [9]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 12], [1, 13, 14], [2, 10, 15], [2, 16, 17], [3, 9, 18], [4, 8, 10], [6, 9, 11], [3, 10, 19], [4], [5], [5], [6], [7], [7], [8], [11]]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 13], [1, 14, 15], [2, 10, 16], [2, 12, 17], [3, 9, 18], [4, 8, 10], [6, 9, 11], [3, 10, 12], [7, 11], [4], [5], [5], [6], [7], [8], []]), [(687, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (688, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 13, 15, 14, 16, 18])]),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 13], [1, 9, 14], [1, 11, 15], [2, 10, 16], [2, 17, 18], [3, 9, 11], [4, 8, 10], [6, 9, 13], [5, 8, 12], [11], [3, 10], [4], [5], [6], [7], [7], []]), [])]

private def entries36 : Array Entry := #[
  (12, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 13], [1, 9, 14], [1, 11, 12], [2, 10, 15], [2, 16, 17], [3, 9, 11], [4, 8, 10], [6, 9, 13], [5, 8, 12], [5, 11], [3, 10], [4], [6], [7], [7], [], []]), [(689, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 13, 14, 15, 16, 17])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 11, 13], [1, 14, 15], [1, 16, 17], [2, 7, 10], [6, 8, 9], [7, 9, 18], [7, 8, 19], [2, 6, 11], [3, 10, 12], [11], [3], [4], [4], [5], [5], [8], [9]]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 11, 12], [1, 13, 14], [1, 15, 16], [2, 7, 10], [6, 8, 9], [7, 9, 17], [7, 8, 18], [2, 6, 11], [3, 10, 12], [3, 11], [4], [4], [5], [5], [8], [9], []]), [(690, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 13, 14, 15, 16, 17, 18])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 13], [0, 10, 11], [1, 14, 15], [1, 16, 17], [2, 7, 10], [6, 8, 9], [7, 9, 18], [7, 8, 19], [3, 6, 11], [3, 10, 12], [11], [2], [4], [4], [5], [5], [8], [9]]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 10, 11], [1, 13, 14], [1, 15, 16], [2, 7, 10], [6, 8, 9], [7, 9, 17], [7, 8, 18], [3, 6, 11], [3, 10, 12], [2, 11], [4], [4], [5], [5], [8], [9], []]), [(691, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 13, 14, 15, 16, 17, 18])]),
  (13, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 13], [1, 5, 8], [1, 4, 11], [2, 7, 14], [2, 6, 15], [4, 9, 10], [8, 12, 16], [3, 8, 11], [5, 10, 12], [9, 11, 17], [3], [6], [7], [9], [12], [], []]), [(710, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (711, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 14, 15, 16, 17]), (712, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]), (711, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 12, 13, 18, 15, 14, 16, 17])]),
  (11, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 11, 12], [1, 13, 14], [2, 10, 15], [2, 16, 17], [3, 18, 19], [3, 12, 13], [6, 15, 16], [4], [4, 9], [5, 9], [5], [6, 10], [7, 10], [7], [8], [8]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 11], [1, 13, 14], [1, 15, 16], [2, 12, 17], [2, 8, 9], [7, 9, 10], [3, 7, 8], [8, 18, 19], [3, 13, 15], [6], [4, 11], [4], [5, 11], [5], [6], [10], [10]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 8, 11], [1, 13, 14], [1, 15, 16], [2, 7, 8], [6, 8, 9], [3, 6, 7], [7, 17, 18], [2, 12, 13], [3, 15, 19], [10], [4, 10], [4], [5, 11], [5], [9], [9], [11]]), [(735, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (12, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 7, 13], [2, 10, 11], [3, 7, 8], [4, 6, 9], [6, 14, 15], [7, 16, 17], [5, 12, 18], [5, 13, 19], [3, 10], [4, 11], [8], [8], [9], [9], [10], [11]]), [(713, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 13, 14, 15, 16, 17, 19]), (713, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 13, 15, 14, 16, 17, 19])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 7, 13], [1, 5, 10], [1, 4, 11], [2, 7, 8], [3, 6, 9], [6, 14, 15], [7, 16, 17], [4, 18, 19], [5, 12, 13], [2, 11], [3, 11], [8], [8], [9], [9], [10], [10]]), [(702, [2, 0, 6, 12, 1, 3, 7, 8, 5, 11, 4, 10, 9, 17, 16, 13, 14, 15, 18, 19]), (702, [2, 0, 6, 12, 1, 3, 7, 8, 5, 11, 4, 10, 9, 16, 17, 13, 14, 15, 18, 19])]),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 7, 13], [1, 5, 10], [1, 4, 11], [2, 7, 8], [3, 6, 9], [6, 14, 15], [7, 16, 17], [4, 12, 18], [5, 12, 19], [2, 10, 11], [3], [8], [8], [9], [9], [10], [11]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 7, 13], [1, 5, 10], [1, 4, 11], [2, 7, 8], [3, 6, 9], [6, 14, 15], [7, 16, 17], [4, 12, 18], [5, 13, 19], [2, 10], [3, 11], [8], [8], [9], [9], [10], [11]]), [(714, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 13, 15, 14, 16, 18, 19]), (714, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 13, 15, 14, 17, 18, 19])]),
  (12, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 13], [1, 11, 12], [2, 14, 15], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 16, 17], [8, 18, 19], [4, 12, 16], [4, 11], [3], [5], [5], [9, 11], [9], [10], [10]]), [(715, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 13, 15, 14, 17, 18, 19])]),
  (12, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 13], [1, 11, 14], [2, 12, 15], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 16, 17], [8, 18, 19], [4, 12, 16], [5, 11], [3], [4], [5], [9, 11], [9], [10], [10]]), [(716, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 13, 14, 15, 17, 18, 19])]),
  (13, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 14, 15], [2, 16, 17], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 18, 19], [8, 11, 12], [10, 12, 13], [3, 10, 11], [11], [4], [4], [5], [5], [9], [9]]), [])]

private def entries37 : Array Entry := #[
  (13, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 11], [1, 14, 15], [2, 16, 17], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 11, 12], [8, 11, 13], [3, 9, 10], [9, 18, 19], [10], [4], [4], [5], [5], [12], [12]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 5, 8], [1, 4, 11], [2, 14, 15], [2, 8, 10], [4, 7, 9], [8, 16, 17], [7, 18, 19], [5, 12, 16], [3, 11], [3], [6], [6], [9, 11], [9], [10], [10]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 5, 8], [1, 4, 15], [2, 11, 16], [2, 8, 10], [4, 7, 9], [8, 17, 18], [7, 16, 19], [6, 12, 13], [11], [3, 11], [3], [5], [6, 10], [9], [9], [10]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 5, 8], [1, 4, 15], [2, 11, 12], [2, 8, 10], [4, 7, 9], [8, 16, 17], [7, 12, 18], [6, 12, 19], [6, 10, 11], [3], [3], [5], [9], [9], [10], [11]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 5, 8], [1, 4, 15], [2, 11, 16], [2, 8, 10], [4, 7, 9], [8, 12, 17], [7, 16, 18], [6, 18, 19], [9], [3], [3], [5], [6, 10], [9], [10, 11], [11]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 5, 8], [1, 4, 15], [2, 16, 17], [2, 8, 10], [4, 7, 9], [8, 11, 18], [7, 18, 19], [9, 12, 15], [11], [3], [3], [5, 11], [6], [6], [9, 10], [10]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 14, 15], [1, 5, 8], [1, 4, 13], [2, 16, 17], [2, 8, 10], [4, 7, 9], [8, 11, 12], [7, 12, 18], [9, 12, 19], [9, 10, 11], [5], [3], [3], [6], [6], [10], [11]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 5, 8], [1, 4, 12], [2, 15, 16], [2, 8, 10], [4, 7, 9], [8, 11, 17], [7, 17, 18], [9, 18, 19], [5], [3], [3], [6], [6], [9, 10], [10, 11], [11]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 5, 10], [1, 4, 13], [2, 7, 11], [2, 6, 8], [3, 7, 9], [3, 8, 12], [4, 14, 15], [6, 16, 17], [9, 18, 19], [5], [10], [10], [11], [11], [12], [12]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 5, 10], [1, 4, 13], [2, 7, 8], [2, 6, 9], [3, 6, 11], [3, 7, 12], [4, 14, 15], [8, 16, 17], [9, 18, 19], [5], [10], [10], [11], [11], [12], [12]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 8], [1, 9, 11], [1, 6, 7], [2, 5, 12], [3, 5, 8], [3, 7, 9], [4, 8, 13], [2, 14, 15], [4, 16, 17], [6, 18, 19], [9], [10], [10], [11], [11], [12], [12]]), []),
  (12, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 13, 14], [2, 7, 12], [3, 8, 9], [5, 15, 16], [6, 9, 10], [6, 8, 11], [8, 17, 18], [9, 17, 19], [3, 5], [4], [4], [7], [7], [10, 11], [10], [11]]), [(717, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18, 19]), (717, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 13, 16, 15, 17, 18, 19]), (697, [3, 6, 0, 12, 8, 9, 1, 2, 5, 7, 10, 4, 11, 17, 15, 16, 18, 13, 14, 19])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 13, 14], [1, 6, 9], [2, 5, 15], [2, 8, 9], [7, 16, 17], [5, 7, 10], [9, 18, 19], [3, 12, 13], [3, 11], [4, 11], [4], [6], [8], [8], [10], [10]]), [(718, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 13, 14], [1, 6, 9], [2, 5, 15], [2, 8, 9], [7, 16, 17], [5, 7, 10], [9, 18, 19], [3, 13, 16], [3], [4, 11], [4], [6], [8, 11], [8], [10], [10]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 9, 13], [1, 7, 12], [1, 14, 15], [2, 7, 9], [4, 6, 8], [7, 16, 17], [3, 6, 11], [2, 13, 18], [9, 16, 19], [4], [3, 10], [5], [5], [8, 11], [8], [10], [11]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 9, 13], [1, 7, 12], [1, 14, 15], [2, 7, 9], [4, 6, 8], [7, 16, 17], [3, 6, 11], [2, 13, 18], [9, 18, 19], [4], [3, 10], [5], [5], [8], [8], [10, 11], [11]]), [])]

private def entries38 : Array Entry := #[
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 9, 11], [1, 7, 13], [1, 14, 15], [2, 7, 9], [4, 6, 8], [7, 16, 17], [3, 6, 12], [2, 13, 18], [3, 14, 19], [9], [4, 10], [5, 11], [5], [8], [8], [10], [11]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 11], [0, 9, 13], [1, 7, 14], [1, 10, 15], [2, 7, 9], [4, 6, 8], [7, 16, 17], [3, 6, 15], [5, 18, 19], [2, 12, 13], [11], [3, 11], [4], [5, 9], [8], [8], [10], [10]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 11], [0, 9, 12], [1, 7, 13], [1, 10, 14], [2, 7, 9], [4, 6, 8], [7, 15, 16], [3, 6, 14], [5, 17, 18], [2, 13, 19], [3], [4, 11], [5, 9], [8], [8], [10], [10], [11]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 13], [0, 14, 15], [1, 5, 7], [1, 4, 8], [2, 7, 8], [4, 6, 9], [5, 6, 10], [7, 10, 11], [8, 9, 12], [9, 16, 17], [10, 18, 19], [2], [3], [3], [11], [11], [12], [12]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 10], [1, 8, 11], [1, 13, 14], [2, 12, 15], [2, 8, 16], [4, 7, 9], [3, 8, 17], [3, 18, 19], [4, 15, 16], [6], [5], [5], [6, 11], [7, 11], [9], [10], [10]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 8, 15], [1, 9, 16], [2, 17, 18], [2, 8, 19], [4, 7, 9], [5, 8, 10], [9, 11, 12], [10, 12, 19], [10, 11], [3], [3], [4], [5], [6], [6], [7, 11]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 8, 9], [1, 15, 16], [2, 17, 18], [2, 8, 15], [4, 7, 9], [4, 8, 10], [9, 11, 12], [10, 12, 19], [10, 11], [3], [3], [5, 7], [5], [6], [6], [11]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 12, 13], [1, 14, 15], [2, 13, 14], [2, 8, 10], [3, 7, 9], [3, 8, 11], [7, 16, 17], [9, 18, 19], [4], [4, 6], [5, 6], [5], [10], [10], [11], [11]]), []),
  (13, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 8], [1, 10, 11], [2, 7, 8], [3, 12, 13], [5, 8, 9], [3, 5, 7], [7, 14, 15], [4, 11, 16], [4, 10, 17], [6, 18, 19], [6], [9], [9], [10], [11], [12], [12]]), []),
  (13, (19, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 8], [1, 10, 11], [2, 7, 8], [3, 12, 13], [5, 8, 9], [3, 5, 7], [7, 14, 15], [4, 11, 16], [4, 10, 17], [6, 13, 18], [6, 12], [9], [9], [10], [11], [12], []]), [(719, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 15, 14, 16, 17, 19])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 13], [1, 5, 8], [1, 4, 11], [2, 12, 14], [2, 9, 10], [4, 15, 16], [7, 13, 17], [3, 7, 18], [5, 15, 19], [6], [3, 9], [6], [8, 11], [8], [9], [10], [11]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 13], [1, 5, 8], [1, 4, 11], [2, 14, 15], [2, 13, 16], [4, 9, 10], [8, 12, 17], [3, 8, 18], [5, 12, 19], [9, 11], [3, 7], [6], [6], [7], [9], [10], [11]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 5, 8], [1, 4, 13], [2, 14, 15], [2, 11, 12], [4, 9, 10], [8, 16, 17], [3, 8, 13], [7, 18, 19], [3, 7], [5, 10], [6], [6], [9], [9], [11], [11]]), [(720, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (720, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 14, 16, 17, 18, 19])]),
  (13, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 5, 8], [1, 4, 14], [2, 15, 16], [2, 11, 12], [4, 9, 10], [8, 17, 18], [3, 8, 14], [7, 12, 13], [3, 7, 11], [11], [5, 10], [6], [6], [9], [9], []]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 13], [1, 8, 9], [1, 6, 14], [2, 5, 10], [2, 15, 16], [4, 17, 18], [4, 10, 12], [6, 9, 13], [3, 14, 19], [9], [3, 10], [5, 11], [7], [7], [8], [8], [11]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 8, 9], [1, 6, 12], [2, 5, 10], [2, 15, 16], [4, 13, 17], [4, 10, 18], [6, 9, 11], [10, 15, 19], [5], [3, 8], [3], [7, 11], [7], [8], [9], [11]]), [])]

private def entries39 : Array Entry := #[
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 8, 15], [1, 6, 16], [2, 5, 10], [2, 17, 18], [4, 9, 10], [8, 11, 12], [6, 8, 19], [9, 12, 15], [9, 11], [3], [3], [4, 11], [5], [7], [7], [10]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 13], [1, 8, 12], [1, 6, 14], [2, 5, 10], [2, 15, 16], [4, 9, 10], [8, 17, 18], [6, 8, 13], [3, 12, 19], [4, 11], [3, 10], [5], [7], [7], [9], [9], [11]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 13], [1, 8, 12], [1, 6, 14], [2, 5, 10], [2, 15, 16], [4, 9, 10], [8, 17, 18], [6, 8, 13], [3, 14, 19], [4], [3, 10], [5, 11], [7], [7], [9], [9], [11]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 11], [1, 5, 13], [1, 4, 14], [2, 7, 8], [3, 6, 8], [6, 7, 9], [8, 15, 16], [2, 11, 12], [3, 10, 17], [10, 18, 19], [4], [5], [9], [9], [11], [12], [12]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 13], [1, 5, 11], [1, 4, 14], [2, 7, 8], [3, 6, 8], [6, 7, 9], [8, 15, 16], [2, 11, 12], [4, 10, 17], [10, 18, 19], [3], [5], [9], [9], [11], [12], [12]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 7, 8], [1, 14, 15], [1, 6, 7], [2, 5, 13], [3, 5, 8], [3, 7, 9], [8, 10, 11], [9, 11, 16], [9, 10, 17], [2, 18, 19], [6], [4], [4], [10], [11], [12], [12]]), []),
  (13, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 7, 8], [1, 14, 15], [1, 6, 7], [2, 5, 13], [3, 5, 8], [3, 7, 9], [8, 10, 11], [9, 11, 16], [9, 10, 17], [2, 14, 18], [6], [4, 12], [4], [10], [11], [12], []]), [(736, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 17, 14, 15, 16, 18, 19])]),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 14, 15], [1, 8, 10], [1, 9, 11], [2, 16, 17], [2, 8, 9], [4, 7, 9], [5, 7, 8], [4, 11, 12], [5, 10, 13], [10, 18, 19], [11], [3], [3], [6], [6], [12], [12]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 8, 11], [1, 12, 13], [1, 14, 15], [2, 7, 10], [6, 8, 9], [3, 7, 16], [7, 17, 18], [2, 6, 13], [3, 14, 19], [4], [4, 10], [5, 11], [5], [8], [9], [9], [11]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 8, 10], [1, 11, 13], [1, 14, 15], [2, 7, 10], [6, 8, 9], [3, 7, 16], [7, 17, 18], [3, 6, 13], [4, 14, 19], [2], [4, 10], [5, 11], [5], [8], [9], [9], [11]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 13], [1, 12, 14], [2, 13, 15], [2, 8, 10], [4, 7, 9], [8, 16, 17], [3, 7, 14], [3, 18, 19], [5], [4, 6], [5, 10], [6], [9], [9], [11], [11]]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 13], [1, 14, 15], [2, 13, 16], [2, 8, 10], [4, 7, 9], [8, 17, 18], [3, 7, 14], [3, 12, 15], [11], [4, 6], [5, 10], [5, 11], [6], [9], [9], []]), [(737, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 13, 14, 17, 18, 19])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 12], [1, 9, 13], [1, 14, 15], [2, 10, 16], [2, 17, 18], [3, 9, 14], [4, 8, 10], [6, 9, 11], [10, 17, 19], [3], [4], [5, 8], [5], [6], [7, 11], [7], [11]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 12, 13], [1, 11, 14], [1, 15, 16], [2, 7, 10], [6, 8, 9], [7, 9, 17], [7, 8, 18], [2, 6, 14], [4, 15, 19], [3], [3], [4, 10], [5, 11], [5], [8], [9], [11]]), [(738, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 13], [0, 10, 14], [1, 15, 16], [1, 17, 18], [2, 7, 10], [6, 8, 9], [7, 9, 12], [7, 8, 19], [3, 6, 11], [10, 12, 19], [8, 11], [2], [3], [4], [4], [5], [5], [9, 11]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 13], [0, 10, 11], [1, 12, 14], [1, 15, 16], [2, 7, 10], [6, 8, 9], [7, 9, 17], [7, 8, 18], [3, 6, 14], [3, 13, 19], [4], [2, 11], [4, 10], [5], [5], [8], [9], [11]]), [])]

private def entries40 : Array Entry := #[
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 13], [0, 10, 11], [1, 14, 15], [1, 16, 17], [2, 7, 10], [6, 8, 9], [7, 9, 18], [7, 8, 19], [3, 6, 14], [3, 12, 15], [11], [2], [4, 10], [4, 11], [5], [5], [8], [9]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 13], [1, 14, 15], [1, 16, 17], [2, 12, 14], [2, 8, 13], [7, 9, 10], [3, 8, 10], [8, 9, 11], [10, 18, 19], [6], [3, 7], [4, 6], [4], [5], [5], [11], [11]]), [(739, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 13, 15, 16, 17, 18, 19]), (739, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 13, 15, 17, 16, 18, 19])]),
  (13, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 14, 15], [2, 16, 17], [3, 7, 8], [3, 6, 9], [6, 10, 11], [7, 10, 12], [8, 9, 11], [8, 10, 13], [9, 18, 19], [11], [4], [4], [5], [5], [12], [12]]), []),
  (13, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 13], [1, 7, 14], [2, 15, 16], [3, 7, 8], [4, 6, 9], [6, 10, 11], [7, 10, 12], [8, 9, 11], [8, 10, 17], [9, 18, 19], [3], [4], [5], [5], [11], [12], [12]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 5, 8], [1, 4, 13], [2, 7, 9], [2, 6, 11], [4, 14, 15], [6, 10, 16], [3, 9, 11], [7, 10, 17], [3, 18, 19], [5], [8], [8], [9], [11], [12], [12]]), []),
  (13, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 5, 8], [1, 4, 14], [2, 7, 9], [2, 6, 11], [4, 15, 16], [6, 10, 17], [3, 9, 11], [7, 10, 18], [3, 13, 14], [12], [5, 12], [8], [8], [9], [11], []]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 13], [1, 5, 8], [1, 4, 11], [2, 7, 14], [2, 6, 15], [4, 9, 10], [8, 16, 17], [3, 8, 11], [5, 10, 12], [11, 18, 19], [3], [6], [7], [9], [9], [12], [12]]), [(740, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 14, 15, 16, 18, 19])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 5, 8], [1, 4, 10], [2, 13, 14], [2, 9, 11], [4, 15, 16], [7, 17, 18], [5, 15, 19], [3, 7, 12], [3, 11], [6], [6], [8, 10], [8], [9], [9], [10]]), [(721, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (721, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 13, 15, 16, 17, 18, 19])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 5, 8], [1, 4, 10], [2, 13, 14], [2, 9, 11], [4, 15, 16], [7, 17, 18], [5, 15, 19], [3, 7, 13], [3], [6, 11], [6], [8, 10], [8], [9], [9], [10]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 13], [1, 8, 11], [1, 6, 14], [2, 5, 15], [2, 16, 17], [4, 9, 11], [8, 10, 14], [9, 18, 19], [4, 8, 12], [3, 11], [3], [5, 9], [6], [7], [7], [10], [10]]), [(722, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 13, 14, 16, 17, 18, 19]), (722, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 13, 14, 16, 17, 19, 18])]),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 14, 15], [1, 16, 17], [1, 6, 9], [2, 5, 13], [2, 8, 9], [7, 9, 10], [5, 7, 8], [8, 11, 12], [10, 12, 18], [10, 11, 19], [6], [3], [3], [4], [4], [11], [12]]), [(736, [2, 6, 0, 7, 13, 5, 1, 9, 8, 10, 12, 11, 3, 4, 19, 14, 16, 18, 15, 17]), (736, [2, 6, 0, 7, 13, 5, 1, 9, 8, 10, 12, 11, 3, 4, 19, 14, 17, 18, 15, 16]), (736, [2, 6, 0, 7, 13, 5, 1, 9, 8, 10, 12, 11, 3, 4, 19, 15, 16, 18, 14, 17]), (736, [2, 6, 0, 7, 13, 5, 1, 9, 8, 10, 12, 11, 3, 4, 19, 15, 17, 18, 14, 16])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 11, 13], [1, 7, 14], [1, 12, 15], [2, 7, 13], [4, 6, 8], [7, 9, 11], [8, 16, 17], [2, 14, 18], [3, 8, 19], [5], [3, 6], [4, 10], [5], [9], [9], [10], [11]]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 11, 13], [1, 7, 14], [1, 12, 15], [2, 7, 13], [4, 6, 8], [7, 9, 11], [8, 16, 17], [2, 14, 18], [3, 8, 12], [5, 11], [3, 6], [4, 10], [5], [9], [9], [10], []]), [(723, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 13, 14, 16, 17, 18, 19])]),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 12], [1, 5, 10], [1, 4, 13], [2, 7, 11], [2, 6, 8], [3, 7, 9], [8, 14, 15], [4, 16, 17], [6, 12, 18], [3, 11, 19], [5], [9], [9], [10], [10], [11], [12]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 13], [0, 14, 15], [1, 5, 7], [1, 4, 8], [2, 7, 8], [4, 6, 9], [5, 6, 10], [7, 11, 12], [8, 16, 17], [9, 12, 18], [9, 11, 19], [2], [3], [3], [10], [10], [11], [12]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 13], [1, 8, 14], [1, 11, 15], [2, 16, 17], [2, 8, 18], [4, 7, 9], [8, 12, 19], [3, 11, 13], [5, 10, 12], [9, 11], [3, 10], [4], [5], [6], [6], [7], [9]]), [])]

private def entries41 : Array Entry := #[
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 12], [1, 13, 14], [2, 15, 16], [2, 8, 13], [4, 7, 9], [8, 17, 18], [3, 11, 15], [3, 10, 19], [4], [5, 7], [5], [6, 10], [6], [9], [9], [11]]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 13], [1, 14, 15], [2, 12, 16], [2, 8, 14], [4, 7, 9], [8, 17, 18], [3, 11, 12], [3, 10, 16], [6, 10], [4], [5, 7], [5], [6, 11], [9], [9], []]), [(724, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (725, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 13, 14, 15, 17, 18]), (725, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 13, 14, 15, 18, 17])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 10], [1, 12, 13], [1, 14, 15], [2, 13, 14], [2, 8, 11], [3, 7, 9], [8, 16, 17], [3, 11, 18], [7, 10, 19], [4], [4, 6], [5, 6], [5], [9], [9], [10], [11]]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 10], [1, 13, 14], [1, 15, 16], [2, 13, 15], [2, 8, 11], [3, 7, 9], [8, 12, 17], [3, 11, 18], [7, 10, 18], [9], [4, 6], [4], [5, 6], [5], [9], [10, 11], []]), [(741, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 13, 14, 15, 16, 18, 19]), (742, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 17, 13, 14, 15, 16, 19])]),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 8], [0, 7, 14], [1, 12, 13], [1, 6, 7], [2, 5, 11], [3, 5, 9], [2, 9, 10], [7, 8, 15], [8, 16, 17], [6, 12, 18], [4, 11, 19], [4], [3], [9], [10], [10], [11], [12]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 14], [1, 10, 15], [2, 12, 13], [2, 16, 17], [3, 9, 10], [4, 8, 10], [5, 8, 9], [3, 12, 18], [6, 11, 19], [6], [4], [5], [7], [7], [11], [12]]), []),
  (13, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 14], [1, 10, 15], [2, 12, 16], [2, 17, 18], [3, 9, 10], [4, 8, 10], [5, 8, 9], [3, 12, 13], [6, 11, 16], [11], [4], [5], [6, 12], [7], [7], []]), []),
  (13, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 14], [1, 10, 15], [2, 12, 16], [2, 13, 17], [3, 9, 10], [4, 8, 10], [5, 8, 9], [3, 12, 18], [6, 11, 13], [7, 12], [4], [5], [6], [7], [11], []]), [(726, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 14, 15, 16, 18, 19])]),
  (13, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 14], [1, 10, 15], [2, 12, 16], [2, 17, 18], [3, 9, 10], [4, 8, 10], [5, 8, 9], [3, 12, 13], [6, 11, 13], [11, 12], [4], [5], [6], [7], [7], []]), [(727, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 14, 15, 17, 18, 19])]),
  (13, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 14], [1, 10, 15], [2, 12, 16], [2, 17, 18], [3, 9, 10], [4, 8, 10], [5, 8, 9], [3, 12, 17], [6, 11, 13], [12], [4], [5], [6], [7, 11], [7], []]), []),
  (13, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 14], [1, 10, 15], [2, 12, 13], [2, 16, 17], [3, 9, 10], [4, 8, 10], [5, 8, 9], [3, 12, 16], [6, 11, 13], [6, 12], [4], [5], [7, 11], [7], [], []]), [(728, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 14, 15, 16, 17])]),
  (14, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 14], [1, 10, 15], [2, 12, 16], [2, 13, 17], [3, 9, 10], [4, 8, 10], [5, 8, 9], [3, 12, 13], [6, 11, 13], [7, 11, 12], [4], [5], [6], [7], [], []]), [(743, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (744, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 15, 16, 17]), (745, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 15, 16, 17]), (745, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 13, 12, 14, 18, 15, 17, 16])]),
  (13, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 14], [1, 10, 15], [2, 12, 16], [2, 13, 17], [3, 9, 10], [4, 8, 10], [5, 8, 9], [3, 12, 13], [6, 11, 17], [7, 11], [4], [5], [6], [7, 12], [], []]), [(729, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 14, 15, 16, 17])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 11], [1, 13, 14], [1, 12, 15], [2, 13, 16], [2, 8, 11], [7, 9, 10], [3, 8, 17], [8, 18, 19], [3, 7, 15], [5], [4, 6], [4], [5, 11], [6], [9], [10], [10]]), []),
  (13, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 7], [1, 14, 15], [2, 16, 17], [3, 7, 8], [3, 6, 9], [6, 10, 11], [7, 10, 12], [8, 9, 13], [8, 12, 18], [9, 11, 19], [10], [4], [4], [5], [5], [11], [12]]), []),
  (13, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 14], [1, 7, 15], [2, 16, 17], [3, 7, 8], [4, 6, 9], [6, 10, 11], [7, 10, 12], [8, 9, 13], [8, 12, 18], [9, 11, 19], [10], [3], [4], [5], [5], [11], [12]]), [])]

private def entries42 : Array Entry := #[
  (13, (19, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 14], [1, 7, 15], [2, 16, 17], [3, 7, 8], [4, 6, 9], [6, 10, 11], [7, 10, 12], [8, 9, 18], [8, 12, 13], [9, 11, 13], [11, 12], [3], [4], [5], [5], [10], []]), [(730, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (731, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 14, 15, 17, 18]), (731, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 14, 15, 16, 18])]),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 14], [1, 5, 11], [1, 4, 13], [2, 7, 8], [3, 6, 9], [6, 15, 16], [7, 10, 12], [2, 9, 12], [4, 17, 18], [9, 10, 19], [5], [3], [8], [8], [11], [11], [12]]), []),
  (13, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 13], [1, 5, 11], [1, 4, 14], [2, 7, 8], [3, 6, 9], [6, 15, 16], [7, 10, 12], [2, 9, 12], [4, 17, 18], [9, 10, 15], [3], [5], [8, 12], [8], [11], [11], []]), [(746, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 14, 15], [1, 6, 9], [2, 5, 16], [2, 8, 9], [7, 12, 13], [5, 7, 10], [3, 9, 17], [3, 12, 18], [8, 11, 19], [8], [4], [4], [6], [10], [11], [12]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 15, 16], [1, 17, 18], [2, 11, 19], [2, 8, 13], [7, 9, 10], [8, 10, 11], [8, 9, 12], [6, 9, 15], [10], [3, 7], [3], [4, 11], [4], [5], [5], [6]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 15, 16], [1, 17, 18], [2, 11, 19], [2, 8, 13], [7, 9, 10], [8, 10, 11], [8, 9, 19], [6, 9, 12], [11], [3, 7], [3], [4], [4], [5], [5], [6, 10]]), []),
  (12, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 12, 15], [1, 16, 17], [2, 11, 18], [2, 8, 13], [7, 9, 10], [8, 10, 11], [8, 9, 18], [6, 9, 12], [4, 11], [3, 7], [3], [4], [5], [5], [6, 10], []]), [(732, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 13, 14, 15, 16, 17, 19])]),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 12, 13], [1, 14, 15], [2, 16, 17], [2, 8, 11], [7, 9, 10], [8, 18, 19], [3, 8, 16], [3, 7, 13], [4], [4, 11], [5], [5], [6, 10], [6], [9], [9]]), []),
  (13, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 14, 15], [2, 16, 17], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 11, 18], [8, 11, 19], [9, 10, 12], [3, 11, 13], [12], [4], [4], [5], [5], [9], [10]]), []),
  (13, (19, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 13, 14], [2, 15, 16], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 11, 17], [8, 11, 18], [9, 10, 12], [3, 11, 13], [4, 12], [4], [5], [5], [9], [10], []]), [(733, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 14, 15, 16, 17, 18])]),
  (13, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 13], [0, 9, 11], [1, 7, 14], [1, 10, 15], [2, 7, 9], [4, 6, 8], [7, 16, 17], [3, 6, 15], [5, 11, 12], [3, 10, 12], [10, 11, 18], [2], [4], [5, 9], [8], [8], [12], []]), [(737, [0, 1, 2, 3, 4, 5, 13, 6, 7, 8, 9, 11, 12, 10, 19, 14, 15, 16, 17, 18])]),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 14, 15], [1, 8, 11], [1, 9, 16], [2, 17, 18], [2, 8, 13], [4, 7, 9], [5, 8, 10], [9, 11, 12], [4, 10, 12], [10, 11, 19], [7], [3], [3], [5], [6], [6], [12]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 14], [0, 8, 11], [1, 12, 15], [1, 16, 17], [2, 7, 11], [6, 8, 9], [3, 7, 9], [7, 8, 10], [9, 18, 19], [3, 6, 12], [4, 11, 13], [12], [2], [4], [5], [5], [10], [10]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 14], [0, 8, 11], [1, 15, 16], [1, 17, 18], [2, 7, 11], [6, 8, 9], [3, 7, 9], [7, 8, 10], [9, 12, 19], [3, 6, 12], [10, 11, 13], [12], [2], [4], [4], [5], [5], [10]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 13], [1, 5, 8], [1, 4, 11], [2, 14, 15], [2, 16, 17], [4, 9, 10], [8, 12, 18], [3, 8, 11], [5, 10, 12], [9, 11, 19], [3], [6], [6], [7], [7], [9], [12]]), [(747, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 14, 15, 16, 17, 19]), (747, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 14, 15, 17, 16, 19]), (747, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 15, 14, 16, 17, 19]), (747, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 15, 14, 17, 16, 19])]),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 13], [1, 14, 15], [2, 10, 16], [2, 12, 17], [3, 9, 18], [4, 8, 10], [6, 9, 11], [3, 10, 12], [7, 11, 19], [4], [5], [5], [6], [7], [8], [12]]), [])]

private def entries43 : Array Entry := #[
  (13, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 14], [1, 15, 16], [2, 10, 17], [2, 12, 13], [3, 9, 18], [4, 8, 10], [6, 9, 11], [3, 10, 12], [7, 11, 13], [7, 12], [4], [5], [5], [6], [8], []]), [(734, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18, 19])]),
  (13, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 14], [1, 9, 15], [1, 11, 12], [2, 10, 16], [2, 17, 18], [3, 9, 11], [4, 8, 10], [6, 9, 14], [5, 8, 12], [5, 11, 13], [12], [3, 10], [4], [6], [7], [7], []]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 11, 12], [1, 14, 15], [1, 16, 17], [2, 7, 10], [6, 8, 9], [7, 9, 18], [7, 8, 19], [2, 6, 11], [3, 10, 12], [3, 11, 13], [12], [4], [4], [5], [5], [8], [9]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 10, 11], [1, 14, 15], [1, 16, 17], [2, 7, 10], [6, 8, 9], [7, 9, 18], [7, 8, 19], [3, 6, 11], [3, 10, 12], [2, 11, 13], [12], [4], [4], [5], [5], [8], [9]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 14, 15], [1, 8, 16], [1, 6, 17], [2, 5, 12], [2, 9, 16], [4, 18, 19], [7, 10, 17], [9, 11, 12], [10, 12, 13], [6, 10, 11], [11], [3], [3], [4, 7], [5, 9], [8], [8]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 12, 14], [1, 7, 15], [1, 16, 17], [2, 7, 12], [4, 6, 8], [7, 9, 14], [8, 11, 13], [2, 18, 19], [9, 12, 13], [3, 6, 11], [9, 11], [3, 8], [4], [5], [5], [10], [10]]), []),
  (12, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 13, 14], [1, 7, 15], [1, 16, 17], [2, 7, 13], [4, 6, 8], [7, 9, 14], [8, 11, 12], [2, 18, 19], [9, 12, 15], [9, 11], [3, 6], [3, 8], [4, 11], [5], [5], [10], [10]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 9], [0, 8, 10], [1, 7, 11], [1, 14, 15], [2, 7, 8], [4, 6, 8], [3, 6, 7], [2, 12, 13], [3, 16, 17], [4, 14, 18], [9, 15, 19], [9], [5, 11], [5, 12], [10], [10], [11], [12]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 9], [0, 8, 10], [1, 7, 11], [1, 14, 15], [2, 7, 8], [4, 6, 8], [3, 6, 7], [2, 12, 13], [3, 16, 17], [4, 14, 18], [9, 13, 19], [9, 12], [5, 11], [5], [10], [10], [11], [12]]), []),
  (14, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 13], [1, 5, 10], [1, 4, 12], [2, 7, 11], [2, 6, 8], [3, 7, 9], [8, 14, 15], [4, 13, 16], [6, 17, 18], [5, 13, 19], [3, 10, 12], [9], [9], [10], [11], [11], [12]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 13], [1, 10, 14], [2, 12, 15], [2, 16, 17], [3, 9, 10], [4, 8, 10], [5, 8, 9], [3, 18, 19], [6, 15, 16], [4], [5], [6, 12], [7, 12], [7], [11], [11]]), []),
  (14, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 13], [1, 5, 11], [1, 4, 12], [2, 7, 8], [3, 6, 9], [6, 14, 15], [7, 10, 16], [2, 9, 17], [4, 13, 18], [5, 13, 19], [3, 11, 12], [8], [8], [9], [10], [11], [12]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 14], [1, 5, 11], [1, 4, 15], [2, 7, 8], [3, 6, 9], [6, 16, 17], [7, 10, 13], [2, 9, 13], [4, 12, 14], [11, 18, 19], [9, 10], [3, 11], [5], [8], [8], [12], [12]]), [(748, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 14, 15, 16, 18, 19]), (748, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 14, 15, 17, 18, 19])]),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 14], [0, 10, 15], [1, 5, 8], [1, 4, 9], [2, 7, 8], [6, 16, 17], [4, 6, 12], [5, 10, 13], [3, 9, 11], [10, 18, 19], [8, 13, 16], [9, 12], [2], [3], [7, 12], [7], [11], [11]]), [(749, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (749, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 18])]),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 14], [1, 8, 10], [1, 6, 15], [2, 5, 12], [2, 16, 17], [4, 9, 10], [3, 8, 15], [4, 8, 11], [10, 18, 19], [6, 13, 14], [12], [3, 12], [5, 9], [7], [7], [11], [11]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 13, 14], [1, 8, 12], [1, 9, 10], [2, 15, 16], [2, 8, 9], [4, 7, 15], [5, 7, 10], [5, 9, 11], [10, 17, 18], [4, 16, 19], [3], [3], [6, 8], [6, 12], [11], [11], [12]]), [])]

private def entries44 : Array Entry := #[
  (13, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 7, 13], [2, 10, 11], [3, 7, 8], [4, 6, 9], [6, 14, 15], [7, 16, 17], [5, 11, 18], [5, 10, 19], [3, 13, 14], [4, 12], [8, 12], [8], [9], [9], [10], [11]]), []),
  (13, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 13, 14], [2, 15, 16], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 11, 17], [8, 11, 18], [9, 10, 14], [3, 13, 19], [4, 12], [4, 11], [5], [5], [9], [10], [12]]), []),
  (13, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 14, 15], [2, 13, 16], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 11, 17], [8, 11, 18], [9, 10, 14], [3, 13, 19], [5, 12], [4, 11], [4], [5], [9], [10], [12]]), []),
  (13, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 13, 14], [2, 15, 16], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 11, 17], [8, 11, 18], [9, 10, 17], [3, 13, 19], [4, 12], [4], [5], [5], [9, 11], [10], [12]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 14], [0, 15, 16], [1, 5, 8], [1, 4, 9], [2, 7, 8], [6, 17, 18], [4, 6, 15], [5, 10, 11], [9, 11, 12], [9, 10, 13], [10, 17, 19], [11], [2], [3, 8], [3], [7, 12], [7], [12]]), []),
  (14, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 13], [1, 5, 11], [1, 4, 12], [2, 7, 8], [3, 6, 8], [6, 7, 9], [8, 14, 15], [2, 11, 12], [4, 10, 16], [5, 10, 17], [3, 18, 19], [9], [9], [11], [12], [13], [13]]), []),
  (14, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 13], [1, 5, 8], [1, 4, 11], [2, 7, 14], [2, 6, 15], [4, 9, 10], [8, 12, 16], [3, 8, 11], [5, 10, 12], [9, 11, 17], [3, 18, 19], [6], [7], [9], [12], [13], [13]]), []),
  (14, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 13], [1, 5, 8], [1, 4, 11], [2, 7, 15], [2, 6, 16], [4, 9, 10], [8, 12, 17], [3, 8, 11], [5, 10, 12], [9, 11, 18], [3, 14, 15], [13], [6, 13], [7], [9], [12], []]), []),
  (14, (18, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 13], [1, 5, 8], [1, 4, 11], [2, 7, 14], [2, 6, 15], [4, 9, 10], [8, 12, 16], [3, 8, 11], [5, 10, 12], [9, 11, 17], [3, 14, 15], [6, 13], [7, 13], [9], [12], [], []]), [(750, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18])]),
  (13, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 7, 14], [2, 10, 11], [3, 7, 8], [4, 6, 9], [6, 15, 16], [7, 17, 18], [5, 12, 13], [5, 14, 19], [3, 10, 15], [10], [4, 11], [8, 12], [8], [9], [9], [11]]), [(759, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 14, 15, 16, 17, 18])]),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 7, 14], [1, 5, 10], [1, 4, 11], [2, 7, 8], [3, 6, 9], [6, 15, 16], [7, 13, 17], [4, 12, 18], [5, 14, 19], [2, 10, 17], [9], [3, 11], [8], [8], [9, 12], [10], [11]]), []),
  (13, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 14], [1, 11, 12], [2, 15, 16], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 13, 17], [8, 18, 19], [4, 12, 13], [4, 11, 17], [9, 11], [3], [5], [5], [9, 12], [10], [10]]), [(751, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 14, 15, 16, 18, 19]), (751, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 14, 15, 16, 19, 18])]),
  (13, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 14], [1, 11, 15], [2, 12, 16], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 13, 17], [8, 18, 19], [4, 12, 13], [5, 11, 17], [9, 11], [3], [4], [5], [9, 12], [10], [10]]), [(752, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 14, 15, 16, 17, 19]), (752, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 14, 15, 16, 17, 18])]),
  (13, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 13, 14], [2, 7, 12], [3, 8, 9], [5, 15, 16], [6, 9, 10], [6, 8, 11], [8, 17, 18], [9, 17, 19], [3, 5, 13], [4, 12], [4], [7], [7], [10, 11], [10], [11]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 13, 14], [1, 6, 9], [2, 5, 15], [2, 8, 9], [7, 16, 17], [5, 7, 10], [9, 18, 19], [3, 12, 13], [3, 11, 14], [4, 11], [4, 12], [6], [8], [8], [10], [10]]), [(753, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]), (753, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 18])]),
  (14, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 8], [1, 10, 11], [2, 7, 8], [3, 12, 13], [5, 8, 9], [3, 5, 7], [7, 15, 16], [4, 11, 17], [4, 10, 18], [6, 13, 14], [6, 12, 19], [12], [9], [9], [10], [11], [13]]), [(760, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 15, 16, 17, 18])])]

private def entries45 : Array Entry := #[
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 5, 8], [1, 4, 13], [2, 14, 15], [2, 11, 12], [4, 9, 10], [8, 16, 17], [3, 8, 13], [7, 18, 19], [3, 7, 14], [5, 10], [6, 12], [6], [9], [9], [11], [11]]), [(754, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 14, 15, 17, 18, 19]), (754, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 14, 15, 16, 18, 19])]),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 5, 8], [1, 4, 10], [2, 13, 14], [2, 9, 11], [4, 15, 16], [7, 17, 18], [5, 15, 19], [3, 7, 12], [3, 11, 13], [6, 12], [6], [8, 10], [8], [9], [9], [10]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 14], [1, 8, 11], [1, 6, 15], [2, 5, 13], [2, 16, 17], [4, 9, 11], [8, 10, 15], [9, 18, 19], [4, 8, 12], [3, 11, 18], [6], [3], [5, 9], [7], [7], [10, 12], [10]]), [(761, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 14, 15, 16, 17, 19])]),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 11, 14], [1, 7, 15], [1, 12, 13], [2, 7, 14], [4, 6, 8], [7, 9, 11], [8, 16, 17], [2, 15, 18], [3, 8, 12], [5, 11, 19], [5], [3, 6], [4, 10], [9], [9], [10], [12]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 13], [1, 14, 15], [2, 12, 16], [2, 8, 14], [4, 7, 9], [8, 17, 18], [3, 11, 12], [3, 10, 16], [6, 10, 19], [4], [5, 7], [5], [6, 11], [9], [9], [12]]), []),
  (13, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 14], [1, 15, 16], [2, 12, 13], [2, 8, 15], [4, 7, 9], [8, 17, 18], [3, 11, 12], [3, 10, 13], [6, 10, 17], [6, 11], [4], [5, 7], [5], [9, 12], [9], []]), [(755, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 14, 15, 16, 18, 19])]),
  (14, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 15], [1, 10, 16], [2, 12, 17], [2, 13, 14], [3, 9, 10], [4, 8, 10], [5, 8, 9], [3, 12, 18], [6, 11, 13], [7, 12, 19], [7], [4], [5], [6], [11], [13]]), []),
  (14, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 15], [1, 10, 16], [2, 12, 14], [2, 17, 18], [3, 9, 10], [4, 8, 10], [5, 8, 9], [3, 12, 13], [6, 11, 13], [11, 12, 19], [6], [4], [5], [7], [7], [13]]), []),
  (14, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 15], [1, 10, 16], [2, 12, 13], [2, 17, 18], [3, 9, 10], [4, 8, 10], [5, 8, 9], [3, 12, 17], [6, 11, 13], [6, 12, 14], [13], [4], [5], [7, 11], [7], []]), []),
  (14, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 15], [1, 10, 16], [2, 12, 17], [2, 13, 18], [3, 9, 10], [4, 8, 10], [5, 8, 9], [3, 12, 13], [6, 11, 18], [7, 11, 14], [13], [4], [5], [6], [7, 12], []]), []),
  (14, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 14], [1, 7, 15], [2, 16, 17], [3, 7, 8], [4, 6, 9], [6, 10, 11], [7, 10, 12], [8, 9, 18], [8, 12, 13], [9, 11, 13], [11, 12, 19], [3], [4], [5], [5], [10], [13]]), [(762, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 15, 17, 18, 19]), (762, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 15, 16, 18, 19])]),
  (14, (19, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 15], [1, 7, 16], [2, 14, 17], [3, 7, 8], [4, 6, 9], [6, 10, 11], [7, 10, 12], [8, 9, 18], [8, 12, 13], [9, 11, 13], [11, 12, 14], [5, 13], [3], [4], [5], [10], []]), [(756, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 15, 16, 18, 19]), (757, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 15, 16, 18]), (758, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 15, 16, 17])]),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 14, 15], [1, 12, 16], [1, 17, 18], [2, 11, 13], [2, 8, 14], [7, 9, 10], [8, 10, 11], [8, 9, 13], [6, 9, 12], [4, 11, 19], [6, 10], [3, 7], [3], [4], [5], [5], [12]]), []),
  (14, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 13, 15], [2, 16, 17], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 11, 18], [8, 11, 19], [9, 10, 12], [3, 11, 13], [4, 12, 14], [13], [4], [5], [5], [9], [10]]), []),
  (14, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 14], [1, 15, 16], [2, 10, 17], [2, 12, 13], [3, 9, 18], [4, 8, 10], [6, 9, 11], [3, 10, 12], [7, 11, 13], [7, 12, 19], [4], [5], [5], [6], [8], [13]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 8, 11], [1, 13, 14], [1, 15, 16], [2, 7, 8], [6, 8, 9], [3, 6, 7], [7, 17, 18], [2, 12, 13], [3, 15, 19], [10, 14, 16], [4, 10], [4, 12], [5, 11], [5, 12], [9], [9], [11]]), [])]

private def entries46 : Array Entry := #[
  (14, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 12], [0, 7, 8], [1, 15, 16], [1, 6, 7], [2, 5, 13], [3, 5, 8], [3, 7, 9], [8, 10, 11], [9, 11, 14], [9, 10, 17], [2, 15, 18], [6, 16, 19], [10], [4, 12], [4, 13], [11], [12], [13]]), []),
  (14, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 15], [1, 13, 16], [2, 14, 15], [2, 8, 10], [4, 7, 9], [8, 17, 18], [3, 7, 16], [3, 12, 13], [11, 13, 19], [5, 11, 12], [6], [4, 6], [5, 10], [9], [9], [12]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 12, 13], [1, 11, 14], [1, 15, 16], [2, 7, 10], [6, 8, 9], [7, 9, 17], [7, 8, 18], [2, 6, 14], [4, 15, 19], [3, 13, 16], [3, 12], [4, 10], [5, 11], [5, 12], [8], [9], [11]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 9, 14], [1, 13, 15], [1, 16, 17], [2, 12, 13], [2, 8, 14], [7, 9, 10], [3, 8, 10], [8, 9, 11], [10, 18, 19], [6, 15, 16], [4, 6], [3, 7], [4, 12], [5, 12], [5], [11], [11]]), []),
  (14, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 13], [1, 5, 8], [1, 4, 11], [2, 7, 15], [2, 6, 16], [4, 9, 10], [8, 14, 17], [3, 8, 11], [5, 10, 12], [11, 18, 19], [3, 15, 16], [9], [6, 13], [7, 13], [9], [12], [12]]), []),
  (13, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 10], [1, 14, 15], [1, 16, 17], [2, 14, 16], [2, 8, 11], [3, 7, 9], [8, 12, 13], [3, 11, 18], [7, 10, 18], [9, 13, 19], [9, 12], [4, 6], [4], [5, 6], [5], [10, 11], [12]]), []),
  (14, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 10], [1, 15, 16], [1, 17, 18], [2, 15, 17], [2, 8, 11], [3, 7, 9], [8, 12, 14], [3, 11, 13], [7, 10, 13], [9, 13, 19], [10, 11, 12], [9], [4, 6], [4], [5, 6], [5], [12]]), []),
  (15, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 14], [1, 10, 15], [2, 12, 16], [2, 13, 17], [3, 9, 10], [4, 8, 10], [5, 8, 9], [3, 12, 13], [6, 11, 13], [7, 11, 12], [4, 18, 19], [5], [6], [7], [14], [14]]), []),
  (15, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 14], [1, 10, 16], [2, 12, 17], [2, 13, 18], [3, 9, 10], [4, 8, 10], [5, 8, 9], [3, 12, 13], [6, 11, 13], [7, 11, 12], [4, 15, 16], [14], [5, 14], [6], [7], []]), []),
  (15, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 11], [1, 9, 14], [1, 10, 16], [2, 12, 17], [2, 13, 18], [3, 9, 10], [4, 8, 10], [5, 8, 9], [3, 12, 13], [6, 11, 13], [7, 11, 12], [4, 15, 17], [14], [5], [6, 14], [7], []]), []),
  (14, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 13], [1, 5, 11], [1, 4, 14], [2, 7, 8], [3, 6, 9], [6, 15, 16], [7, 10, 12], [2, 9, 12], [4, 17, 18], [9, 10, 15], [3, 14, 19], [5, 13], [8, 12], [8], [11], [11], [13]]), []),
  (14, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 13], [1, 5, 8], [1, 4, 11], [2, 15, 16], [2, 17, 18], [4, 9, 10], [8, 12, 14], [3, 8, 11], [5, 10, 12], [9, 11, 19], [3, 15, 17], [9], [6, 13], [6], [7, 13], [7], [12]]), []),
  (14, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 10], [0, 7, 15], [1, 5, 11], [1, 4, 16], [2, 7, 8], [3, 6, 9], [6, 14, 17], [7, 10, 13], [2, 9, 13], [4, 12, 15], [11, 18, 19], [9, 10, 17], [8], [3, 11], [5], [8, 13], [12], [12]]), []),
  (14, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 14], [0, 10, 15], [1, 5, 8], [1, 4, 9], [2, 7, 8], [6, 16, 17], [4, 6, 12], [5, 10, 13], [3, 9, 11], [10, 18, 19], [8, 13, 16], [9, 12, 18], [2], [3], [7, 12], [7], [11, 13], [11]]), [(765, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 15, 16, 17, 19])]),
  (15, (19, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 13], [1, 5, 8], [1, 4, 11], [2, 7, 14], [2, 6, 16], [4, 9, 10], [8, 12, 15], [3, 8, 11], [5, 10, 12], [9, 11, 17], [3, 14, 16], [6, 13, 18], [9], [7, 13], [12], [14], []]), []),
  (14, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 15], [1, 11, 12], [2, 16, 17], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 13, 14], [8, 18, 19], [4, 12, 13], [4, 11, 14], [9, 11, 18], [9, 12], [3], [5], [5], [10, 13], [10]]), [])]

private def entries47 : Array Entry := #[
  (14, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 15], [1, 11, 16], [2, 12, 17], [3, 7, 8], [6, 8, 9], [6, 7, 10], [7, 13, 18], [8, 14, 19], [4, 12, 13], [5, 11, 18], [9, 11, 14], [10, 13], [3], [4], [5], [9, 12], [10]]), []),
  (14, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 11, 12], [1, 13, 14], [1, 6, 9], [2, 5, 15], [2, 8, 9], [7, 16, 17], [5, 7, 10], [9, 18, 19], [3, 12, 13], [3, 11, 14], [4, 11, 18], [4, 12], [6], [8], [8], [10, 13], [10]]), []),
  (14, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 12], [1, 5, 8], [1, 4, 13], [2, 15, 16], [2, 11, 12], [4, 9, 10], [8, 14, 17], [3, 8, 13], [7, 18, 19], [3, 7, 15], [5, 10, 14], [9, 13], [6, 12], [6], [9], [11], [11]]), []),
  (14, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 10, 11], [1, 8, 15], [1, 16, 17], [2, 12, 13], [2, 8, 16], [4, 7, 9], [8, 14, 18], [3, 11, 12], [3, 10, 13], [6, 10, 14], [6, 11, 19], [9, 12], [4], [5, 7], [5], [9], [13]]), []),
  (15, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 16], [1, 7, 17], [2, 14, 15], [3, 7, 8], [4, 6, 9], [6, 10, 11], [7, 10, 12], [8, 9, 18], [8, 12, 13], [9, 11, 13], [11, 12, 14], [5, 13, 19], [5], [3], [4], [10], [14]]), []),
  (15, (19, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 16], [1, 7, 17], [2, 14, 15], [3, 7, 8], [4, 6, 9], [6, 10, 11], [7, 10, 12], [8, 9, 18], [8, 12, 13], [9, 11, 13], [11, 12, 14], [5, 13, 15], [5, 14], [3], [4], [10], []]), [(763, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (15, (19, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 16], [1, 7, 17], [2, 14, 18], [3, 7, 8], [4, 6, 9], [6, 10, 11], [7, 10, 12], [8, 9, 15], [8, 12, 13], [9, 11, 13], [11, 12, 14], [5, 13, 15], [10, 14], [3], [4], [5], []]), [(764, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]),
  (14, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 12], [1, 7, 15], [2, 10, 11], [3, 7, 8], [4, 6, 9], [6, 16, 17], [7, 18, 19], [5, 12, 13], [5, 14, 15], [3, 10, 16], [10, 14, 17], [11, 13], [4, 11], [8, 12], [8, 13], [9], [9]]), []),
  (15, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 8], [1, 10, 11], [2, 7, 8], [3, 12, 13], [5, 8, 9], [3, 5, 7], [7, 16, 17], [4, 11, 18], [4, 10, 19], [6, 13, 14], [6, 12, 15], [12, 18, 19], [13], [9], [9], [10, 14], [11, 14]]), []),
  (14, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 12, 15], [1, 8, 11], [1, 6, 16], [2, 5, 13], [2, 17, 18], [4, 9, 11], [8, 10, 16], [9, 14, 19], [4, 8, 12], [3, 11, 14], [6, 15, 19], [10, 12], [3, 13], [5, 9], [7], [7], [10, 13]]), []),
  (15, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 14], [1, 7, 16], [2, 15, 17], [3, 7, 8], [4, 6, 9], [6, 10, 11], [7, 10, 12], [8, 9, 18], [8, 12, 13], [9, 11, 13], [11, 12, 19], [3, 15, 18], [5, 14], [4], [5], [10, 14], [13]]), []),
  (16, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 16], [1, 7, 17], [2, 14, 15], [3, 7, 8], [4, 6, 9], [6, 10, 11], [7, 10, 12], [8, 9, 18], [8, 12, 13], [9, 11, 13], [11, 12, 14], [5, 13, 15], [5, 14, 19], [3], [4], [10], [15]]), []),
  (16, (20, #[[1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 6, 16], [1, 7, 17], [2, 14, 18], [3, 7, 8], [4, 6, 9], [6, 10, 11], [7, 10, 12], [8, 9, 15], [8, 12, 13], [9, 11, 13], [11, 12, 14], [5, 13, 15], [10, 14, 19], [3], [4], [5], [15]]), []),
  (15, (20, #[[1, 2, 3], [0, 4, 5], [0, 6, 14], [0, 10, 16], [1, 5, 8], [1, 4, 9], [2, 7, 8], [6, 17, 18], [4, 6, 12], [5, 10, 13], [3, 9, 11], [10, 15, 19], [8, 13, 17], [9, 12, 15], [2, 16, 19], [11, 13], [3, 14], [7, 12], [7], [11, 14]]), [])]

private def certificate : Certificate := #[
  entries00, entries01, entries02, entries03, entries04, entries05, entries06, entries07,
  entries08, entries09, entries10, entries11, entries12, entries13, entries14, entries15,
  entries16, entries17, entries18, entries19, entries20, entries21, entries22, entries23,
  entries24, entries25, entries26, entries27, entries28, entries29, entries30, entries31,
  entries32, entries33, entries34, entries35, entries36, entries37, entries38, entries39,
  entries40, entries41, entries42, entries43, entries44, entries45, entries46, entries47]

-- Check these groups in order to bound the memory used by the kernel.
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked000 : checkEntries certificate 766 0 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked005 : checkEntries certificate 766 5 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked010 : checkEntries certificate 766 10 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked015 : checkEntries certificate 766 15 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked020 : checkEntries certificate 766 20 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked025 : checkEntries certificate 766 25 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked030 : checkEntries certificate 766 30 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked035 : checkEntries certificate 766 35 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked040 : checkEntries certificate 766 40 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked045 : checkEntries certificate 766 45 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked050 : checkEntries certificate 766 50 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked055 : checkEntries certificate 766 55 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked060 : checkEntries certificate 766 60 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked065 : checkEntries certificate 766 65 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked070 : checkEntries certificate 766 70 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked075 : checkEntries certificate 766 75 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked080 : checkEntries certificate 766 80 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked085 : checkEntries certificate 766 85 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked090 : checkEntries certificate 766 90 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked095 : checkEntries certificate 766 95 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked100 : checkEntries certificate 766 100 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked105 : checkEntries certificate 766 105 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked110 : checkEntries certificate 766 110 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked115 : checkEntries certificate 766 115 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked120 : checkEntries certificate 766 120 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked125 : checkEntries certificate 766 125 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked130 : checkEntries certificate 766 130 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked135 : checkEntries certificate 766 135 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked140 : checkEntries certificate 766 140 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked145 : checkEntries certificate 766 145 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked150 : checkEntries certificate 766 150 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked155 : checkEntries certificate 766 155 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked160 : checkEntries certificate 766 160 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked165 : checkEntries certificate 766 165 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked170 : checkEntries certificate 766 170 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked175 : checkEntries certificate 766 175 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked180 : checkEntries certificate 766 180 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked185 : checkEntries certificate 766 185 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked190 : checkEntries certificate 766 190 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked195 : checkEntries certificate 766 195 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked200 : checkEntries certificate 766 200 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked205 : checkEntries certificate 766 205 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked210 : checkEntries certificate 766 210 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked215 : checkEntries certificate 766 215 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked220 : checkEntries certificate 766 220 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked225 : checkEntries certificate 766 225 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked230 : checkEntries certificate 766 230 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked235 : checkEntries certificate 766 235 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked240 : checkEntries certificate 766 240 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked245 : checkEntries certificate 766 245 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked250 : checkEntries certificate 766 250 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked255 : checkEntries certificate 766 255 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked260 : checkEntries certificate 766 260 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked265 : checkEntries certificate 766 265 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked270 : checkEntries certificate 766 270 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked275 : checkEntries certificate 766 275 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked280 : checkEntries certificate 766 280 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked285 : checkEntries certificate 766 285 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked290 : checkEntries certificate 766 290 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked295 : checkEntries certificate 766 295 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked300 : checkEntries certificate 766 300 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked305 : checkEntries certificate 766 305 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked310 : checkEntries certificate 766 310 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked315 : checkEntries certificate 766 315 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked320 : checkEntries certificate 766 320 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked325 : checkEntries certificate 766 325 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked330 : checkEntries certificate 766 330 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked335 : checkEntries certificate 766 335 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked340 : checkEntries certificate 766 340 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked345 : checkEntries certificate 766 345 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked350 : checkEntries certificate 766 350 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked355 : checkEntries certificate 766 355 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked360 : checkEntries certificate 766 360 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked365 : checkEntries certificate 766 365 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked370 : checkEntries certificate 766 370 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked375 : checkEntries certificate 766 375 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked380 : checkEntries certificate 766 380 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked385 : checkEntries certificate 766 385 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked390 : checkEntries certificate 766 390 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked395 : checkEntries certificate 766 395 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked400 : checkEntries certificate 766 400 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked405 : checkEntries certificate 766 405 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked410 : checkEntries certificate 766 410 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked415 : checkEntries certificate 766 415 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked420 : checkEntries certificate 766 420 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked425 : checkEntries certificate 766 425 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked430 : checkEntries certificate 766 430 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked435 : checkEntries certificate 766 435 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked440 : checkEntries certificate 766 440 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked445 : checkEntries certificate 766 445 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked450 : checkEntries certificate 766 450 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked455 : checkEntries certificate 766 455 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked460 : checkEntries certificate 766 460 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked465 : checkEntries certificate 766 465 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked470 : checkEntries certificate 766 470 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked475 : checkEntries certificate 766 475 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked480 : checkEntries certificate 766 480 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked485 : checkEntries certificate 766 485 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked490 : checkEntries certificate 766 490 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked495 : checkEntries certificate 766 495 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked500 : checkEntries certificate 766 500 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked505 : checkEntries certificate 766 505 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked510 : checkEntries certificate 766 510 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked515 : checkEntries certificate 766 515 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked520 : checkEntries certificate 766 520 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked525 : checkEntries certificate 766 525 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked530 : checkEntries certificate 766 530 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked535 : checkEntries certificate 766 535 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked540 : checkEntries certificate 766 540 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked545 : checkEntries certificate 766 545 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked550 : checkEntries certificate 766 550 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked555 : checkEntries certificate 766 555 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked560 : checkEntries certificate 766 560 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked565 : checkEntries certificate 766 565 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked570 : checkEntries certificate 766 570 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked575 : checkEntries certificate 766 575 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked580 : checkEntries certificate 766 580 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked585 : checkEntries certificate 766 585 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked590 : checkEntries certificate 766 590 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked595 : checkEntries certificate 766 595 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked600 : checkEntries certificate 766 600 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked605 : checkEntries certificate 766 605 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked610 : checkEntries certificate 766 610 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked615 : checkEntries certificate 766 615 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked620 : checkEntries certificate 766 620 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked625 : checkEntries certificate 766 625 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked630 : checkEntries certificate 766 630 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked635 : checkEntries certificate 766 635 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked640 : checkEntries certificate 766 640 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked645 : checkEntries certificate 766 645 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked650 : checkEntries certificate 766 650 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked655 : checkEntries certificate 766 655 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked660 : checkEntries certificate 766 660 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked665 : checkEntries certificate 766 665 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked670 : checkEntries certificate 766 670 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked675 : checkEntries certificate 766 675 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked680 : checkEntries certificate 766 680 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked685 : checkEntries certificate 766 685 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked690 : checkEntries certificate 766 690 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked695 : checkEntries certificate 766 695 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked700 : checkEntries certificate 766 700 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked705 : checkEntries certificate 766 705 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked710 : checkEntries certificate 766 710 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked715 : checkEntries certificate 766 715 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked720 : checkEntries certificate 766 720 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked725 : checkEntries certificate 766 725 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked730 : checkEntries certificate 766 730 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked735 : checkEntries certificate 766 735 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked740 : checkEntries certificate 766 740 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked745 : checkEntries certificate 766 745 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked750 : checkEntries certificate 766 750 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked755 : checkEntries certificate 766 755 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked760 : checkEntries certificate 766 760 5 = true := by
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def checked765 : checkEntries certificate 766 765 1 = true := by
  decide +kernel

private theorem joined000 : checkEntries certificate 766 0 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked000 checked005

private theorem joined001 : checkEntries certificate 766 10 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked010 checked015

private theorem joined002 : checkEntries certificate 766 20 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked020 checked025

private theorem joined003 : checkEntries certificate 766 30 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked030 checked035

private theorem joined004 : checkEntries certificate 766 40 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked040 checked045

private theorem joined005 : checkEntries certificate 766 50 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked050 checked055

private theorem joined006 : checkEntries certificate 766 60 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked060 checked065

private theorem joined007 : checkEntries certificate 766 70 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked070 checked075

private theorem joined008 : checkEntries certificate 766 80 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked080 checked085

private theorem joined009 : checkEntries certificate 766 90 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked090 checked095

private theorem joined010 : checkEntries certificate 766 100 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked100 checked105

private theorem joined011 : checkEntries certificate 766 110 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked110 checked115

private theorem joined012 : checkEntries certificate 766 120 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked120 checked125

private theorem joined013 : checkEntries certificate 766 130 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked130 checked135

private theorem joined014 : checkEntries certificate 766 140 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked140 checked145

private theorem joined015 : checkEntries certificate 766 150 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked150 checked155

private theorem joined016 : checkEntries certificate 766 160 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked160 checked165

private theorem joined017 : checkEntries certificate 766 170 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked170 checked175

private theorem joined018 : checkEntries certificate 766 180 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked180 checked185

private theorem joined019 : checkEntries certificate 766 190 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked190 checked195

private theorem joined020 : checkEntries certificate 766 200 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked200 checked205

private theorem joined021 : checkEntries certificate 766 210 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked210 checked215

private theorem joined022 : checkEntries certificate 766 220 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked220 checked225

private theorem joined023 : checkEntries certificate 766 230 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked230 checked235

private theorem joined024 : checkEntries certificate 766 240 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked240 checked245

private theorem joined025 : checkEntries certificate 766 250 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked250 checked255

private theorem joined026 : checkEntries certificate 766 260 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked260 checked265

private theorem joined027 : checkEntries certificate 766 270 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked270 checked275

private theorem joined028 : checkEntries certificate 766 280 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked280 checked285

private theorem joined029 : checkEntries certificate 766 290 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked290 checked295

private theorem joined030 : checkEntries certificate 766 300 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked300 checked305

private theorem joined031 : checkEntries certificate 766 310 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked310 checked315

private theorem joined032 : checkEntries certificate 766 320 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked320 checked325

private theorem joined033 : checkEntries certificate 766 330 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked330 checked335

private theorem joined034 : checkEntries certificate 766 340 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked340 checked345

private theorem joined035 : checkEntries certificate 766 350 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked350 checked355

private theorem joined036 : checkEntries certificate 766 360 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked360 checked365

private theorem joined037 : checkEntries certificate 766 370 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked370 checked375

private theorem joined038 : checkEntries certificate 766 380 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked380 checked385

private theorem joined039 : checkEntries certificate 766 390 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked390 checked395

private theorem joined040 : checkEntries certificate 766 400 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked400 checked405

private theorem joined041 : checkEntries certificate 766 410 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked410 checked415

private theorem joined042 : checkEntries certificate 766 420 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked420 checked425

private theorem joined043 : checkEntries certificate 766 430 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked430 checked435

private theorem joined044 : checkEntries certificate 766 440 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked440 checked445

private theorem joined045 : checkEntries certificate 766 450 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked450 checked455

private theorem joined046 : checkEntries certificate 766 460 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked460 checked465

private theorem joined047 : checkEntries certificate 766 470 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked470 checked475

private theorem joined048 : checkEntries certificate 766 480 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked480 checked485

private theorem joined049 : checkEntries certificate 766 490 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked490 checked495

private theorem joined050 : checkEntries certificate 766 500 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked500 checked505

private theorem joined051 : checkEntries certificate 766 510 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked510 checked515

private theorem joined052 : checkEntries certificate 766 520 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked520 checked525

private theorem joined053 : checkEntries certificate 766 530 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked530 checked535

private theorem joined054 : checkEntries certificate 766 540 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked540 checked545

private theorem joined055 : checkEntries certificate 766 550 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked550 checked555

private theorem joined056 : checkEntries certificate 766 560 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked560 checked565

private theorem joined057 : checkEntries certificate 766 570 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked570 checked575

private theorem joined058 : checkEntries certificate 766 580 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked580 checked585

private theorem joined059 : checkEntries certificate 766 590 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked590 checked595

private theorem joined060 : checkEntries certificate 766 600 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked600 checked605

private theorem joined061 : checkEntries certificate 766 610 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked610 checked615

private theorem joined062 : checkEntries certificate 766 620 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked620 checked625

private theorem joined063 : checkEntries certificate 766 630 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked630 checked635

private theorem joined064 : checkEntries certificate 766 640 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked640 checked645

private theorem joined065 : checkEntries certificate 766 650 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked650 checked655

private theorem joined066 : checkEntries certificate 766 660 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked660 checked665

private theorem joined067 : checkEntries certificate 766 670 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked670 checked675

private theorem joined068 : checkEntries certificate 766 680 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked680 checked685

private theorem joined069 : checkEntries certificate 766 690 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked690 checked695

private theorem joined070 : checkEntries certificate 766 700 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked700 checked705

private theorem joined071 : checkEntries certificate 766 710 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked710 checked715

private theorem joined072 : checkEntries certificate 766 720 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked720 checked725

private theorem joined073 : checkEntries certificate 766 730 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked730 checked735

private theorem joined074 : checkEntries certificate 766 740 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked740 checked745

private theorem joined075 : checkEntries certificate 766 750 10 = true :=
  checkEntries_append (a := 5) (b := 5) checked750 checked755

private theorem joined076 : checkEntries certificate 766 760 6 = true :=
  checkEntries_append (a := 5) (b := 1) checked760 checked765

private theorem joined077 : checkEntries certificate 766 0 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined000 joined001

private theorem joined078 : checkEntries certificate 766 20 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined002 joined003

private theorem joined079 : checkEntries certificate 766 40 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined004 joined005

private theorem joined080 : checkEntries certificate 766 60 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined006 joined007

private theorem joined081 : checkEntries certificate 766 80 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined008 joined009

private theorem joined082 : checkEntries certificate 766 100 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined010 joined011

private theorem joined083 : checkEntries certificate 766 120 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined012 joined013

private theorem joined084 : checkEntries certificate 766 140 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined014 joined015

private theorem joined085 : checkEntries certificate 766 160 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined016 joined017

private theorem joined086 : checkEntries certificate 766 180 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined018 joined019

private theorem joined087 : checkEntries certificate 766 200 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined020 joined021

private theorem joined088 : checkEntries certificate 766 220 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined022 joined023

private theorem joined089 : checkEntries certificate 766 240 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined024 joined025

private theorem joined090 : checkEntries certificate 766 260 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined026 joined027

private theorem joined091 : checkEntries certificate 766 280 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined028 joined029

private theorem joined092 : checkEntries certificate 766 300 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined030 joined031

private theorem joined093 : checkEntries certificate 766 320 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined032 joined033

private theorem joined094 : checkEntries certificate 766 340 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined034 joined035

private theorem joined095 : checkEntries certificate 766 360 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined036 joined037

private theorem joined096 : checkEntries certificate 766 380 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined038 joined039

private theorem joined097 : checkEntries certificate 766 400 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined040 joined041

private theorem joined098 : checkEntries certificate 766 420 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined042 joined043

private theorem joined099 : checkEntries certificate 766 440 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined044 joined045

private theorem joined100 : checkEntries certificate 766 460 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined046 joined047

private theorem joined101 : checkEntries certificate 766 480 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined048 joined049

private theorem joined102 : checkEntries certificate 766 500 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined050 joined051

private theorem joined103 : checkEntries certificate 766 520 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined052 joined053

private theorem joined104 : checkEntries certificate 766 540 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined054 joined055

private theorem joined105 : checkEntries certificate 766 560 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined056 joined057

private theorem joined106 : checkEntries certificate 766 580 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined058 joined059

private theorem joined107 : checkEntries certificate 766 600 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined060 joined061

private theorem joined108 : checkEntries certificate 766 620 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined062 joined063

private theorem joined109 : checkEntries certificate 766 640 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined064 joined065

private theorem joined110 : checkEntries certificate 766 660 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined066 joined067

private theorem joined111 : checkEntries certificate 766 680 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined068 joined069

private theorem joined112 : checkEntries certificate 766 700 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined070 joined071

private theorem joined113 : checkEntries certificate 766 720 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined072 joined073

private theorem joined114 : checkEntries certificate 766 740 20 = true :=
  checkEntries_append (a := 10) (b := 10) joined074 joined075

private theorem joined115 : checkEntries certificate 766 0 40 = true :=
  checkEntries_append (a := 20) (b := 20) joined077 joined078

private theorem joined116 : checkEntries certificate 766 40 40 = true :=
  checkEntries_append (a := 20) (b := 20) joined079 joined080

private theorem joined117 : checkEntries certificate 766 80 40 = true :=
  checkEntries_append (a := 20) (b := 20) joined081 joined082

private theorem joined118 : checkEntries certificate 766 120 40 = true :=
  checkEntries_append (a := 20) (b := 20) joined083 joined084

private theorem joined119 : checkEntries certificate 766 160 40 = true :=
  checkEntries_append (a := 20) (b := 20) joined085 joined086

private theorem joined120 : checkEntries certificate 766 200 40 = true :=
  checkEntries_append (a := 20) (b := 20) joined087 joined088

private theorem joined121 : checkEntries certificate 766 240 40 = true :=
  checkEntries_append (a := 20) (b := 20) joined089 joined090

private theorem joined122 : checkEntries certificate 766 280 40 = true :=
  checkEntries_append (a := 20) (b := 20) joined091 joined092

private theorem joined123 : checkEntries certificate 766 320 40 = true :=
  checkEntries_append (a := 20) (b := 20) joined093 joined094

private theorem joined124 : checkEntries certificate 766 360 40 = true :=
  checkEntries_append (a := 20) (b := 20) joined095 joined096

private theorem joined125 : checkEntries certificate 766 400 40 = true :=
  checkEntries_append (a := 20) (b := 20) joined097 joined098

private theorem joined126 : checkEntries certificate 766 440 40 = true :=
  checkEntries_append (a := 20) (b := 20) joined099 joined100

private theorem joined127 : checkEntries certificate 766 480 40 = true :=
  checkEntries_append (a := 20) (b := 20) joined101 joined102

private theorem joined128 : checkEntries certificate 766 520 40 = true :=
  checkEntries_append (a := 20) (b := 20) joined103 joined104

private theorem joined129 : checkEntries certificate 766 560 40 = true :=
  checkEntries_append (a := 20) (b := 20) joined105 joined106

private theorem joined130 : checkEntries certificate 766 600 40 = true :=
  checkEntries_append (a := 20) (b := 20) joined107 joined108

private theorem joined131 : checkEntries certificate 766 640 40 = true :=
  checkEntries_append (a := 20) (b := 20) joined109 joined110

private theorem joined132 : checkEntries certificate 766 680 40 = true :=
  checkEntries_append (a := 20) (b := 20) joined111 joined112

private theorem joined133 : checkEntries certificate 766 720 40 = true :=
  checkEntries_append (a := 20) (b := 20) joined113 joined114

private theorem joined134 : checkEntries certificate 766 0 80 = true :=
  checkEntries_append (a := 40) (b := 40) joined115 joined116

private theorem joined135 : checkEntries certificate 766 80 80 = true :=
  checkEntries_append (a := 40) (b := 40) joined117 joined118

private theorem joined136 : checkEntries certificate 766 160 80 = true :=
  checkEntries_append (a := 40) (b := 40) joined119 joined120

private theorem joined137 : checkEntries certificate 766 240 80 = true :=
  checkEntries_append (a := 40) (b := 40) joined121 joined122

private theorem joined138 : checkEntries certificate 766 320 80 = true :=
  checkEntries_append (a := 40) (b := 40) joined123 joined124

private theorem joined139 : checkEntries certificate 766 400 80 = true :=
  checkEntries_append (a := 40) (b := 40) joined125 joined126

private theorem joined140 : checkEntries certificate 766 480 80 = true :=
  checkEntries_append (a := 40) (b := 40) joined127 joined128

private theorem joined141 : checkEntries certificate 766 560 80 = true :=
  checkEntries_append (a := 40) (b := 40) joined129 joined130

private theorem joined142 : checkEntries certificate 766 640 80 = true :=
  checkEntries_append (a := 40) (b := 40) joined131 joined132

private theorem joined143 : checkEntries certificate 766 720 46 = true :=
  checkEntries_append (a := 40) (b := 6) joined133 joined076

private theorem joined144 : checkEntries certificate 766 0 160 = true :=
  checkEntries_append (a := 80) (b := 80) joined134 joined135

private theorem joined145 : checkEntries certificate 766 160 160 = true :=
  checkEntries_append (a := 80) (b := 80) joined136 joined137

private theorem joined146 : checkEntries certificate 766 320 160 = true :=
  checkEntries_append (a := 80) (b := 80) joined138 joined139

private theorem joined147 : checkEntries certificate 766 480 160 = true :=
  checkEntries_append (a := 80) (b := 80) joined140 joined141

private theorem joined148 : checkEntries certificate 766 640 126 = true :=
  checkEntries_append (a := 80) (b := 46) joined142 joined143

private theorem joined149 : checkEntries certificate 766 0 320 = true :=
  checkEntries_append (a := 160) (b := 160) joined144 joined145

private theorem joined150 : checkEntries certificate 766 320 320 = true :=
  checkEntries_append (a := 160) (b := 160) joined146 joined147

private theorem joined151 : checkEntries certificate 766 0 640 = true :=
  checkEntries_append (a := 320) (b := 320) joined149 joined150

private theorem joined152 : checkEntries certificate 766 0 766 = true :=
  checkEntries_append (a := 640) (b := 126) joined151 joined148

theorem smallCubicHasEightCycle {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (connected : G.Connected) (cubic : ∀ x, G.degree x = 3) (h4 : ¬ cycleGraph 4 ⊑ G)
    (hcard : Fintype.card V ≤ 20) : cycleGraph 8 ⊑ G := by
  by_contra h8
  obtain ⟨root⟩ := connected.nonempty
  let start : State := (1, Array.replicate 20 [])
  have noEdges (i : ℕ) : nbr start.2 i = [] := by
    by_cases hi : i < 20 <;> simp [start, nbr, Array.getElem?_replicate, hi]
  have valid : Valid G start.1 start.2 (fun _ => root) := by
    refine ⟨by simp [start], by decide, ?_, ?_, ?_, ?_⟩
    · intro i hi j hj _
      change i < 1 at hi
      change j < 1 at hj
      omega
    · simp [noEdges]
    · simp [noEdges]
    · simp [noEdges]
  exact certificate_sound G certificate 766 joined152 cubic h4 h8 hcard 0 (by decide) _ valid


end SmallCubic

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H1_R1_H3_R1.H1 := by
  intro V G _ _ hc cubic h4 hcard
  exact SmallCubic.smallCubicHasEightCycle G hc cubic h4 hcard
