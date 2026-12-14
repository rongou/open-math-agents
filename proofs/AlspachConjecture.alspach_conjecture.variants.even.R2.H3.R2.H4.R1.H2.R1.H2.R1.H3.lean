import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1_H2_R1

/-! The small-order construction at order 26. -/

/- CycleAssembly -/
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def liftCycle (f : G →g H) (hf : Function.Injective f) (c : Cycle G) : Cycle H where
  base := f c.base
  walk := c.walk.map f
  isCycle := (Walk.isCycle_map_iff_of_injective hf).mpr c.isCycle

theorem lengths_lift (f : G →g H) (hf : Function.Injective f) (C : Multiset (Cycle G)) :
    lengths (C.map (liftCycle f hf)) = lengths C := by
  unfold lengths
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun c _ => Walk.length_map f c.walk

open Classical in
noncomputable def coverage (C : Multiset (Cycle G)) (e : Sym2 V) : ℕ :=
  (C.filter fun c => e ∈ c.edges).card

theorem change_decomposition_instances {f₁ f₂ : Fintype V} {d₁ d₂ : DecidableEq V}
    {r₁ r₂ : DecidableRel G.Adj} {C : Multiset (Cycle G)}
    (h : @IsCycleDecomposition V f₁ d₁ G r₁ C) : @IsCycleDecomposition V f₂ d₂ G r₂ C := by
  have hf : f₂ = f₁ := Subsingleton.elim _ _
  have hd : d₂ = d₁ := Subsingleton.elim _ _
  have hr : r₂ = r₁ := Subsingleton.elim _ _
  subst f₂ d₂ r₂
  exact h

theorem decomposition_iff_coverage [Fintype V] [dv : DecidableEq V] [DecidableRel G.Adj]
    (C : Multiset (Cycle G)) : IsCycleDecomposition G C ↔
      ∀ e ∈ G.edgeFinset, coverage C e = 1 := by
  have h : dv = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst dv
  rfl

open Classical in
theorem coverage_cons (c : Cycle G) (C : Multiset (Cycle G)) (e : Sym2 V) :
    coverage (c ::ₘ C) e = (if e ∈ c.edges then 1 else 0) + coverage C e := by
  classical
  by_cases h : e ∈ c.edges <;> simp [coverage, h, Nat.add_comm]

theorem coverage_add (C D : Multiset (Cycle G)) (e : Sym2 V) :
    coverage (C+D) e = coverage C e + coverage D e := by
  classical simp [coverage]

theorem coverage_lift [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (f : G →g H) (hf : Function.Injective f) {C : Multiset (Cycle G)}
    (hC : IsCycleDecomposition G C) (e : Sym2 W) :
    coverage (C.map (liftCycle f hf)) e =
      (open Classical in if ∃ d ∈ G.edgeSet, d.map f = e then 1 else 0) := by
  classical
  rw [coverage, Multiset.filter_map, Multiset.card_map]
  split_ifs with he
  · obtain ⟨d, hd, rfl⟩ := he
    convert hC d (mem_edgeFinset.mpr hd) using 2
    apply Multiset.filter_congr
    intro c _
    simp [Cycle.edges, liftCycle, Walk.edges_map, Sym2.map.injective hf]
  · suffices h : (C.filter ((fun c => e ∈ c.edges) ∘ liftCycle f hf)) = 0 by rw [h]; rfl
    apply Multiset.filter_eq_nil.mpr
    intro c _ hc
    change e ∈ (c.walk.map f).edges at hc
    rw [Walk.edges_map, List.mem_map] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    exact he ⟨d, c.walk.edges_subset_edgeSet hd, rfl⟩

open Classical in
noncomputable def indexedFamily {ι : Type*} [Fintype ι] (f : ι → Cycle G) :
    Multiset (Cycle G) := Finset.univ.val.map f

open Classical in
theorem coverage_indexed {ι : Type*} [Fintype ι] (f : ι → Cycle G) (e : Sym2 V) :
    coverage (indexedFamily f) e = (Finset.univ.filter (fun i => e ∈ (f i).edges)).card := by
  simp [coverage, indexedFamily, Multiset.filter_map, Finset.card]

theorem lengths_indexed {ι : Type*} [Fintype ι] (f : ι → Cycle G) {k : ℕ}
    (h : ∀ i, (f i).length = k) :
    lengths (indexedFamily f) = Multiset.replicate (Fintype.card ι) k := by
  classical
  simp [lengths, indexedFamily, Multiset.map_map, h]

open Classical in
theorem transport_decomposition [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (r : V ≃ W)
    (hr : ∀ x y, G.Adj x y ↔ H.Adj (r x) (r y))
    {a : Multiset ℕ} {C : Multiset (Cycle G)} (hc : IsCycleDecomposition G C)
    (hl : lengths C = a) :
    ∃ D : Multiset (Cycle H), IsCycleDecomposition H D ∧ lengths D = a := by
  classical
  let f : G →g H := ⟨r, fun {x y} h => (hr x y).mp h⟩
  refine ⟨C.map (liftCycle f r.injective), ?_, (lengths_lift ..).trans hl⟩
  apply (decomposition_iff_coverage _).mpr
  intro e he
  rw [coverage_lift f r.injective hc, if_pos]
  induction e using Sym2.ind with
  | h x y =>
    refine ⟨s(r.symm x,r.symm y), (hr _ _).mpr ?_, ?_⟩
    · simpa using (mem_edgeFinset.mp he : H.Adj x y)
    · change s(r (r.symm x), r (r.symm y)) = _
      simp

end BHP
end

/- Certificates -/
section
namespace BHP.Certificate
open SimpleGraph AlspachConjecture
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def walkTo (base : V) : (u : V) → List V → Option (G.Walk u base)
  | u, [] => if h : G.Adj u base then some (.cons h .nil) else none
  | u, v :: vs => if h : G.Adj u v then (walkTo base v vs).map (.cons h) else none

def readCycle : List V → Option (Cycle G)
  | [] => none
  | u :: vs => do
    let w ← walkTo G u u vs
    if h : w.edges.Nodup ∧ 0 < w.length ∧ w.support.tail.Nodup then
      return ⟨u,w,(Walk.isCycle_def w).mpr ⟨⟨h.1⟩,fun eq => by simp [eq] at h,h.2.2⟩⟩
    else none

def family (rows : List (List V)) : Multiset (Cycle G) := ↑(rows.filterMap (readCycle G))

def Covers (C : Multiset (Cycle G)) : Prop :=
  ∀ x y : V, G.Adj x y → (C.filter fun c => s(x,y) ∈ c.edges).card = 1

instance [Fintype V] (C : Multiset (Cycle G)) : Decidable (Covers G C) :=
  inferInstanceAs (Decidable (∀ x y : V, G.Adj x y → (C.filter fun c => s(x,y) ∈ c.edges).card = 1))

theorem decompose [Fintype V] {C : Multiset (Cycle G)} (hc : Covers G C) :
    IsCycleDecomposition G C := by
  intro e
  induction e using Sym2.ind with
  | h x y => exact fun he => hc x y (mem_edgeFinset.mp he)

end BHP.Certificate
end

/- Ancestor -/
section
namespace BHP
open SimpleGraph AlspachConjecture

def edgeBudget (n : ℕ) := if Odd n then n.choose 2 else n.choose 2 - n / 2

open Classical in
def Realizes (n : ℕ) (a : Multiset ℕ) : Prop :=
  (Odd n → ∃ C : Multiset (Cycle (completeGraph (Fin n))),
    IsCycleDecomposition _ C ∧ lengths C = a) ∧
  (Even n → ∀ I : (completeGraph (Fin n)).Subgraph, I.IsPerfectMatching →
    ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
      IsCycleDecomposition _ C ∧ lengths C = a)

def AlspachHolds (n : ℕ) : Prop :=
  ∀ a : Multiset ℕ, (∀ x ∈ a, 3 ≤ x ∧ x ≤ n) → a.sum = edgeBudget n → Realizes n a

structure IsAncestorList (n : ℕ) (a : Multiset ℕ) : Prop where
  bounds : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n
  total : a.sum = edgeBudget n
  middle : (a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1
  fives_fours : 3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n
  fives_threes : 2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n
  mixed : 1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n
  four_gap : 1 ≤ a.count 4 → ∀ x, n ≤ x + 2 → x < n → a.count x = 0
  five_gap : 1 ≤ a.count 5 → ∀ x, n ≤ x + 4 → x < n → a.count x = 0

def middleSum (n : ℕ) (a : Multiset ℕ) :=
  (a.filter (fun x => 6 ≤ x ∧ x < n)).sum

theorem sum_by_length {n : ℕ} (hn : 6 ≤ n) (a : Multiset ℕ)
    (hb : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n) :
    a.sum = 3*a.count 3 + 4*a.count 4 + 5*a.count 5 + middleSum n a + n*a.count n := by
  induction a using Multiset.induction_on with
  | empty => simp [middleSum]
  | cons x a ih =>
    have h := hb x (by simp)
    have hsum := ih (fun y hy => hb y (by simp [hy]))
    simp only [Multiset.sum_cons, middleSum, Multiset.filter_cons,
      Multiset.count_cons] at *
    split_ifs <;> simp_all only [Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_zero, Nat.zero_add, Nat.mul_add, Nat.mul_one,
      Nat.add_zero] <;> omega

theorem middleSum_le {n : ℕ} {a : Multiset ℕ} (ha : IsAncestorList n a)
    {d : ℕ} (hd : ∀ x ∈ a, 6 ≤ x → x < n → x ≤ d) : middleSum n a ≤ d := by
  let s := a.filter (fun x => 6 ≤ x ∧ x < n)
  have hs : s.card ≤ 1 := ha.middle
  change s.sum ≤ d
  rcases Nat.eq_zero_or_pos s.card with h | h
  · simp [Multiset.card_eq_zero.mp h]
  · obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp (show s.card = 1 by omega)
    have hm : x ∈ s := by simp [hx]
    obtain ⟨hm, hl, hu⟩ := Multiset.mem_filter.mp hm
    simpa [hx] using hd x hm hl hu

end BHP
end

/- SmallishShape -/
section
namespace BHP

def shape (n t f p k : ℕ) : Multiset ℕ :=
  Multiset.replicate t 3 + Multiset.replicate f 4 + Multiset.replicate p 5 +
    (if k = 0 then 0 else {k}) + {n}

theorem one_ham_shape {n : ℕ} (hn : 15 ≤ n) {a : Multiset ℕ}
    (ha : IsAncestorList n a) (hh : a.count n = 1) :
    ∃ k, (k = 0 ∨ 6 ≤ k ∧ k < n ∧ k ∈ a) ∧
      a = shape n (a.count 3) (a.count 4) (a.count 5) k := by
  let s := a.filter (fun x => 6 ≤ x ∧ x < n)
  have hs : s.card ≤ 1 := ha.middle
  have hshape : a = Multiset.replicate (a.count 3) 3 + Multiset.replicate (a.count 4) 4 +
      Multiset.replicate (a.count 5) 5 + s + {n} := by
    ext x
    simp only [s, Multiset.count_add, Multiset.count_replicate, Multiset.count_filter,
      Multiset.count_singleton]
    have hb := ha.bounds x
    by_cases hm : x ∈ a
    · have h := hb hm
      split_ifs <;> simp_all <;> omega
    · have hz := Multiset.count_eq_zero.mpr hm
      split_ifs <;> simp_all
  rcases Nat.eq_zero_or_pos s.card with h | h
  · exact ⟨0,Or.inl rfl,by simpa [shape,Multiset.card_eq_zero.mp h] using hshape⟩
  · obtain ⟨k,hk⟩ := Multiset.card_eq_one.mp (show s.card = 1 by omega)
    have hmem : k ∈ s := by simp [hk]
    obtain ⟨hm,hl,hu⟩ := Multiset.mem_filter.mp hmem
    exact ⟨k,Or.inr ⟨hl,hu,hm⟩,by simpa [shape,hk,show k ≠ 0 by omega] using hshape⟩

theorem triangles_and_one_length {n : ℕ} (hn : 15 ≤ n) {a : Multiset ℕ}
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : 2 ≤ a.count 3)
    (hf : a.count 4 = 0) (hp : a.count 5 = 0) :
    ∃ t k, 0 < t ∧ 3 ≤ k ∧ k < n ∧ a = Multiset.replicate t 3 + {k} + {n} := by
  obtain ⟨k,hk,he⟩ := one_ham_shape hn ha hh
  rcases hk with rfl|⟨hl,hu,_⟩
  · refine ⟨a.count 3 - 1,3,by omega,by decide,by omega,?_⟩
    have hc : Multiset.replicate (a.count 3) 3 = Multiset.replicate (a.count 3-1) 3 + {3} := by
      rw [← Multiset.replicate_one (a := 3), ← Multiset.replicate_add]
      congr 1
      omega
    simpa [shape,hf,hp,hc] using he
  · exact ⟨a.count 3,k,by omega,by omega,hu,by simpa [shape,hf,hp,show k ≠ 0 by omega] using he⟩

end BHP
end

/- MatchingCoordinates -/
section
namespace BHP
open SimpleGraph

def pairMatching {m k : ℕ} (q : Fin m ≃ Fin k × Bool) :
    (completeGraph (Fin m)).Subgraph where
  verts := Set.univ
  Adj x y := (q x).1 = (q y).1 ∧ (q x).2 ≠ (q y).2
  adj_sub := by intro x y h he; subst y; exact h.2 rfl
  edge_vert := by simp
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩

theorem pairMatching_perfect {m k : ℕ} (q : Fin m ≃ Fin k × Bool) :
    (pairMatching q).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  refine ⟨q.symm ((q x).1, !(q x).2), ?_, ?_⟩
  · change (q x).1 = _ ∧ (q x).2 ≠ _
    simp
  · intro y hy
    change (q x).1 = (q y).1 ∧ (q x).2 ≠ (q y).2 at hy
    apply q.injective
    rw [q.apply_symm_apply]
    exact Prod.ext hy.1.symm (by cases h : (q x).2 <;> cases h' : (q y).2 <;> simp_all)

theorem matching_coordinates {n : ℕ} (I : (completeGraph (Fin n)).Subgraph)
    (hI : I.IsPerfectMatching) :
    ∃ e : Fin (n / 2) × Bool ≃ Fin n,
      ∀ p q, I.Adj (e p) (e q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := by
  classical
  let mate (u : Fin n) := (Subgraph.isPerfectMatching_iff.mp hI u).choose
  have hm (u) : I.Adj u (mate u) := (Subgraph.isPerfectMatching_iff.mp hI u).choose_spec.1
  have hi (u) : mate (mate u) = u := hI.1.eq_of_adj_left (hm _) (hm u).symm
  have hn (u) : u ≠ mate u := I.adj_sub (hm u)
  let R := {u : Fin n // u < mate u}
  let label : R × Bool → Fin n := fun (u,b) => if b then mate u else u
  have inject : Function.Injective label := by
    rintro ⟨u, b⟩ ⟨v, c⟩ h
    have hu := u.property
    have hv := v.property
    cases b <;> cases c <;> simp [label] at h ⊢
    · exact Subtype.ext h
    · rw [h, hi] at hu
      exact (lt_asymm hu hv).elim
    · rw [← h, hi] at hv
      exact (lt_asymm hu hv).elim
    · exact Subtype.ext ((Function.LeftInverse.injective hi) h)
  have surject : Function.Surjective label := by
    intro u
    rcases lt_or_gt_of_ne (hn u) with h | h
    · exact ⟨(⟨u,h⟩, false), rfl⟩
    · exact ⟨(⟨mate u, by rwa [hi]⟩, true), hi u⟩
  let e := Equiv.ofBijective label ⟨inject,surject⟩
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hcard
  let r : Fin (n/2) ≃ R := Fintype.equivOfCardEq (by simp only [Fintype.card_fin]; omega)
  refine ⟨(r.prodCongr (Equiv.refl Bool)).trans e, ?_⟩
  rintro ⟨i,b⟩ ⟨j,c⟩
  change I.Adj (label (r i,b)) (label (r j,c)) ↔ i = j ∧ b ≠ c
  have other : mate (label (r i,b)) = label (r i,!b) := by cases b <;> simp [label,hi]
  constructor
  · intro h
    have h' := hI.1.eq_of_adj_left (hm _) h
    rw [other] at h'
    have ha := @inject (r i,!b) (r j,c) h'
    exact ⟨r.injective (congrArg Prod.fst ha), by
      have := congrArg Prod.snd ha
      cases b <;> cases c <;> simp_all⟩
  · rintro ⟨rfl, h⟩
    have hb : c = !b := by cases b <;> cases c <;> simp_all
    rw [hb, ← other]
    exact hm _

end BHP
end

/- SmallishVerifier -/
section
namespace BHP.SmallishVerifier
open SimpleGraph AlspachConjecture

def graph (n : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (n % 2 = 1 ∨ x.val / 2 ≠ y.val / 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp id Ne.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) : DecidableRel (graph n).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ (n % 2 = 1 ∨ x.val/2 ≠ y.val/2)))

def code {n : ℕ} : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun a b => Nat.pair (min a.val b.val) (max a.val b.val),
    fun a b => by dsimp; rw [min_comm a.val, max_comm a.val]⟩

private theorem code_inj {n : ℕ} : Function.Injective (@code n) := by
  intro e d h
  induction e using Sym2.ind with
  | h a b =>
    induction d using Sym2.ind with
    | h c d =>
      change Nat.pair (min a.val b.val) (max a.val b.val) =
        Nat.pair (min c.val d.val) (max c.val d.val) at h
      rw [Nat.pair_eq_pair] at h
      rw [Sym2.eq_iff]
      simp only [Fin.ext_iff]
      omega

private def pathOK {n} (b : Fin n) : Fin n → List (Fin n) → Prop
  | u, [] => (graph n).Adj u b
  | u, v :: vs => (graph n).Adj u v ∧ pathOK b v vs

private instance {n} (b u : Fin n) (vs : List (Fin n)) : Decidable (pathOK b u vs) := by
  induction vs generalizing u with
  | nil => exact inferInstanceAs (Decidable ((graph n).Adj u b))
  | cons v vs ih =>
    letI := ih v
    exact inferInstanceAs (Decidable ((graph n).Adj u v ∧ pathOK b v vs))

private def path {n} (b : Fin n) : (u : Fin n) → (vs : List (Fin n)) →
    pathOK b u vs → (graph n).Walk u b
  | _, [], h => .cons h .nil
  | _, v::vs, h => .cons h.1 (path b v vs h.2)

private def edgeList {n} (b : Fin n) : Fin n → List (Fin n) → List (Sym2 (Fin n))
  | u, [] => [s(u,b)]
  | u, v::vs => s(u,v) :: edgeList b v vs

private theorem path_edges {n} (b u : Fin n) (vs) (h) :
    (path b u vs h).edges = edgeList b u vs := by
  induction vs generalizing u with
  | nil => rfl
  | cons v vs ih => exact congrArg _ (ih _ _)

private theorem path_support {n} (b u : Fin n) (vs) (h) :
    (path b u vs h).support = u :: (vs ++ [b]) := by
  induction vs generalizing u with
  | nil => rfl
  | cons v vs ih => exact congrArg _ (ih _ _)

def codes {n} : List (Fin n) → List ℕ
  | [] => []
  | u :: vs => (edgeList u u vs).map code

def valid {n} (row : List (Fin n)) : Bool :=
  match row with
  | [] => false
  | u :: vs => decide (pathOK u u vs ∧ (vs ++ [u]).Nodup ∧ (codes (u::vs)).Nodup)

private theorem row_cycle {n} (row : List (Fin n)) (h : valid row = true) :
    ∃ c : Cycle (graph n), c.length = row.length ∧ c.edges.map code = codes row := by
  cases row with
  | nil => contradiction
  | cons u vs =>
    obtain ⟨ha,hv,he⟩ := of_decide_eq_true h
    let w := path u u vs ha
    have hs : w.support = u :: (vs ++ [u]) := path_support ..
    have hw : w.edges = edgeList u u vs := path_edges ..
    have hl := w.length_support
    simp only [hs,List.length_cons,List.length_append,List.length_nil] at hl
    refine ⟨⟨u,w,Walk.isCycle_def w |>.mpr ⟨⟨?_⟩,?_,?_⟩⟩,?_,?_⟩
    · rw [hw]
      exact List.Nodup.of_map _ he
    · intro hn
      simp [hn] at hl
    · simpa only [hs,List.tail_cons] using hv
    · change w.length = vs.length + 1
      omega
    · exact congrArg _ hw

def expected (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun j =>
    ((List.range j).filter fun i => n % 2 == 1 || i/2 != j/2).map fun i => Nat.pair i j

private theorem expected_count {n} {u v : Fin n} (h : (graph n).Adj u v) :
    (expected n).count (code s(u,v)) = 1 := by
  have aux (x y : ℕ) (hy : y < n) (hxy : x < y) (ha : n%2 = 1 ∨ x/2 ≠ y/2) :
      (expected n).count (Nat.pair x y) = 1 := by
    rw [expected,List.count_flatMap]
    have step (j : ℕ) : List.count (Nat.pair x y)
        (((List.range j).filter fun i => n%2 == 1 || i/2 != j/2).map fun i => Nat.pair i j) =
          if j = y then 1 else 0 := by
      split_ifs with hj
      · subst j
        apply List.count_eq_one_of_mem
        · exact (List.nodup_range.filter _).map (fun _ _ eq => (Nat.pair_eq_pair.mp eq).1)
        · simp [List.mem_map,Nat.pair_eq_pair,hxy,ha]
      · apply List.count_eq_zero_of_not_mem
        simp [List.mem_map,Nat.pair_eq_pair,hj]
    simp only [Function.comp_def,step]
    have flags (xs : List ℕ) :
        (xs.map (fun j => (if j = y then 1 else 0 : ℕ))).sum = xs.count y := by
      induction xs with
      | nil => rfl
      | cons u us ih =>
        simp only [List.map_cons,List.sum_cons,ih,List.count_cons,beq_iff_eq]
        omega
    rw [flags]
    exact List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hy)
  change (expected n).count (Nat.pair (min u.val v.val) (max u.val v.val)) = 1
  rcases lt_trichotomy u.val v.val with hu|hu|hu
  · simpa [min_eq_left hu.le,max_eq_right hu.le] using aux _ _ v.isLt hu h.2
  · exact (h.1 (Fin.ext hu)).elim
  · simpa [min_eq_right hu.le,max_eq_left hu.le] using aux _ _ u.isLt hu (h.2.imp id Ne.symm)

private theorem family_of_rows {n} (rows : List (List (Fin n)))
    (h : ∀ r ∈ rows, valid r = true) :
    ∃ C : Multiset (Cycle (graph n)), lengths C = ↑(rows.map List.length) ∧
      ∀ e, coverage C e = (rows.flatMap codes).count (code e) := by
  classical
  induction rows with
  | nil => exact ⟨0, rfl, by simp [coverage]⟩
  | cons r rs ih =>
    obtain ⟨c,hl,he⟩ := row_cycle r (h _ (by simp))
    obtain ⟨D,hD,hc⟩ := ih (fun s hs => h s (by simp [hs]))
    refine ⟨c ::ₘ D, ?_, fun e => ?_⟩
    · simp only [lengths,Multiset.map_cons,List.map_cons,hl]
      exact congrArg (Multiset.cons r.length) hD
    · rw [coverage_cons,hc,List.flatMap_cons,List.count_append,← he,
        List.count_map_of_injective _ _ code_inj]
      split_ifs with hm
      · rw [List.count_eq_one_of_mem (l := c.edges) c.isCycle.edges_nodup hm]
      · rw [List.count_eq_zero_of_not_mem hm]

private def mask : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| mask xs

private theorem mem_mask (xs : List ℕ) (e : ℕ) :
    (mask xs).testBit e = true ↔ e ∈ xs := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih =>
    simp only [mask, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private def consume : ℕ → List ℕ → Bool
  | m, [] => m == 0
  | m, x :: xs => m.testBit x && consume (m ^^^ (1 <<< x)) xs

private theorem count_consume {xs : List ℕ} {m : ℕ} (h : consume m xs = true) (e : ℕ) :
    xs.count e = if m.testBit e then 1 else 0 := by
  induction xs generalizing m with
  | nil =>
    have hm : m = 0 := by simpa [consume] using h
    simp [hm]
  | cons x xs ih =>
    simp only [consume, Bool.and_eq_true] at h
    obtain ⟨hx, rest⟩ := h
    have hc := ih rest
    by_cases he : x = e
    · subst x
      simp [Nat.testBit_xor, Nat.one_shiftLeft, hx] at hc ⊢
      exact hc
    · simp [Nat.testBit_xor, Nat.one_shiftLeft, he] at hc ⊢
      exact hc

theorem certified {n} (rows : List (List (Fin n)))
    (hv : rows.all valid = true)
    (hc : consume (mask (expected n)) (rows.flatMap codes) = true) :
    ∃ C : Multiset (Cycle (graph n)), IsCycleDecomposition _ C ∧ lengths C = ↑(rows.map List.length) := by
  obtain ⟨C,hL,hE⟩ := family_of_rows rows (List.all_eq_true.mp hv)
  refine ⟨C,(decomposition_iff_coverage _).mpr ?_,hL⟩
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    have hm : (mask (expected n)).testBit (code s(u,v)) = true :=
      (mem_mask _ _).2 (List.count_pos_iff.mp (by rw [expected_count (mem_edgeFinset.mp he)]; decide))
    rw [hE, count_consume hc, hm]
    rfl

end BHP.SmallishVerifier
end

/- SmallishPacked -/
section
namespace BHP.SmallishVerifier
open SimpleGraph AlspachConjecture

private def pairCoordinates {n : ℕ} (h : Even n) : Fin n ≃ Fin (n/2) × Bool where
  toFun x := (⟨x.val / 2, by obtain ⟨k,hk⟩ := h; omega⟩, decide (x.val % 2 = 1))
  invFun := fun (i,b) => ⟨2*i.val + b.toNat, by cases b <;> simp <;> omega⟩
  left_inv := by
    intro x
    apply Fin.ext
    by_cases hx : x.val % 2 = 1 <;> simp [hx] <;> omega
  right_inv := by
    rintro ⟨i,b⟩
    cases b <;> simp [Fin.ext_iff]
    omega

private theorem transfer {n : ℕ} {a : Multiset ℕ} {C : Multiset (Cycle (graph n))}
    (hC : IsCycleDecomposition _ C) (hL : lengths C = a) : Realizes n a := by
  classical
  constructor
  · intro ho
    refine transport_decomposition (Equiv.refl _) ?_ hC hL
    intro u v
    change (u ≠ v ∧ (n%2 = 1 ∨ _)) ↔ u ≠ v
    simp [Nat.odd_iff.mp ho]
  · intro he I hI
    obtain ⟨r,hr⟩ := matching_coordinates I hI
    let q := pairCoordinates he
    let g := q.trans r
    refine transport_decomposition g ?_ hC hL
    intro u v
    change (u ≠ v ∧ (n%2 = 1 ∨ u.val/2 ≠ v.val/2)) ↔
      g u ≠ g v ∧ ¬ I.Adj (r (q u)) (r (q v))
    rw [hr,g.injective.ne_iff]
    have hp : (q u).1 = (q v).1 ↔ u.val/2 = v.val/2 := Fin.ext_iff
    have hn : n%2 ≠ 1 := by obtain ⟨k,hk⟩ := he; omega
    simp only [hn,false_or]
    constructor
    · exact fun h => ⟨h.1,fun hh => h.2 (hp.mp hh.1)⟩
    · rintro ⟨hne,hm⟩
      exact ⟨hne,fun h => hm ⟨hp.mpr h,fun hs => hne (q.injective (Prod.ext (hp.mpr h) hs))⟩⟩

structure Key where
  t : ℕ
  f : ℕ
  p : ℕ
  k : ℕ
  deriving DecidableEq, BEq, Repr

def Key.lengths (v : Key) (n : ℕ) : List ℕ :=
  List.replicate v.t 3 ++ List.replicate v.f 4 ++ List.replicate v.p 5 ++
    (if v.k = 0 then [] else [v.k]) ++ [n]

private theorem shape_eq (v : Key) (n : ℕ) :
    (v.lengths n : Multiset ℕ) = shape n v.t v.f v.p v.k := by
  by_cases h : v.k = 0 <;> simp only [Key.lengths,shape,h,if_true,if_false,← Multiset.coe_add,
    Multiset.coe_replicate,Multiset.coe_singleton]
  rfl

private def unpack (n : ℕ) [NeZero n] : ℕ → ℕ → List (Fin n)
  | 0, _ => []
  | l+1, w => Fin.ofNat n (w%32) :: unpack n l (w/32)

def verify (n : ℕ) [NeZero n] (v : Key) (words : List ℕ) : Bool :=
  let rows := (v.lengths n).zipWith (unpack n) words
  rows.all valid && consume (mask (expected n)) (rows.flatMap codes) &&
    rows.map List.length == v.lengths n

theorem verify_sound (n : ℕ) [NeZero n] (v : Key) (words : List ℕ)
    (h : verify n v words = true) : Realizes n (shape n v.t v.f v.p v.k) := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨C,hC,hL⟩ := certified _ h.1.1 h.1.2
  exact transfer hC (hL.trans ((congrArg (fun l : List ℕ => (l : Multiset ℕ)) h.2).trans (shape_eq v n)))

end BHP.SmallishVerifier
end

/- Thresholds -/
section
namespace BHP

private theorem tangent (n t : ℕ) : 2*t*n ≤ n*n + t*t := by
  have h : 2*(t:ℤ)*n ≤ (n:ℤ)*n + (t:ℤ)*t := by nlinarith [sq_nonneg ((n:ℤ)-t)]
  exact_mod_cast h

private theorem odd_budget {n : ℕ} (h : Odd n) :
    2 * edgeBudget n + n = n*n := by
  obtain ⟨k, rfl⟩ := h
  rw [edgeBudget, if_pos (show Odd (2*k+1) from ⟨k, rfl⟩), Nat.choose_two_right]
  simp only [Nat.add_sub_cancel]
  rw [show (2*k+1)*(2*k) = ((2*k+1)*k)*2 by ring, Nat.mul_div_cancel _ (by decide)]
  ring

private theorem even_budget {n : ℕ} (hn : 1 ≤ n) (h : Even n) :
    2 * edgeBudget n + 2*n = n*n := by
  obtain ⟨k, rfl⟩ := h
  rw [edgeBudget, if_neg (show ¬ Odd (k+k) by grind), Nat.choose_two_right]
  rw [show (k+k)*(k+k-1) = (k*(k+k-1))*2 by ring, Nat.mul_div_cancel _ (by decide)]
  have h1 : 1 ≤ k+k-1 := by omega
  have h2 : k ≤ k*(k+k-1) := by simpa using Nat.mul_le_mul_left k h1
  have h3 : k*(k+k-1) + k = k*(k+k) := by
    rw [← Nat.mul_succ]; congr 1; omega
  have h4 : (k+k)*(k+k) = 2*(k*(k+k)) := by ring
  omega

private theorem middle_bounds {n : ℕ} {a : Multiset ℕ} (ha : IsAncestorList n a) :
    middleSum n a ≤ n-1 ∧
    (1 ≤ a.count 4 → middleSum n a ≤ n-3) ∧
    (1 ≤ a.count 5 → middleSum n a ≤ n-5) := by
  refine ⟨middleSum_le ha (by intros; omega), ?_, ?_⟩
  · intro h
    apply middleSum_le ha
    intro x hx _ hu
    have hp := Multiset.count_pos.mpr hx
    have := ha.four_gap h x
    omega
  · intro h
    apply middleSum_le ha
    intro x hx _ hu
    have hp := Multiset.count_pos.mpr hx
    have := ha.five_gap h x
    omega

theorem zero_odd_threshold {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (ho : Odd n) (ha : IsAncestorList n a) (hh : a.count n = 0) :
    (n-1)/2 ≤ a.count 3 ∨ (n+1)/2 ≤ a.count 4 ∨ (n-1)/2 ≤ a.count 5 := by
  have hs := sum_by_length (by omega : 6 ≤ n) a ha.bounds
  rw [hh, Nat.mul_zero, Nat.add_zero, ha.total] at hs
  have he := odd_budget ho
  have hk := (middle_bounds ha).1
  have ht := tangent n 15
  obtain ⟨k, hk'⟩ := ho
  omega

theorem zero_even_threshold {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (he : Even n) (ha : IsAncestorList n a) (hh : a.count n = 0) :
    (n-2)/2 ≤ a.count 3 ∨ (n-2)/2 ≤ a.count 4 ∨ n-2 ≤ a.count 5 := by
  have hs := sum_by_length (by omega : 6 ≤ n) a ha.bounds
  rw [hh, Nat.mul_zero, Nat.add_zero, ha.total] at hs
  have hb := even_budget (by omega) he
  obtain ⟨hk, _, hk5⟩ := middle_bounds ha
  have h4 := ha.fives_fours
  have h3 := ha.fives_threes
  have ht := tangent n 16
  obtain ⟨k, hk'⟩ := he
  omega

def Smallish (n fours fives : ℕ) : Prop :=
  (n ∈ ([15,16,17,18,19,20,22,24,26] : List ℕ)) ∧
    3 ≤ fives ∧ (n = 24 → 2 ≤ fours)

theorem one_odd_threshold {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (ho : Odd n) (ha : IsAncestorList n a) (hh : a.count n = 1) :
    Smallish n (a.count 4) (a.count 5) ∨
    (n-5)/2 ≤ a.count 3 ∨ (n-3)/2 ≤ a.count 4 ∨ (3*n-11)/2 ≤ a.count 5 := by
  have hs := sum_by_length (by omega : 6 ≤ n) a ha.bounds
  rw [hh, Nat.mul_one, ha.total] at hs
  have hb := odd_budget ho
  obtain ⟨hk, hk4, hk5⟩ := middle_bounds ha
  have h4 := ha.fives_fours
  have h3 := ha.fives_threes
  have ht := tangent n 15
  have ht' := tangent n 21
  obtain ⟨k, hk'⟩ := ho
  by_cases hsml : 3 ≤ a.count 5 ∧ n ≤ 19
  · left
    simp only [Smallish, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · right
    omega

theorem one_even_threshold {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (he : Even n) (ha : IsAncestorList n a) (hh : a.count n = 1) :
    Smallish n (a.count 4) (a.count 5) ∨
    (3*n-14)/2 ≤ a.count 3 ∨ (n-2)/2 ≤ a.count 4 ∨ 2*n-9 ≤ a.count 5 := by
  have hs := sum_by_length (by omega : 6 ≤ n) a ha.bounds
  rw [hh, Nat.mul_one, ha.total] at hs
  have hb := even_budget (by omega) he
  obtain ⟨hk, hk4, hk5⟩ := middle_bounds ha
  have h4 := ha.fives_fours
  have h3 := ha.fives_threes
  have ht := tangent n 16
  have ht' := tangent n 24
  have ht'' := tangent n 28
  obtain ⟨k, hk'⟩ := he
  by_cases hsml : 3 ≤ a.count 5 ∧ n ≤ 26 ∧ (n = 24 → 2 ≤ a.count 4)
  · left
    simp only [Smallish, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · right
    omega

end BHP
end

/- SmallishKeys -/
section
namespace BHP.SmallishVerifier

def keys (n : ℕ) : List Key :=
  (List.range ((n-10)/3 + 1)).flatMap fun t =>
  (List.range ((n-6)/2 + 1)).flatMap fun f =>
  (List.range (n-4)).flatMap fun k =>
  let p := (edgeBudget n - (n+3*t+4*f+k))/5
  if (k = 0 ∨ 6 ≤ k) ∧ (n = 24 → 2 ≤ f) ∧ 3 ≤ p ∧
      3*t + 4*f + 5*p + k + n = edgeBudget n then
    [⟨t,f,p,k⟩]
  else []

theorem smallish_key {n : ℕ} {a : Multiset ℕ} (hn : 17 ≤ n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (hs : Smallish n (a.count 4) (a.count 5)) :
    ∃ v ∈ keys n, a = shape n v.t v.f v.p v.k := by
  obtain ⟨k,hk,he⟩ := one_ham_shape (by omega) ha hh
  obtain ⟨_,hp,h24⟩ := hs
  have ht := ha.fives_threes (by omega : 2 ≤ a.count 5)
  have hf := ha.fives_fours hp
  have hkm : k ≤ n-5 := by
    rcases hk with rfl | ⟨_,hku,hkm⟩
    · omega
    · have := ha.five_gap (by omega) k
      have := Multiset.count_pos.mpr hkm
      omega
  have hsum := (congrArg Multiset.sum he).symm.trans ha.total
  simp only [shape,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.sum_singleton] at hsum
  have ht' : 3*a.count 3 + 4*a.count 4 + 5*a.count 5 + k + n = edgeBudget n := by
    split_ifs at hsum <;> simp only [Multiset.sum_zero,Multiset.sum_singleton] at hsum <;> omega
  have heq : (edgeBudget n - (n+3*a.count 3+4*a.count 4+k))/5 = a.count 5 := by omega
  refine ⟨⟨_,_,_,k⟩,?_,he⟩
  simp only [keys,List.mem_flatMap,List.mem_range]
  refine ⟨a.count 3,by omega,a.count 4,by omega,k,by omega,?_⟩
  rw [heq,if_pos ⟨hk.imp id (fun h => h.1),h24,hp,ht'⟩]
  exact List.mem_singleton_self _

end BHP.SmallishVerifier
end

/- SmallishOrder26 -/
section
namespace BHP.SmallishVerifier.Order26

private def w0 : List (List ℕ) := [
[5483539,6304464,13290950,24548675,22306201,21052658,10073131,26321073,24957131,
   117069,1317356,12821203,21780517,17982478,4481709,21247532,21284115,16554674,
   26390094,25939265,17470208,15768136,3816760,23276295,18515235,1870212,239345,
   25678850,3198180,10628537,21506509,6868077,8099920,19276144,3675916,9969750,
   24661364,24598688,15737651,6000649,3885365,21021174,18076834,12030147,11996409,
   2447378,11159127,18551082,14128344,7429806,1652238,4658576,14363721,11175975,
   20003460,15485737,521940362,713263604168568350887514905435381815001],
[15313680,4548258,24588517,8922894,9885285,8969880,9841139,14844490,9015306,
   26744084,14358664,3166288,6626615,13646424,13766224,16101922,1345911,23378604,
   19194983,18048245,14192354,20746708,1495217,16045841,577269,19087060,25182451,
   23212074,18076164,25362700,2267830,4500527,24446991,1662184,17290379,23106120,
   5283235,21169834,14715147,24554724,16016818,20651469,23870885,24959096,8587715,
   23081166,11713923,11543669,11061936,8132386,10605097,18657931,19948902,20321858,
   6391408,17788336687407156,317835239451126501714940994504130994912],
[21322095,11538487,5856568,1255213,8718787,25680044,13928042,25373872,6062403,
   20040232,16918732,18042903,2251435,10007234,17222454,13076661,10786549,20009238,
   20615590,2145863,22551608,3167693,17440200,7058446,4831755,13909016,11802642,
   16800535,3707119,18077748,8046917,8106456,10900206,23679142,21400313,7684717,
   26712744,14203179,23191025,11043119,10065348,9177472,19353720,12720235,2104953,
   22531617,19407969,11293025,12838019,16818319,26320241,5301937,13230457,8475954,
   555363743771125094629593,911150767645266059438517834034441446915],
[8428662,2463054,1684778,23378191,23399180,10754159,13799032,22446831,3556585,
   5723751,19383350,15126673,13919862,2379142,18983436,314822,18109145,21761038,
   1581794,13741066,176943,6964245,21046807,6793002,4807904,5781880,24602182,
   9621131,7428556,25431573,18554347,4893249,14242929,26646711,25481262,9841412,
   1821897,8786645,21518361,18521218,2539891,26399787,5751026,18592915,1870508,
   26464580,5818388,15871224,2608640,266456,19683536,12291117,13346379,30001729903931955728322010692664,
   101046426056608241042831316200457553680],
[693604,9883724,16132178,20200153,23210568,22807152,6957523,3583496,1197266,
   21792150,21750483,5299569,1673424,16285928,22262562,14238976,14757553,21283920,
   6609121,22024835,24946914,23177649,20087537,12324007,19612391,10227927,25735695,
   19049067,4437746,23089613,6771978,23234822,15077817,14423443,21531851,5711385,
   16115379,22461623,7464080,25628052,24390771,10984097,21238055,1507670,16950026,
   10264338,12785064,17392643,2109793,2251881,1162328,7815183,23772459,15290852,
   11254825,1631437,13710426709,956763839062646764926635534680224186786],
[563306,17378541,8407078,4955481,23085706,10887736,24578832,6018634,13064231,
   18588128,18438457,14289257,6619603,4478353,15238212,18450191,20983270,4243648,
   297175,20065321,19293432,22654158,12324436,5972078,16047682,26683653,16418437,
   11259113,13707872,4864364,13808273,26328727,17243727,4312242,19096845,12657414,
   20586543,25313367,12078809,2936950,9590578,25593235,3153461,1884430,9855153,
   7513876,14099575,14329347,2728293,13975275,4544199,5790080,25860534,18562274,
   3397132,161488594227205334,900034510437626689648480118153496977410],
[117253,8978821,13939503,9167097,21496370,14994986,17865140,23253283,24208404,
   11200136,24951306,13319351,1507766,22058419,18033080,15852865,10880755,15973105,
   10799523,18273861,18230567,23267929,20155045,25493766,16376994,3291553,20658240,
   5020391,8763125,9031760,9945465,4253225,4853472,15360488,5254858,24483602,
   3691992,17411564,3386449,3362190,4819279,23757112,12726024,10728100,21183495,
   24627344,14165671,8623300,4269112,13260824,19271339,6672432,18915414,6609454,
   26768336153753416160938768,142944834480322996567062654520115933376],
[49765,316208,11540911,17508007,4953428,18033945,9495218,12229329,11831897,
   24544947,26393827,23469707,20725897,239092,24663598,8133078,20078951,19947594,
   1772996,6960264,2799396,26937870,6335657,8882583,23512852,22839820,5922375,
   13910354,8628693,25484847,12618386,13640233,6039661,24330663,16374352,13207557,
   26709730,25283954,742546,11317382,24916609,8504652,9907338,2330731,15743201,
   6931599,5525616,18416960,20766061,26423745,12880945,24630368,2264648,21448881,
   14953176,16122538,495068567827,876014162651396094924221194923690537328]
]

private def w1 : List (List ℕ) := [
[819593,765074,10066027,23346823,8503589,15378449,17578791,25268659,9787438,
   10989074,7952803,711267,23891544,9510927,22647176,26984113,18546764,25339944,
   5314609,20385866,14703687,19249861,4514356,8102700,24654033,4969696,23482692,
   12760810,25298516,17053442,19932712,24756705,6608462,23187810,5353523,9691875,
   10730609,5484193,21510327,2727329,26915301,11735717,12172876,24324521,1579732,
   10947144,2932145,4718961,12342713,3490222,1874424,6947250,26878180,26744467,
   25573638,239902039457087026,346225780645759116737587973511085988267],
[105824,349487,26303725,26492501,7897426,625420,11607318,8948172,17214580,
   6573517,26853578,12110598,21180996,21152014,12060697,23694375,24942639,3604614,
   5974261,790256,17861190,23581225,14203459,11154441,5318033,15752601,7883411,
   8140960,5294346,4972975,9478516,5454953,4935728,12758163,22581504,1890988,
   10589604,22095908,19258841,18565427,25467567,3541640,25738613,1750648,12833546,
   15413383,24750497,5020974,2834532,17128873,18650391,16363269,22141143,26753385,
   255294365305150964283934400,603563847430085758078709148589029625386],
[122886,53712,533067,14466705,3489876,6706541,23364236,17949740,23256722,
   175854,15746220,9582101,17883879,5848789,4802146,2438240,14362868,10527270,
   17917559,21137064,25547055,8181968,22032498,4530982,3423287,21192214,14769481,
   7978670,7750241,13722208,23869568,9551074,22599811,5872298,24385997,16501510,
   2514063,9841458,25451125,6472258,26370388,15044662,20187181,7944459,17973258,
   591161,26577591,3685931,22451460,1409251,5714183,10970515,6611378,25339244,
   7651992,9870483,16894374922021,1091615598400327021545971827115113629456],
[133750,558898,5578,22470248,2635574,10244429,2605770,7525906,1429903,
   26218993,24592721,25725202,3579187,451063,21290353,26759212,12899906,4299120,
   22172266,22063310,20991751,14233611,11804100,533301,205289,13702353,3680052,
   25320630,20175212,3874986,1533124,6796564,18071182,14752179,21576118,19959157,
   26988715,12130978,19371556,12324583,25442693,7460234,16459123,3725006,2113207,
   6828598,1638679,26546469,7382560,9920550,4467468,25238935,20455204,8424227,
   3328716,128345366914917253888,271517688431918775104391411776107978424],
[819505,46660,40623,15518433,15736184,5871884,4479596,7820596,111852,
   5441076,15302936,10034924,24828352,9777967,3917029,9515045,809298,24251641,
   1360459,6984331,23890374,3526166,2529615,23518482,8850768,3454517,15094832,
   4205107,6293879,26745409,3737921,23158055,18191896,23726860,22287699,23574281,
   17447236,26478218,18008463,8455946,17138317,3971568,438053,21487208,11682920,
   15128361,18026258,22395064,8968335,25833587,2785799,20604034,4677254,20167853,
   7054445174008539389812159831,311918236354954720659586657126427780520],
[297228,173591,349325,12746,1297716,20288620,6702688,26643937,14753142,
   24756238,25643275,702777,15742740,19312132,26436172,5947727,24367512,19532501,
   4679174,26959923,9154181,9541956,4557288,25413957,4598528,22842732,11313159,
   18037908,20589102,14139860,16958753,23167149,1183349,19993135,13340327,24631545,
   14180627,1232642,10788354,3737800,7522349,5984526,4957688,1384689,772630,
   19095168,22103752,6669321,13911721,1154540,1789271,11999417,3729040,26368386,
   13850338,22390351,25278897,23669798,859476008447405606811609284817967176003],
[738738,115300,470279,344536,20370990,4448998,25800102,12591828,25183885,
   6467250,12257591,16866644,5309651,2902419,14804306,632141,5970281,17549321,
   2327846,25568840,24956236,1643626,16783033,22430135,5825032,14880185,21470596,
   26824964,24138867,24386212,10718850,9101603,1780195,23594649,5578809,19121775,
   23199820,11655636,9018542,13402598,2792740,3933548,11617561,18330937,13807652,
   10126774,13163567,3166417,10699121,16096901,1512017,20602358,8889794,17481477,
   14687957,385162,567890499023954,1071387321521777552045082606568612282850],
[601816,704805,627929,347671,14451320,7693669,17065711,4930904,18983641,
   13052463,15355120,1483225,4407697,706277,17830392,5646872,1423959,7617614,
   16569453,12802323,26381671,26359856,16329395,3688696,25175531,2365561,12953138,
   4819348,10572485,23692462,17991990,10492584,21772720,22517810,4509874,14223716,
   6903849,21540525,3908224,22741220,22341271,7446543,15238231,4721356,25208983,
   8433675,12701749,25364905,2667765,8001974,465271,20683081,2327652,3711369,
   14394835,6460523138072533385229,328850925287290192304545823720640414281]
]

private def w2 : List (List ℕ) := [
[395801,639092,640750,375361,11557337,6825706,20027128,3613323,9119309,
   22544940,21368295,4967847,25396486,5709185,20011695,24707393,22174029,1611958,
   23581475,19611833,25271368,11091204,22841368,15480108,6338900,26425351,10567077,
   18627597,24529035,9020561,17372395,19926052,18567243,21291408,11130096,11983055,
   19576966,24327312,20089401,7605585,680665,21568817,19158104,10885496,12127781,
   9232037,409320,11174031,11320489,1877442,25703492,20129132,296581,3912757,
   644198004151693076645883400622,109721838439688031800302376690520856599],
[177263,515316,690200,461172,767781,26763905,20044237,1133797,6870194,
   3309929,15381593,23310965,13387350,534567,9906991,13421041,6673794,5902795,
   4249868,17010772,6925898,9684618,4761206,7132387,20716814,25264781,613651,
   11690705,15205495,723114,11777224,18998900,25678958,13248018,14179378,24744216,
   10588743,11274551,20109505,6303797,13641473,13779051,18465448,1421486,2594993,
   15278513,10279957,13982223,10169861,3713096,12038360,24190406,15754785,19174133,
   9070287,13357257,10748047,843395592,855210257302902727497211028122697246134],
[51300,838312,369303,731284,238615,1391720,16439417,12740208,2860462,
   3326232,10752073,11854261,23442675,26577957,6653677,10033966,12815970,10125776,
   19059064,17896680,17467188,538178,22091889,24582549,3487349,18878698,19440823,
   11548135,25564422,21598927,25661953,18229034,24923174,8008501,8800770,26750455,
   16275648,17006871,6624725,25254688,13718276,12600942,21084705,6854416,1778895,
   19543751,7800241,13340961,25645622,16125349,20432011,5889365,23662789,10070019,
   15010280,15409739,22539313582513930,158916295161594675087541943808153039184],
[182563,307274,230789,525419,500129,23342576,10936691,19966742,16333507,
   20349058,23731275,26794674,6751029,3966503,3473812,22288172,6739052,23481473,
   21346449,25270596,21176900,17620650,24912396,15090997,2153742,374328,4396391,
   16035416,20697263,1426616,17545509,7686680,2898262,18945485,10894341,2406095,
   18519778,18179136,22264450,14158084,20978157,764563,24546886,20384912,26846734,
   12866340,7969330,16486001,591056,21470953,9584312,9645878,26476781,21584033,
   20627688,952456402066443718467625,331614173940889680469895003163832355849],
[606916,471575,634659,374935,265588,2150584,314029,26738884,4557290,
   26828551,472578,17831221,23701258,26436008,9937282,4829488,9088787,19311656,
   19045793,26936622,3168658,3474070,18616707,4889057,16897423,23256877,15412482,
   17914059,7397859,4307138,12069317,10167015,708146,23631669,11255601,16421965,
   21169484,24429953,17050215,6465772,21056207,22565336,19996215,20403949,7344427,
   26223380,6888589,21272914,18285736,15741107,4464113,3825048,3592521,6939696,
   32113464978697449338017758252770,945956429539341510249330167878569441880],
[739404,549252,209187,217672,87444,89753,23448089,17544363,10258163,
   14927915,18888023,23563302,23225720,24816933,4673066,11551185,23079080,1467594,
   8013282,13885585,4481697,7452267,3868850,5362094,5739136,4885842,1484263,
   1552744,4838967,245860,301589,24923308,20755814,17178323,8792846,2236072,
   17996547,20163087,12585266,1709776,26561559,5946000,26321137,9574993,13052563,
   16548045,563688,16078132,24620680,10176257,8165129,7048206,24426603,14246389,
   25600514,19999425,14715318,15659213346,574613669033316151354779929199407991140],
[741647,71265,13009,402917,111412,832834,20292399,8981653,12265989,
   8107210,12670535,4773192,25600044,17155878,14306016,12944170,14830865,15205138,
   6761893,23504193,12860049,15379693,2835008,1890985,13775503,1222342,4726903,
   6445076,8041553,3352373,5837088,20587895,6069354,19217965,25533161,24830594,
   2458744,7390806,15489125,16115137,5492052,2741448,23256462,24955087,3691246,
   14924930,4214314,24385281,20234488,478627,25362928,7496233,16138851,25493736,
   1200498,22069327,328537808341342290,662462589782205133216312818239322663672],
[771074,801283,428720,732719,179889,386497,1664247,12660502,19418317,
   18553870,20195565,19554567,25516290,18665763,23724193,16342119,1289649,22295139,
   22166935,15423076,3614464,7132515,1155202,6987403,12704039,6883808,5968208,
   157392,14864946,21012911,26745322,3979023,2343273,1563952,11188485,3744500,
   25814512,22186592,1453241,19173944,404104,2666708,5645638,16921783,11545047,
   4784888,2824464,26629545,301817,14751884,14301815,1840371,18173416,19254565,
   4303265,23816604108305019071449492,201132431977012775463002373202235896340]
]

private def w3 : List (List ℕ) := [
[67349,590102,746092,631111,115296,205616,702080,6952023,1347346,
   21768740,2772146,5812248,7941870,7660597,13939026,26642803,16918575,11964145,
   10970611,24271216,20241635,23899349,15950912,14198213,16451723,5943047,25933026,
   175153,16040344,23385843,24131988,23268692,23629610,8176907,1776774,1511911,
   1448119,19369657,5353601,13772560,15309379,19027569,199268,3194891,5026280,
   19355031,18341144,9055623,25593102,19180053,13896214,21468432,21573817,10991046,
   7899456,21446825,297430,225086559565,432917030032004006504705351343154823991],
[273807,201494,606567,265505,148175,141767,243233,20056326,9114700,
   9986323,19715397,15074932,3375639,7083241,6345122,1742200,13372585,18431508,
   19532387,3718830,25241063,24754532,11097369,15444516,15486496,26290894,5740974,
   4466723,1651214,217394,23773460,10159520,22109824,24386625,14462595,13995812,
   26238113,18210274,10740915,22431501,22396329,2710731,19351236,7866390,25169290,
   7979125,4515220,12736055,21489191,14394920,341615,172619,15777994,23499980,
   9902680,6412921,25781995350264665849,11218873142379485227423770444199930916],
[738785,264612,85015,665191,661170,638347,742197,13735179,3511530,
   20615717,18887277,3606732,1337048,6738295,1598071,14997836,19269871,13279553,
   13814517,25303406,17229398,10511600,2895520,8885261,1139858,26512577,11581156,
   5327065,24692852,12035857,7804192,727665,18301098,26975376,19234958,16989522,
   21486916,11767536,22057258,17441379,4270895,25412725,18224840,18262644,5296472,
   16852204,12894838,24576280,22321935,1151687,205268,25567328,23553135,15374881,
   9885771,98290627628267145025469973,21630021482445136306678063920807563343],
[724237,66273,185649,217130,773773,695044,395747,268417,21467214,
   17073578,8643250,16048519,2299632,19645673,21365942,2693174,7871178,20400901,
   2662741,12255824,12593617,26926435,21333540,13122223,12361346,17274116,7398531,
   444821,5342656,20041995,9784590,15786327,16098376,26738988,6753612,14133841,
   12965384,7419072,23902995,5561561,7963403,20989719,26303635,5792174,16557670,
   15442636,9094808,22450579,11676448,25286351,26643665,26808628,7506541,18191958,
   23377262,116964,1592818,3893577144567,684934521483824316212864618227648147629],
[773537,728881,538351,627089,567959,254667,399075,380629,24183236,
   20201561,5825154,20129358,12296228,16417112,16926057,19446858,10704101,22307013,
   2905193,18296231,4706354,6443464,4489443,768708,8578563,14238153,5366795,
   1844881,4997474,26657894,5890448,13644586,21205676,13198378,8471855,16059968,
   5979512,6672493,6752864,8804772,24334505,16163399,1136359,21699058,8628022,
   25758103,10782151,9837109,1161391,23613056,1456469,800392,10774003,26576501,
   1788592,11010166,877892500957763438800,362885782132996754691680878104521325963],
[131499,416323,460585,727360,201455,540215,208620,91859,7522744,
   13110904,14261800,18275499,23149124,10967417,5461485,8564885,11641292,6593858,
   8094838,19711056,13788341,25726113,18240883,3981583,14696785,9800339,23630465,
   21213263,21284010,25534036,317932,26715187,18894159,12935444,8167566,22666350,
   22061776,13402386,8467927,19203209,12066209,87142,3956391,9545858,15205464,
   17564390,22822240,14176710,9789237,24790066,4986323,7411168,9884357,5872256,
   8603211,27647633274388781882755829869,586786180498229842094895238144888975626],
[134776,133359,302818,674359,210179,342645,565574,209647,645809,
   2577196,20076335,24304259,22068813,6907041,10007058,11657620,12354884,9450960,
   1449321,10785302,25756756,509267,1180430,6046792,3743177,25670242,7127542,
   4601863,23445731,15052913,5319886,5844647,19217826,375882,18645381,6373656,
   21151945,14295446,22340940,87830,9889014,14428403,16795796,1586355,8545750,
   24266457,25929897,11034669,20585515,8590034,5357184,9076846,14391953,24598035,
   22144271,5627477,10191059,18195169,13731079,937949628182104171347296453576112754466],
[18512,11876,201029,501537,427682,15784,799168,510594,255051,
   2864257,21128367,18917385,25598308,12649007,18145067,4678002,8491557,26772944,
   5719128,5265899,22487428,6313272,13882891,20229216,14358243,9037446,21548491,
   5839977,11820278,24466017,6347052,9682050,7808337,24797683,7517652,678279,
   16072867,17441827,26641134,4434742,24816204,10750166,20358346,22220584,23863522,
   1845648,24333552,5942676,21009795,22757585,18437932,8902066,17056883,24922927,
   14895811,4966160,20317462,129487977395730,345994510534360854947610472422969132468]
]

private def w4 : List (List ℕ) := [
[829547,427474,103751,246545,165472,819393,503076,396009,560537,
   9078804,23674644,13354304,15032369,20462764,7495117,9449104,20197977,16876932,
   23582086,21750457,8469191,5841225,1751216,4994612,6472707,24629867,11944657,
   5029427,17370374,19129762,2906729,3650318,21408142,443063,466229,16364897,
   12226631,22653635,22350386,5901927,8534821,23140993,9182960,13766440,16844000,
   5871970,9153038,7064655,19191992,9549529,9937272,23763524,18521737,18037092,
   7134250,14403599,4769290202700244622080,621751229428359341931497551753409873961],
[56435,535695,690564,578575,17737,648937,822762,459989,697061,
   18191654,12323053,17442247,3938484,13061873,20120280,25602112,26814158,15272131,
   5345838,6578839,9487065,22569260,20005604,21213361,8540512,8741421,10730531,
   4981993,6763638,2672781,23669357,22647833,7625111,9514229,10696172,18103955,
   12362115,614864,23119077,5778061,2864132,19092263,13943193,14692386,21697042,
   7360771,1329898,23401954,26758502,117139,25669303,19039917,14953508,16494293,
   26728676,375841142210866724498622735907,260945022108057801631252535774697084495],
[828627,41490,583343,741000,493061,262642,122540,530937,110212,
   133613,3183936,8947127,15046337,23896260,9189077,9999628,22037643,18305130,
   10563310,19339928,26330500,1804521,3443366,8633131,22065939,6006407,2155852,
   24314260,10752617,16114124,21149785,789093,14209605,16522761,9811621,24757465,
   25510257,3742067,2299286,25304752,25483829,24641828,3401134,24631520,8852034,
   8118994,26804844,19645676,17414164,16062503,17176995,14309890,1838579,14242960,
   5363714,9021583,1714763,13981129,436590919,578519741938206065110641286163948950632],
[401879,340344,283015,448006,791048,697899,152620,21970,433841,
   112720,1264938,2592329,17391722,15115622,13290638,2500082,3391665,7091849,
   3320364,23449685,2922241,450060,16074934,23144880,7362862,89355,5661293,
   7123572,680004,1790056,15929721,18436910,14461174,22522952,15968033,25645615,
   4775562,26496118,24936737,23665203,17139311,26763283,25891637,3520518,21007780,
   10967255,19154636,8816196,2727697,10202340,14243567,7387319,8737958,11699731,
   5913856,3918073,5734951,2449407074632006,978463938780755855248262345290909226296],
[646646,41142,312358,809268,733699,822027,578798,54547,264878,
   23335,23210002,16786759,8803819,2572425,21142009,16528936,22137111,25725996,
   12258023,16943497,25496882,14009987,14367476,4635019,572998,19326405,13714213,
   5282897,20579811,13916810,20391096,22330803,24261222,10552465,700002,3900838,
   17435123,4908226,19544385,24686597,15752780,4402936,3316864,26565939,25413205,
   11854275,16984789,13353332,17274209,16068711,6874168,10752592,8600153,21128582,
   20161952,20996359,142861410970705704070596,597230617470569510939395876188673608032],
[688519,51459,140633,314624,656178,558514,102609,528928,701062,
   699945,1333492,25862346,22632549,23617327,7344496,624138,25658547,2839281,
   7083467,22503536,11259108,1138441,17206290,5988921,9603536,15257113,4893300,
   21147694,20624654,2297453,2691480,15081540,3978965,4955606,19995908,504523,
   13939424,12691723,8179179,24419649,19672876,18158799,7457121,24323653,23890310,
   16077608,1262232,24498467,9182711,13828267,19342410,472630,21482221,17282200,
   5737137,9557531324530153068116792781221,1007276348458961286787770490367274232942],
[10679,26268269,20254934,19345453,5849386,15329000,5526089,8041041,17990441,
   1237604,8932833,12602437,14932267,11600325,6640171,24601680,3161299,23218528,
   7724801,18267457,24745458,26402191,4731189,23665451,1688599,9090339,18100866,
   6400024,26320278,3826037,25691848,25277607,10966512,9666978,19697952,26926568,
   21333303,22187728,18567402,7770370,7870105,6369393,7048776,15114256,2244151,
   23757912,23519790,16460354,12065171,13412619,22372646,7856818,25563246,2560565,
   15352230,21110377,4679894228,608106772607467146871585055698182103617],
[3570,13199091,11654852,5538606,6923018,1551075,11765784,3379853,17244397,
   15090247,8408548,24515248,7976108,21301302,613141,8896877,8988470,11592085,
   14784691,26580752,5971752,14986017,4837926,19006903,23701772,12637664,20754626,
   2631857,3712360,25417170,22109385,2818607,23449130,25831011,7396837,13844098,
   7856201,1578577,3550964,22460616,10593799,23637070,21434373,26886854,26659140,
   20981798,14362360,3294905,16108172,12654321,476432,24381063,14132996,15021067,
   22216805,18690564163793739443,157504635855704249531740441940112705680]
]

private def w5 : List (List ℕ) := [
[13958,4733042,102616,14459619,15861538,25220802,17209017,22791603,2676244,
   24907296,9020822,20714183,11746476,18220214,14428224,17976366,9095640,17417706,
   26951028,23676203,23389322,26411274,21266673,19271937,2410515,24942164,18663800,
   23547088,15515028,7687536,25330164,5589767,7447599,19632776,11649433,14391755,
   26464576,1822406,12097623,16027895,10535213,24284364,22138025,2375090,10597141,
   10957900,11570821,8852141,16864608,8627397,17272536,2137541,7733965,15374604,
   365175902230064571984430423,730441208117787621519830643670883361896],
[12459,117386,12046630,5954125,4562342,25445999,9822265,761001,6301880,
   21171510,19209880,11812244,13671818,14332024,14159008,607304,19937409,2346329,
   22855367,746083,6565935,21105913,13937207,4882511,12377429,24525589,6772819,
   23185162,10202229,6634929,1167442,17274073,23640432,11011758,20079784,13745172,
   23216869,21529776,3988087,20360773,22283714,26781056,20225497,17022258,24196564,
   5800290,21237825,26612136,11591123,9492752,14966258,23287404,796112,6840471,
   19108405,19284038,2547528222104,353624463373563279644872400310449608131],
[6443,598021,3562537,13081360,19610135,3792645,25799850,7713322,9124999,
   26391788,9686720,5509331,3674488,14162724,10142038,8174240,7423351,23911714,
   12734968,8933004,14850050,20400205,525386,14730656,19324376,22655321,16326093,
   21216889,4281929,23613478,23857637,18656744,6014540,22202116,3422548,12084320,
   21562609,20501864,25860424,14012486,2925911,16040163,8443636,509132,615927,
   3188881,13689140,9884782,8605858,20253824,20223012,23114407,12268882,6763203,
   2639979,66194721461011897007,523121497692232046004793292409287312994],
[25095,764309,10277475,8405028,20199430,24561896,2311923,21109772,18460462,
   25351692,25940206,22520523,3478183,4646162,15360675,24589350,13938819,19170986,
   15847856,18170661,16994347,5639529,14130789,663928,8741574,23579694,24634433,
   21582921,4572467,13842952,12958018,3169352,15904394,4655129,633065,10236932,
   15930068,5522474,23090977,17925602,12798134,7734434,9965318,583243,23662378,
   6667269,21550704,24266457,2702904,22465934,24427922,23299664,7778021,23715970,
   6333157152154713643291292752,53700820886775324694735892178775052792],
[13541,595288,281296,758489,24785225,11155185,12960481,19963918,26285679,
   24529103,3606288,16332944,6998369,2145586,11786039,3539668,24290920,6674873,
   14111759,18883658,3321473,10989345,9227364,18538787,4858529,363187,26401456,
   2857728,2772301,7985561,15078007,4708393,5440142,22462666,10261044,17371337,
   5507860,16966049,3591720,4629259,24724888,18995751,20716624,8858343,5811820,
   23403672,2663814,153061,10137878,12663343,14912857,18263161,12017781,13934080,
   18043104,15816899,21470258,17113294,90803039150624061399813528267257361619],
[2816,99112,576620,11683910,2270852,10136742,26379697,17176705,24789352,
   24330531,6936808,26327114,25933013,11256846,1828239,6297265,17546888,1854178,
   5496184,25364115,14106857,19203792,19158533,22353356,3190373,24584608,25824807,
   14335544,26464974,16339271,16888975,13818674,13962937,19342385,13865775,9516409,
   21056896,1464626,20449975,18492904,24257925,9953747,23088363,26739174,4919050,
   23279970,10231818,14360720,13253162,23867637,9800928,20186564,3758415,2345352,
   22168946,21179001,600749982666213,836675105471123899947221577739329083021],
[11913,538804,549331,5791153,1695021,15960441,3195571,21321495,20141080,
   8938822,9964935,15385609,5621865,1642603,22433047,3399224,7022731,12006481,
   23240844,1329327,16139861,18494180,6770929,10987214,13420833,10016856,5669506,
   3802797,18668563,8159374,19128752,74166,22389398,16501448,6831732,26529005,
   18890986,16173451,19533858,13962251,16928076,7119395,24588481,7093956,3643577,
   9185452,3605733,23704728,329477,485031,19368230,12280915,6367488,3838184,
   11241937,27587843394955416839845,607003042183099680870336234068412216082],
[18215,213805,647658,15130248,5458984,18212292,542895,596743,26972466,
   3419173,21062944,22414822,16876076,9208135,2426541,20166400,1880834,20483863,
   699912,1497424,4438735,23080529,10916212,12014277,12029558,12722789,18601069,
   1514130,18993685,12161059,9949990,6575351,16930279,6628416,4869816,3970060,
   14703721,18006638,18343617,24485580,3497031,8789175,3279062,19374414,16491952,
   17565321,11084484,2580821,25478226,12780851,13994388,24720558,22598405,13077193,
   211440418151302229237391833602,52677529692322321604628732571722275351]
]

private def w6 : List (List ℕ) := [
[21680,529064,361620,549523,13159621,10072256,19668584,26249453,4609113,
   22647544,5250638,10162405,3555567,24565447,23596491,5685554,25331168,5332630,
   6801549,6660857,22262089,19400995,25731882,6348466,759427,5760689,25218070,
   348206,25380072,3510584,13715139,11774421,10540036,13898290,13950419,14756428,
   1638838,15486294,24235826,9487372,7389987,6400278,11718338,6425858,2707896,
   7815369,10274260,16299351,8600364,11976017,20001135,11845120,5592552,1165036,
   842228,13255032,7057204,88357007,342170154264369471981456519245369970752],
[14404,211370,694632,308468,10211776,20000521,2872786,330928,16868929,
   18595250,22028397,18972742,1845397,12367108,6604023,17482964,20322432,17423698,
   7524042,10883621,1889572,10032912,2679495,3888503,21071048,5909942,1784087,
   24648485,15754568,25447079,8969008,23480559,24123832,4818294,21585316,23749778,
   9670255,13118757,15249657,3565173,446097,23609094,12958808,5669960,11116769,
   364018,11704817,25803043,16565348,5946690,666060,22415000,9111852,9484810,
   7715584,24940036,14231019204494754,113421882360418200185865386815077466548],
[20911,690508,34840,805367,20042276,22583571,17140196,26838569,10526894,
   2540716,11148872,24484946,2254167,15247456,3980501,17913881,637670,1659143,
   4789911,2384528,23877351,9553400,11275781,3184326,3329426,18441740,24761125,
   17245825,19086027,14330067,7819404,19614957,17229545,26454550,8042851,5679125,
   20980907,3609357,8541760,11820563,1874326,12098572,2759429,24536737,7482384,
   23503247,19175854,4937194,12362264,16353579,4209953,20721962,9574445,23371235,
   8850193,457752898673285241781294,330262621450245339070915494056271389157],
[19927,55531,349783,86318,10232002,19015210,21468855,5651981,24194592,
   13285976,23450409,12705300,25870407,26489967,14097995,1390769,16499990,7050027,
   19696109,11927637,7920033,26841194,15785129,26456270,23257536,6407562,20596950,
   18959600,19937001,12067507,16442577,9001635,4604360,9027884,3153238,11681344,
   3983115,24379544,13847668,16900292,15098932,25826511,14467778,11812165,10794548,
   10133126,25248918,14732708,1152072,20267064,15750567,10624288,12634291,6329856,
   11862624542108075492076855499890,899389935215422517797029089223327015430],
[24662,515080,361877,548109,579276,21438791,4317386,10804865,15850677,
   22328902,8454964,12102243,24597753,10032175,26730918,7619736,4502306,26354066,
   797348,24448557,16861241,15285387,3690917,11934354,3461612,8072385,15894838,
   17158917,21083377,20454521,14274734,15509267,19107880,6438931,14976675,11141497,
   23413416,24683699,20191687,17045185,447567,25728208,12836032,22654712,23726131,
   14007841,14763728,19019459,14737796,24717698,24525508,2429959,7710319,6867471,
   14472202,9193475,2463123,9888908736,135681829018126188783681090240064870113],
[3588,558297,538900,579687,468647,25219266,10964242,26386510,23355625,
   5262849,13326052,15407604,601208,15482531,15393857,15832644,26644039,6415403,
   12362070,2744672,23561817,19979857,6774417,4239701,18531053,3169449,2699285,
   24908879,21806635,20680228,7485125,16947883,562600,25770134,5877167,24947335,
   10565135,6565101,17112556,16800408,26529900,9837136,7972620,22056204,8431623,
   22465752,23145970,14230720,8969540,9588907,15248141,2860071,24521862,21046828,
   20619801,11123721,76577004863508176,400168027225197323460387240792950168847],
[9396,82218,45273,157059,269648,20589232,13715606,2117833,16519862,
   26842123,1152685,14792273,5848726,22069913,17582371,13380406,6785687,2799911,
   14683959,17367597,25535911,22338962,5295658,505109,12147462,8161551,22262232,
   24818232,24139818,23345521,1292482,3876404,1557751,22383302,637592,2240229,
   10683667,23448816,26751150,13252399,9841056,3772690,14757892,14437572,25465349,
   20244021,3706936,11099688,4429167,9051255,3489291,24755373,5440296,21345746,
   17870086,26979331670380304968178771,799095896477434769969233115371477028262],
[12427,639726,172493,737777,517579,771693,13995786,3707641,14190019,
   21599553,21778156,5934473,23289065,9771377,19309653,5644295,6899353,20437461,
   7622995,17614162,350475,8590935,4743206,14305734,10234927,8526893,10263989,
   16961610,20206819,4996105,14354575,13296782,6925952,20229814,3761568,16828903,
   13195315,3335876,3461584,2262327,15849477,8480067,18953728,10886519,16128789,
   23322636,6951253,15490538,2515982,23739672,22565600,7933986,25231916,20743844,
   5709368,18032130,8924337,210152737122,860437310558492514550927981660837785635]
]

private def w7 : List (List ℕ) := [
[7722,441669,45319,146029,18607,548281,3629420,22818951,22110753,
   22366606,2273998,24296242,10881305,7112847,6358769,796053,2767191,4491860,
   22652495,20683286,8590901,11031704,17079041,5497968,19139723,22204215,4473482,
   12100947,24248878,5545312,6423851,23346712,13097392,8752321,21407480,13634721,
   21247559,24479983,25442834,16548113,7461904,17402923,12046518,21266515,14099573,
   25409741,22748587,18557140,26387041,25677347,3582031,10279509,4769846,21803616,
   18225858,1376980,22172052318902925318,328664752657889743975316255354631082368],
[3478,201445,494002,644377,819883,760076,2264761,13240073,7414240,
   19616264,7461971,731628,10788384,12157233,9798866,13681223,1676302,10584148,
   19257610,4825515,24609874,5583305,4853173,26556973,363575,24780849,17158761,
   5850248,13817039,15115378,9950996,25792303,545880,15842100,13778168,9513110,
   22273313,13383833,20425966,20458038,6864386,11756780,24549496,25759976,16893113,
   18488661,23872590,12731077,15046406,12638640,19585228,11814711,15444752,1180293,
   13637971,158000353766892874651731753,533840168165285804715611642601508331874],
[6480,529125,494835,309029,740457,331116,674061,7857740,11178377,
   3917281,11537207,21551589,8553871,6469108,8764550,21355310,6801589,5595328,
   1411537,20976067,1855794,20604228,12100356,9474598,2645418,448850,8441047,
   16496693,22775304,25397419,6725250,7941738,8526858,12592741,9208526,14189067,
   3677938,9953301,9668240,23683623,14427282,15062726,756014,26358865,23481797,
   9028291,19565968,13408376,24795212,3153988,2702099,26249907,22430841,14915125,
   10994081,17587513,20363601,27153467124981,521381053144953958959668186198926874126],
[7628,207478,344502,53675,352450,254340,469537,2254003,14257289,
   25441732,24579417,3319111,15276052,15974873,24266317,11613241,12597795,301177,
   285144,25249815,22807794,1155145,2492148,6935617,13779061,1760051,20493545,
   20684592,24722952,18929800,2600613,22326276,7406283,18489976,21466553,12114406,
   7047733,18653367,6033136,12214979,20424203,19038892,16160072,16857716,19025302,
   21223954,24608873,18010511,566666,6696720,8854325,10038420,6462477,4541199,
   1397445,8798887,471885667825265713361,1038562801069202641986103260763629849289],
[22282,369742,43814,836037,142960,557176,419077,1859171,24598787,
   9547559,13862451,23888106,13947595,2831489,24518005,1461421,2925715,5943753,
   11555159,6915544,5027306,1716946,738963,22226500,12704258,18137774,23314436,
   9067827,12852335,8438114,16377505,16001412,16455952,19389611,15948945,24682061,
   469197,21565230,19665013,7411413,14893458,10604736,24196434,1794713,25695887,
   6041126,10802722,19053638,18415779,8540245,7987630,18106893,503064,399490,
   1810185,13022979013832399994864383667,383710476819124001185998397765523225206],
[9958,76068,306989,55438,479801,267686,545123,427362,24269056,
   19339041,10105368,9160022,16803425,8770730,16276642,16861736,11111181,7876023,
   26423556,24161076,20122165,17260150,24233162,11547333,7724835,8982273,2142695,
   14302485,442072,26501328,5539296,24919410,3663086,11091235,2827861,23890560,
   21603334,17074579,23679078,22529417,21160551,22748590,20289573,12765397,17978477,
   14234056,5454447,22268682,714116,18295446,25408245,18135819,10624544,11681100,
   3768552,5473424,4800947,18616417,3148246,558545395459334151873579160085708421494],
[16504,497964,181879,22260,239689,404723,721100,529515,21338860,
   2704439,5529812,12033778,25667266,25484613,2524846,9033042,21552914,5330221,
   8020368,17435841,8545719,7354945,8893817,15837974,16300192,7774754,12338568,
   1173227,19579597,14736019,20258827,1848788,3751094,564920,14820460,4930058,
   26564802,9053505,22154696,17290409,14211747,5638163,21299588,3728775,26804976,
   23662809,19089068,16915718,14881833,2641697,19118437,22855309,11667042,13657546,
   17982057,23323947,2608548,672918568418630,222997107989294810145783985045521042073],
[21721,376985,843186,667841,352457,533743,37223,444162,4404529,
   11579718,22648911,3300549,23115856,4512135,19534216,12335505,6760719,21168695,
   9493972,2831731,14705173,2690437,7521331,308016,3967245,23431718,20242489,
   22093546,15263043,9622562,3651184,15040580,20718307,15915796,828783,17441002,
   22462691,5624249,12605907,24627509,18169607,13965048,20582090,13356594,1322383,
   15295143,18562339,21711168,18879175,5524621,1643269,5924339,5839104,22430432,
   3422624,19585296,25092546987473312194193,26201974690984619098780948225419707815]
]

private def w8 : List (List ℕ) := [
[9581,115044,154060,614535,746953,655801,297571,398868,5515694,
   6752665,8412659,1586961,15774914,10260970,8966731,23781601,6015793,21226979,
   596249,8032694,20263493,23483890,23347942,9682959,1127538,24918357,13875759,
   4841780,16271911,7364983,25374826,21415265,20744566,9998544,23734341,18522231,
   2339350,14786145,13912373,3353173,23569155,179846,2228849,24526195,87084,
   5907193,9460485,6996435,15346869,14690539,8478017,10652708,16932147,6599425,
   11551865,181309408640794622884287270280,601187147729289627068345055543590851816],
[25321,148978,667343,800042,792150,309648,658898,647401,5543,
   2535174,26936744,21168761,12763183,13279572,9653045,21408228,20462370,6329133,
   17607830,16172619,18091051,442508,13175111,22479431,4966005,3441328,16277765,
   16484899,16792866,1512691,8851745,23757993,21028046,10946915,24773322,6560837,
   22395619,10488593,2790964,2140552,9162198,22373585,3950649,24530187,6015284,
   7457104,26783840,20436406,14230163,2839308,5002451,20256451,16977931,15237863,
   11842341,1850609,4473581,8174795,214637699,640867300172753954030095655212062040072],
[25770,427403,21198,308563,661965,120576,239736,244224,634070,
   25665646,16146694,1350195,10013413,22785092,12148776,16962999,416271,16364053,
   7082041,10982502,23774697,8036919,11199921,3292908,25691850,5914835,25727447,
   17989890,18887842,13709496,10244183,6720802,2121336,8162797,11836481,21081905,
   1739210,10144848,5713398,23088644,21731367,19026553,12069255,14985864,18912495,
   26513751,8837476,3772850,9018905,19350920,7625846,23629320,4442777,11097440,
   6295954,22499718,26231854,25662930137253346,671356526463599417966113167100202352948],
[26080,53035,688517,306900,103922,346777,220469,215051,571976,
   3358105,11050625,22554156,12324103,25666954,23354801,26649606,2306405,23283055,
   5771591,2789578,22368353,3401296,5878937,24531215,11656738,12665607,14768808,
   14245377,22596910,7430281,3885216,21356207,18667570,4753198,23322212,14697955,
   246419,23466090,13862661,8521738,19997040,19271271,25726258,11018863,14358254,
   15062803,21751296,14440742,25825326,2861492,15770701,26281128,11688973,21446853,
   8783064,20265205,26580770423544692020536,1037479474991924362459291853757324730423],
[6745,360772,348230,2308,822913,175411,267911,598415,725768,
   14763831,4660781,13320627,20646329,13852993,8590573,5320303,10235125,1311330,
   26520011,24715048,13116487,15406593,15371564,821999,18109446,8763107,17053703,
   6395457,22565266,614513,5822222,11747956,18419916,9677615,23777039,11111912,
   4718979,3756747,9922213,2697624,18485496,4969836,23288881,21433391,10183309,
   7844867,2448176,24757573,13797074,17280567,14106965,9570048,24779242,26631476,
   4818325,24392067120155088335345901062438,945135034852173557038155442143141573955],
[2833,510730,124368,9906,239011,200308,575853,725106,366000,
   178184,6632047,15279917,12880609,25173743,9657892,8508822,18531126,9048843,
   25364531,6897892,2733326,21739224,21450064,1744964,10628206,9815653,11778773,
   23258122,13669860,5452354,6664278,13961894,4462613,21152227,13141774,23707727,
   11325877,17929913,9897334,8881872,18308362,9197177,6848883,25277157,12310004,
   25690823,19644473,10236931,11997999,7963016,756788,19029290,9965967,18483429,
   10103539,499490,10732801,12826196,7556870322,543313306040115160151313877638965803216],
[19857,694769,317505,104203,410250,396705,220645,702605,840973,
   232981,21443657,24400356,17914996,12812843,7424325,20601646,19030733,14932226,
   9003660,5268193,4919091,12208846,6817369,11003401,2433520,26626242,14017843,
   17552683,23631596,7790388,7017997,14886672,22132738,25790854,10954161,774344,
   1885419,20615272,25414179,22756741,11248813,16791027,17866008,19341865,16529461,
   6938187,15261029,6644865,12044467,8749537,25221132,26460296,3646598,13295684,
   20991300,3490368,9459015,803897192553780299,112226711996745522217669974096318258415],
[13797,365332,308832,165015,82144,740081,596305,341448,429634,
   477433,17913903,14427765,836912,18112837,10205419,19176789,3696373,24325226,
   15342291,25683335,17155684,10880818,699880,13339670,26382082,26925476,12724239,
   9044134,26530966,5604816,6305961,16272502,11967991,17938836,26658867,12132531,
   11620536,23343470,12888112,21301558,19045519,9939476,5639381,14288081,20602376,
   1322695,13389282,6726320,1121911,13154387,22056078,25364625,3826951,22432280,
   25630848,578807,2725564097647714772540183,989103142540503639490328606335532456461]
]

private def w9 : List (List ℕ) := [
[8208,287078,365241,215556,800833,218743,376084,630048,563204,
   105164,565029,6372398,19611723,26424500,1182993,25732739,6622959,572579,
   16464112,23302445,3965393,14157459,25473674,8459602,672054,173514,11968965,
   25396599,4786956,6926512,15503639,11816745,22516417,9552266,12626062,23182737,
   1166679,20078242,11553187,15295152,11215253,21483286,9954355,19577196,2864950,
   1362086,2350649,7791114,2523380,21180440,2249130,10143319,5515768,24288665,
   22289782,13669998,14141685,774690,645876199075,576003884303479231649812536673823922948],
[24782,668164,670406,673483,361877,724005,514373,363026,106976,
   249216,6661,20290841,3586417,8729366,3321994,7902851,15275360,26514517,
   13051494,14814690,18092472,20076557,9853351,8464887,20988248,9548341,21615799,
   21218063,5686003,19186019,7938058,23138791,1249026,20660872,1531316,26413367,
   23905621,19282993,21809865,12045865,19317889,21561962,831716,4898217,20385456,
   26387204,25344245,24820050,12368141,25461426,1317353,6728420,24232203,7047978,
   1819861,1476857,19989249,17909204225645315609,396180853069282055152019813028946746534],
[14552,591234,665784,286837,828814,90118,98745,300240,637977,
   746868,296259,4462264,4622598,14410037,23569735,1233155,6966698,21390471,
   11022098,16482900,20129356,24713772,8829649,15327952,18080975,16442436,13099446,
   26493706,3677235,1267096,18586017,5324593,1202551,9870454,3904902,2560016,
   14919016,3825326,21809296,3527820,5611257,18533741,14847121,23663618,10096983,
   14126672,10575296,5492464,2469895,20644393,1558894,8410195,19442376,15015988,
   16821811,7848626,876863443669300308889715777,984094326821278579273044469522410291592],
[4567,2809,20134936,16788257,23763219,5282827,21577415,2396353,17072770,
   469649,5811445,26501458,1795466,4456657,4442635,10931505,17174250,13051567,
   3390612,5685452,20482820,14190023,11740601,7095749,3366255,3771089,5574050,
   10048783,13281521,5855639,3335701,397430,16883894,17239045,23869510,24371681,
   21808613,6892618,19019025,13262323,17062223,21354287,4929802,12640683,25854583,
   24722061,21292152,1638549,6739577,21503265,8789620,1424164,7626402,8454578,
   24666473,14364270,3446369,25758089,396920106458767609094498310476086581910],
[9263,15536,23398025,4529840,8534402,14985238,3727152,10032593,5019266,
   2923808,3638003,24479973,12891856,18211878,19408559,9157194,4787654,23465231,
   25830091,17422433,11586355,19107947,25308179,18417703,7888079,25637969,21398983,
   21364918,9634040,10080825,22387297,13098040,12832017,24269161,17255924,22201783,
   5317761,11801935,25186773,6733622,25278022,2302378,841316,17130598,18551200,
   9229042,25332752,8096525,17214920,3846407,11110897,15033026,5450123,23114325,
   5690508,18896152,711157045963491,1082002035455500148531711523053934777965],
[15127,1197,20360921,17383189,21571808,5490150,21384241,11593048,6685112,
   7442774,18567277,12001417,11702065,2120760,2742417,10209747,4605202,2788665,
   24629666,26984751,14976205,23342767,4561485,10667622,2441925,10095085,15511111,
   24231180,14818742,8442210,10781141,3497222,22270406,15260880,10159180,12161804,
   563928,14779781,22845060,20096565,16375143,3555603,8147161,16923832,16829187,
   8571274,10139367,13272217,8487449,10946688,2708502,13960688,11115919,287282,
   12079904,24313027450309105074408,983890628075575233061259130512520365396],
[12353,15799,1828373,10137828,21743181,7345891,16425609,17838201,5573428,
   26267172,23700589,6958893,10585586,25894964,22143558,23547974,13208235,4613749,
   591309,5880363,13701329,17400174,509028,16065718,5298873,1203792,11291886,
   10176919,4849864,21530026,11789587,2399410,13373972,6788569,24823182,22811762,
   19186152,23313483,800880,15882355,11032663,16403660,7422322,15375906,11577353,
   12918806,26228938,5333517,8619799,9182635,9867640,12884136,6398487,5810416,
   119670681094737150608995097359,949948092533269116826576786940592500217],
[15399,113,802326,11744041,14207192,18188964,4438402,14685443,6031863,
   22622215,21024428,24695590,14992427,3805456,19535233,16781890,9022645,26642705,
   1195557,11560438,5484914,6862998,9198932,15341879,9458195,21218643,25771409,
   24945008,16013765,15118067,1577593,25213130,26596818,3283469,26903638,2775159,
   2309728,4949337,9163890,21279979,10978029,600312,6997715,12893604,2352229,
   209974,22465642,22318480,23486029,14755152,3393825,12341731,268458,20160933,
   10626230,8872330,23315221,319588984,608892352342636184023428358408017363129]
]

private def w10 : List (List ℕ) := [
[774,25067,108083,20353272,12016817,12624452,22666248,21222547,19044641,
   6568739,5591392,2862356,21023762,1384152,4991188,11020068,9935246,23430319,
   10597737,8949271,24330265,4773903,21760598,6768747,14095457,2350415,23504492,
   17436366,5623017,7848075,26593702,24228425,248489,26628595,8491084,22219275,
   11044054,1873333,462609,673450,403725,21431369,8178222,22186608,18241261,
   16157241,11131577,22814784,16419528,18604423,4410126,8560153,8937651,12882629,
   24249842,14310448,28233617372590614,1090196160541996404692023169809139836685],
[21208,17454,20658,20764071,707097,16064684,10720866,2926353,12063145,
   24568306,17576515,20685451,13852680,23134713,11641071,18492013,10882214,15021587,
   1646663,2581784,24303630,547140,26575041,2701584,19455078,10137844,23167592,
   22513956,4232748,3279213,17477061,12325905,5538933,20075020,11752524,14990884,
   13639425,15902775,21379795,21796274,20502223,4563334,26337894,21186241,18139459,
   25517742,19013675,8183573,22652426,15359270,4922895,24361378,24336768,15764099,
   19704103,847044820160548802970347,412839715144189923837487417814473229632],
[6208,7316,691498,18155767,592529,5689110,1715338,14880791,10041088,
   21087950,14803025,10739912,16524985,25211621,2461153,20224663,1194760,21153368,
   6328045,10006887,9493762,19334858,22578542,15131751,3424339,8822257,17969931,
   8074325,26885280,19054979,15930416,4695496,24622758,4511747,6923051,9135634,
   20152811,24949386,26265991,4901570,16069992,7130282,11712599,22289943,25736714,
   22745712,21705005,16469676,429579,1683477,26542596,5491189,26390738,17256073,
   17757805912863867016886298685529,496804684631093598857585020327384160790],
[1677,18145,385351,671440,20060673,10194530,10269220,3827055,18154069,
   20367924,18997316,11166197,2858708,2375858,6415787,8619317,22123245,8006670,
   11244621,26544534,10521288,18046601,2669145,3627149,3886378,16079543,174233,
   8839622,22033574,12772896,11571886,14853480,20190854,17605368,12302672,1260982,
   633935,6036039,19682384,155688,23252489,3447169,14163246,12104949,6312534,
   8989809,3325072,738919,5950859,24663859,26266007,1511823,4472615,12681992,
   9838127,21450508,8136271,13226803726,451252648826529187586269213391649538802],
[14009,4847,648246,413330,6674154,12109888,3884520,5257933,3466480,
   2399895,25445760,3590328,25727027,2588933,697033,8791641,16359465,26327382,
   13716998,12048140,8866507,12665607,22194210,19400234,7122664,11126575,25644258,
   1233719,23285104,14850605,14719284,16920905,17270158,4445908,21186826,4513155,
   3813911,5013746,14911241,6064400,12207845,772784,22221417,21018360,144916,
   19671267,15388390,5976753,23140839,5348111,4469782,19248448,1416739,14750041,
   9994347,5486060,363260074061576341,256007877049589277824769010581456110380],
[5772,1202,461974,514307,20623912,17474674,1512167,20068106,13976302,
   1671567,11048008,4564152,3593707,691945,22207694,6693529,13386451,11618873,
   24172330,6567953,25381361,13674889,21075313,14149061,4754184,9912810,24494129,
   5453063,278117,2349369,14287218,22301432,26612037,26989760,21744742,15076596,
   15292619,16983075,742957,333892,10027248,10117156,19545112,2737386,26448513,
   5965840,1128684,8130354,14265616,17409108,13345590,25539823,4721126,23418209,
   14470806,28382885784173042289290626,713981271362278932617545391519818667596],
[143,4394,24845,822903,704130,21533075,9909496,17942863,5785875,
   11108609,26596561,26880713,12288294,9682711,16358529,15063594,22268548,13318722,
   24689455,4807435,23708838,3901893,17863687,9149221,2629773,25585061,16470386,
   13243639,4674678,7692803,8463414,26488033,20448910,22554802,19096096,26816693,
   14246352,14959916,7755060,3545700,14263873,10880633,16933558,17075692,24161573,
   12848448,20993446,11981587,821430,24815812,16089288,8620597,10915170,16264749,
   25278498,1146950,14935575,812292475597,1038520598460444439252960884233422851745],
[21221,387,756999,316193,504581,19962513,16040205,2344374,20263104,
   1638914,9060806,11227224,14345346,25314471,25920755,11933137,4310311,10212626,
   23246185,12726025,19639349,15737654,12256774,11639225,728514,10705001,26810658,
   13251630,4703913,14943552,8000236,3812819,2694827,20417190,22195780,5263846,
   25665876,14786052,5332313,23538195,19359013,20054765,6435857,16433874,17572473,
   24392273,1722883,20693483,25214069,10651010,26627153,10625749,7776377,22431502,
   24338862,26716384,25986157207844458072,1011794662195345512083024182059431636207]
]

private def w11 : List (List ℕ) := [
[20832,25099,690417,117455,499792,6576515,25680960,20374928,12018279,
   1429038,13639120,26760823,23090306,19315735,4852267,13216392,23874185,26926516,
   26480645,18139540,3409482,15020278,8641835,18155119,3840329,1497228,18572872,
   3580438,8576469,7444244,7691472,24233547,2152649,9456740,12758818,15506473,
   7787557,20078344,16037081,11324872,13352966,1841305,1265295,13382798,17862295,
   22817255,14761542,6362836,16092676,18891950,11619501,12593877,2438712,4990130,
   9971893,213459378630372041090608815,872045284406053620290849112864872348869],
[24676,17783,312818,622726,696921,628417,21253678,3891598,6564873,
   18986475,13941843,19046020,13697473,1844874,9223280,8132345,14406981,26514833,
   20267822,13901382,2644409,6329871,26238740,19677473,4935754,12924370,18256167,
   12354830,24774313,2884230,10166818,2479670,14237941,4824136,22665573,12963945,
   17420772,12816432,4894999,7671040,8568152,3311769,23402514,513219,8096430,
   23775566,11680496,16791317,6665462,25664627,21502129,560876,6074446,20438060,
   14902601,19542225,1630563,11806162006720,1029801299383935735938439322544782325262],
[785,2265,302405,369113,581397,428744,2862668,21612338,16918944,
   2695649,2359748,24945703,22217989,22654344,5035309,16077876,19385552,17440897,
   17575943,23183137,16276073,12270836,24599341,1227992,11829397,16295256,2647055,
   3768984,9190064,16156245,6564402,15044141,6075085,11312486,20365484,7911766,
   12339649,21742028,14322951,25812071,7486869,16901395,3445093,11115905,19118263,
   6440581,211019,10596898,23235206,23071953,20077570,12901002,22095063,1151383,
   3805773,188722,839818261375536651602,426254014927129168419890999946668054928],
[23184,22695,85110,630233,41619,172184,6571448,4771168,16950831,
   25245810,25868823,23505209,10106478,26545634,18209253,14966086,24681601,3704993,
   16822278,7052982,17563987,24294020,450149,2343265,14732011,2502450,3820076,
   22204621,16061100,4601872,22092257,21765239,15475402,11667880,2119144,19242325,
   13358346,3955232,6897061,9477623,5706162,9463467,7939225,3426697,15402769,
   26318164,1719033,17367660,6930220,7996108,26496134,3679469,16025976,25510569,
   6874539,24383335167081090884977231413,795049249049594527062960766496793757102],
[568,24882,144654,113320,207280,613004,634030,13379875,20493804,
   13053512,10085952,15741222,21239992,25597495,17902863,14245538,14715626,5751594,
   23870177,6769152,9126183,7755255,18653796,14368558,1564788,18056611,13886071,
   662309,8966967,16372228,8532129,18550798,17575205,23308779,757269,20360195,
   21339634,22367300,6350513,832723,4302930,11639184,18192513,3190853,21201610,
   7888281,21419234,7963986,10006903,9912578,20105910,9177098,2821798,26369673,
   23379022,4576436,22071512,5989479,16819338,747171049195620049388993473342730361226],
[22828,3553,411353,72809,430375,565871,314513,82022,9229893,
   18951345,26237546,13389032,17482824,24587667,21206105,1823941,21701187,13908531,
   8442424,1500294,26335915,24329554,16178452,26459845,21177527,11750167,103864,
   11014793,504553,26673423,10235585,704071,5867658,24358457,17446464,8753606,
   23670794,12060052,25506247,6858872,4695510,21050834,7736469,18582880,6935298,
   16962675,23618599,17203375,11156245,5638830,150039,3716424,22064429,25309392,
   24446031,20296921,1523940,800498476759362,145807899430105147375201740320430775374],
[9554,12770,47889,449830,515723,102823,661762,12260817,770125,
   10657839,17902646,25337461,3510880,13690128,15117591,7691947,17405219,512536,
   25931271,17288842,8952530,6301807,396837,14323992,7128078,17502866,12790565,
   11849432,19290912,2247207,14770504,16564402,22504886,13799186,15408818,3818998,
   22360675,18242602,9444386,6883499,20255179,25314739,21810919,13247632,14922032,
   12714069,3183415,7093507,10920642,22550703,20994350,7660936,13928212,6343957,
   1453077,24715042,17864066235781676254889,50086662737888055106555159507959947280],
[611,13095,166956,87789,48304,393667,320849,19309002,25289875,
   4481383,4313457,25865382,2573714,12180963,22743250,8755737,16126392,10658279,
   24487344,22502506,4804792,4660641,4933986,16273830,10927782,10209556,681688,
   12781107,11539094,18882233,18488037,8509600,24381080,14194709,26842353,8717607,
   2380938,16862667,5841922,9854296,23413511,512087,12930478,2395695,12048825,
   26266927,23374478,23486918,24155609,17093671,9032816,565465,7978563,12650064,
   18563223,515835769580030469892978850085,651343057251350249143545226492613073188]
]

private def w12 : List (List ℕ) := [
[7180,14634,398767,180330,71221,804326,44057,706744,22132336,
   20178209,10935688,10071232,6702160,19335414,26500453,14209654,3610216,17384909,
   1849718,14232888,1528210,6022694,23483662,21569282,1196770,17075438,22219015,
   4653679,26858500,279799,3806706,13681766,25269540,12029681,7725380,10212519,
   14286923,13114809,23232937,724376,20252334,11947784,15782178,17279176,23286128,
   8020682,10051215,2724394,4629205,24318337,1158960,18962912,22860047,12653130,
   25935666,11244176,9994581,14896249,273376449,458684476227873140086678671870251353812],
[16435,1804,345845,445735,711186,825456,497325,351657,19075849,
   11820175,11673346,17287239,12674056,11319843,6773813,24525411,2625942,15814835,
   26256068,14471617,23301422,15059360,12681781,7740153,5613196,21584294,25756788,
   26335401,5464514,23282873,12080134,20064960,9635061,24611968,1220036,9036131,
   25898602,23703572,24642309,7726577,15270253,516517,17095144,21248683,1630730,
   21541345,3842629,5718218,7980335,24724760,21596495,21732362,13121081,22090009,
   17900587,3592338,13966594,13832599007076690,85474754649422037319765935358429251265],
[6852,17666,665644,550036,133327,810500,464486,22028,23324049,
   12224002,9180811,10117478,19209987,12173056,4817612,20334864,10619918,13949296,
   16115402,3859722,20001992,21484726,16333517,24749548,6086208,7113344,7785013,
   20756885,18276967,1480276,26813581,3677841,2334729,3883333,4785952,10804288,
   26319530,23857640,18156243,14092021,18320608,5815016,15959216,15323241,18033079,
   4238760,13386306,4442798,1617011,517773,25375029,3629096,17247974,7636471,
   19670187,6000007,798717911402412463265846,904380625085108638095882605518388628514],
[15010,9425,734738,613859,602407,273913,444041,277012,10663522,
   21587009,24220422,17980175,11190441,16443108,8432646,11746035,3583729,14934699,
   18649320,26432208,20482446,17993376,19358033,7867031,22056211,26319328,18310518,
   5890325,15769221,13369480,22588822,5623815,9581059,26527946,11080790,1856112,
   605719,24915017,3549652,19933228,4839470,13643937,17053272,11016877,15961110,
   13164631,20165761,535854,8575082,11776644,24395370,6069318,19159349,18953412,
   1881577,2706732519844017631817961102496,692538271347008093565868856181508202148],
[24821,15941,441041,315475,220270,504423,722120,269497,52366,
   20292643,11719474,4274741,24563336,174216,24502823,13934095,16915141,5657336,
   3969525,16290568,18212581,25181890,13864486,23319091,11305089,23415820,26780329,
   19648010,14987584,6673868,25563250,19616838,3684685,693319,24136324,22862349,
   18137152,14437544,25831683,12640727,16549399,9768440,13118905,12000406,2590380,
   6929699,19147815,10212674,14239458,19569281,3550230,11625679,10043398,13810326,
   6456874,9582208,15311385,8424012,3598017044,520792141545557274330670229432966783057],
[11318,25770,156294,515883,578144,176134,381090,365604,567937,
   74933,4791728,8595764,3609332,15477153,1460679,4622905,25737287,9221130,
   15458985,15024214,22665419,18110564,14394388,6871381,14110185,17583464,7620624,
   19084545,5723954,26758886,9999779,16339457,14016818,25680035,1157527,16289365,
   25209576,22745708,15996428,1697250,4285551,20222627,11099303,23365408,265432,
   17531250,179524,24812913,8096019,26459798,21442788,19674786,6688271,15215712,
   7646612,6776194,20493005,583887702346867081,428875006751007882325260741449640992947],
[15155,15606,732237,832993,375177,393490,793300,279696,659046,
   4677195,5509528,6759044,1850385,12080717,26582767,15894246,4702453,10695377,
   26394948,9778960,11244664,21417519,6577441,16323349,11183301,481315,9184673,
   12747092,26972169,2508536,18124354,15337048,7342401,26814087,2628004,18065859,
   804518,24517891,8892787,2569327,14729333,11810021,5821218,595669,21347936,
   3354284,5692500,448118,22856311,4926057,19399025,26778186,2745033,17523980,
   1121387,4822471,24884608479432317198449175,31060627155365746791839828569112185049],
[17419,21550,756160,560851,738745,382456,707350,822855,273546,
   498056,5889507,21772911,8858804,7864961,21602530,18159097,24257868,2633135,
   20143628,11637353,12261698,3192041,19941863,3364586,241976,23735906,9608914,
   8006446,18526296,12771122,20468993,11212551,4666712,21086542,5523494,1582149,
   24412481,16293217,15866636,4770000,21552237,13715814,15090742,4640545,13812361,
   17254838,23560616,21812562,8118389,8938500,15442726,2293937,5025172,4285621,
   22085747,25863664,10158465,18094382,417240375555,451606600939502701181515723385290251631]
]

private def w13 : List (List ℕ) := [
[20631,13398,502065,283408,754307,270065,382537,779829,36464,
   834625,5557996,6084743,21436434,1531917,19059768,8411685,5464321,23538181,
   14128503,24325167,22316174,17946315,1713971,3555975,18072366,2341286,6046803,
   3448398,545937,5255246,2378905,24452536,376423,21415123,2797705,15098976,
   21301989,19605217,26876205,11786508,11316293,25308822,15936068,10602696,3520015,
   12915222,3581956,9937696,22022922,19391085,15452240,6414581,19148401,12638708,
   17085195,20624654,16442572,12143090615806204627,51205485646307116872282549606396628682],
[17842,16057,837229,711425,796916,254500,44531,393497,795300,
   402949,17125792,26597955,20722167,17212999,13246546,25269904,3352976,6084811,
   24778914,23209332,7459918,1813896,9546228,17518369,22621421,10193962,24351794,
   800484,3646020,23089201,20193065,15929797,22395302,6570680,2590134,9452962,
   5020400,16864050,7653011,26684064,23181615,9484549,12099251,12812753,364963,
   6044266,6014294,1257543,19087828,11239597,19210383,22416997,2657547,2308856,
   18032328,19925132,920610901518551945833481932,625048071117025533935230968951533766700],
[8912,1543,648429,183782,626710,220740,835671,8600,156139,
   314478,232837,14960940,432724,5289774,23134949,6830705,21760200,16026775,
   18158002,17079884,15418498,23225557,822923,14696567,18112163,17162565,12728375,
   7834801,509226,16080226,10933251,21738593,18244919,15993270,6620851,23408646,
   17901325,8554731,15893072,9575814,19607626,2792723,24347248,7974452,21449065,
   3938358,16929261,1682089,21812716,17474346,16340097,18306817,13932203,8835704,
   25907378,8424074,11651894,25636645,26999284668871,344545923037652266494274683852166358500],
[3449,8375,221428,165016,208099,601729,298681,440391,645592,
   464119,595626,18172943,19300622,10204339,26493521,3168812,8892066,6708339,
   11978038,25220288,2304224,4766220,21695823,8949240,21390506,418449,22272588,
   23223821,5747040,11680354,17586570,21442051,26852770,1494376,2497591,22029815,
   5457940,25873197,7916591,20627524,18006498,532055,14918252,21497175,10226732,
   15519893,23334032,21280968,4474953,18210593,4433581,10785880,11589833,14784202,
   26424586,24760920,17611910,490030717791753102346,818542869837078467720012339904557205808],
[13953,646,180977,493721,790764,140867,56622,143085,704004,
   548917,478612,21325483,11193699,2569930,25511495,26656000,15027346,11245729,
   10068373,12078894,10766688,19585152,6397640,17382414,3647253,18070244,8444459,
   16375825,14222840,2707993,20595975,24301266,14787238,16827680,21469605,24741672,
   17899660,10890415,8171818,22086065,17012419,395475,3545897,1254827,20352162,
   11753986,14319842,17949870,8922356,6893752,7723511,25847523,1124044,25940054,
   18026968,9611412,8707899273698417245153879407,398439621772207855637919777430706732161],
[20200,17031,606695,20184,210393,170348,287030,39221,496049,
   121156,98553,470451,6884834,22024560,3770593,1813592,13648495,23281280,
   12230080,9951698,26745281,18623598,7097684,5558713,1708786,8953165,6300819,
   24785418,14967895,10527822,16565896,17515877,7606309,26561013,18137527,3379784,
   5580401,20176172,5267112,25407557,13402659,13677253,15081668,2804436,5347893,
   22668888,21447416,12362868,3473997,4753752,7788905,8917057,8729163,22503814,
   11001237,19556069,23760386,4604982,1428655,25657421,16588403226984059229443923337267431496],
[7353,22853,465223,700970,239024,610838,572035,530793,484853,
   601271,279686,283946,86264,9004139,5886306,14095123,4742194,26554388,
   24215787,14358546,2938994,7967089,23379361,22073785,5909261,10494093,20751488,
   16306483,2380519,13189401,13849056,16518423,3194446,14405131,23736622,3458726,
   3838698,17261093,5452259,25928709,3672467,1318378,22381656,7079154,9113836,
   2721175,15927083,469529,22788496,12756004,23085835,5293781,18259634,22649376,
   20199505,20656494,24316057,23562552,144485202534575,137827792638141353397176353214628516620],
[3702,14401,300377,583114,307888,366230,215544,706823,308275,
   401188,276692,209005,20341461,19194179,2632276,2856043,17228420,13163754,
   2310387,6081080,1255500,13239542,17253579,19682796,25691267,19629611,12861152,
   4481262,10641421,25630391,2118991,2396581,7456384,20686016,22461993,26917485,
   26622607,17424470,22089739,5821640,26854839,7066403,8739033,4959282,18897154,
   9159136,16026629,15866035,24237098,16467083,17182324,9818209,564654,7494091,
   1219894,26583478,15286531,940984817795132402313,626572252430495742617025449574964658505]
]

private def w14 : List (List ℕ) := [
[7181,21028,283254,543960,605809,91346,600448,483622,209067,
   100103,146786,799429,19338859,15817249,14212499,10540628,26611221,774566,
   19184740,24437912,2146903,1507821,16504144,2315813,12100044,8492464,20209988,
   22492965,8102380,6558442,21447008,12666676,15916408,15033395,23768711,3574547,
   14367979,11055687,25826326,17439433,18918870,1773797,8803833,2647145,8405162,
   19701432,1313385,6407620,18972813,2121844,24645670,12258761,18133031,24956237,
   2785578,8627349,641929108397975384165364915655,73905955277956124383381052730615437812],
[20162,7744,12052,8959510,25269841,3978377,806019,8112276,6312048,
   17473986,10575029,6403257,8176266,13849391,12817881,23909792,705840,4961894,
   6477934,25511974,7418315,13291306,11812364,16397641,8606850,15455472,1221389,
   12594391,25701671,18309859,12721638,20332256,11654722,5561986,9062602,23109775,
   23667303,19248217,20693134,11711247,1364144,18322436,15811986,1885908,22381656,
   1680399,13318825,12175097,16372170,9870617,22057302,25308705,11248003,19192238,
   17836071,6052049,20040202,3269756936,866728521624316507915099177596544980305],
[13575,20772,7553,6569665,23873987,1645331,1197524,13238825,15033638,
   2907233,20107479,11995381,11284168,26576407,14920853,20186927,13162648,3391245,
   16277553,19275938,11076369,17390868,9439502,20486466,26479981,472661,4207303,
   10802800,9519315,25644675,11801329,19016299,16406697,7870176,16503026,16928558,
   13077226,13775650,18011656,6474370,6065839,23767289,22856952,23155968,24352077,
   1480087,23596051,15766538,20319789,16164363,14371616,22067334,3465866,6393932,
   6786219,21341777,410344671207974400,232255436231991817616272900991260674328],
[7215,4743,9837,4992070,11755633,451702,19123575,13255022,13383769,
   12689461,8752376,9093169,7358793,2611973,23903342,22139313,5752556,22632516,
   7429301,14353720,16427558,19309033,11771980,24262893,15511185,768335,17617610,
   12780868,10886886,5523975,11289849,14014593,25767059,14864717,20026882,14139587,
   25845056,8607914,5848201,18961857,11846053,13098240,26990337,12228896,18458729,
   3678817,4471363,15217254,26925605,14320164,20748304,18436098,21487681,20588320,
   24762761,6778962608278738746520134,664169351951186941093434314508144219179],
[3456,6499,13574,739411,15483050,24526599,7871267,12672455,22059402,
   11126467,21468466,12042350,9638353,5714290,5934123,23602316,16501293,2382887,
   24282521,26487281,15861287,2241912,3656881,3408973,22511958,16782029,17832631,
   17447180,1393385,6062530,20026603,384773,656819,9055026,14729833,18196168,
   21355281,23308367,14115992,25759860,22336224,2626169,14452489,22384883,11280914,
   23903429,9937575,2392838,4875496,15216437,18239204,3909842,19565196,12888501,
   25795125,18897102,23737346,262169790029,1037023344964482118690372646334824473891],
[22242,3608,6149,381202,1190480,25397623,22587073,20135940,12356291,
   11193432,22860376,10991049,13883925,13937686,23544872,9214693,9194993,6669962,
   1696898,2541775,21116268,7650449,11787589,17412215,6081013,1364408,5481193,
   16108983,11320359,1877515,8803567,13816582,6447606,25531040,18220786,20109955,
   6554179,779789,7931539,15730900,9449926,1168750,26795143,15216802,20188586,
   637265,7742548,23468722,10903728,1483205,23396825,16261443,12717081,2701425,
   15454727,10077892,25031610474168393870,683640137141375727130323884101572466244],
[6435,25221,18857,120339,4511757,22367021,15787210,5525657,2477607,
   16483449,19277583,531914,15092747,16015372,22414711,3672754,8168170,25760103,
   6964594,13307545,21744682,2441356,17288907,14206979,22496011,8079016,5616169,
   18320744,14854248,17555660,8922771,11049656,20078986,18654821,24566105,18924322,
   13698772,15981867,6458134,4196655,25627885,5261057,2234740,4233717,10750445,
   15125737,23335385,768039,18586017,20993646,5353746,5938828,19405270,19994649,
   24303747,10182161508445208087512142,1046362115715616305620052135312477469219],
[342,24718,25013,723379,52888,23285835,12338501,19932401,1336052,
   25571042,6661777,16995424,23202051,10798547,21798344,6329455,10145554,24555182,
   172373,23106216,6472787,9542433,22555874,151025,6080716,10934868,16030444,
   10230041,510713,23892081,11656723,10970723,7874703,25907367,20100908,13278961,
   8006912,3393720,4555884,13189838,3672525,17447081,16943149,75188,10727735,
   12860490,3623481,8073736,22779382,11993839,16388833,2698252,14731270,19203620,
   14148934,17579681,4629097,20085072204013,242312182123408134334380859614885973589]
]

private def w15 : List (List ℕ) := [
[24041,3310,5830,458948,285936,26435189,6064397,11584130,22257711,
   8797622,12967606,12237398,10997763,13764370,11068677,2627986,9783950,9603681,
   13415760,18579982,19443142,26807937,411274,5849396,8742372,18014633,13221655,
   276514,23385300,19161751,6668785,1794342,7788298,7897679,7726185,15750531,
   2856625,5299660,11713216,11242914,18631875,1474723,2392846,8004197,17877352,
   23897226,20473060,6785418,16897175,26219155,20272653,21795595,10066988,19022535,
   11967235,20646019,286020533001072990348,808464239886520001053979090422109351057],
[21991,7429,16171,559636,427459,6565522,11945269,10969282,22577762,
   7967064,9880854,288210,15244294,2906361,1809740,18562243,25845333,5811349,
   7130518,19960401,3334625,15219831,8992496,25545188,9611289,17114898,2471382,
   9044641,7743085,3940500,4593457,26815169,3386998,6633264,7409857,13422674,
   9486511,24818180,16507508,15326272,20252207,22222478,19171783,13252120,8737059,
   3511308,301487,26918916,383779,9900144,12081175,12662039,11244981,5977857,
   20132296,5827276917008996114051935527,654340655943200543933838528638003433506],
[24738,21896,9838,16884,733363,770436,26685783,4882851,24777414,
   1327557,10788356,3454533,18997785,24228489,11054777,14766500,16458829,23354853,
   22250928,8596047,19238096,8529681,6293784,18342612,16953140,22490595,10150497,
   15884746,21182472,25582603,14097783,20251426,4393369,20593207,18276405,14262630,
   23086210,13897270,3892417,25169223,1711660,19355989,11295792,26251848,7407154,
   21158994,1648431,8173239,7471702,20132144,310515,20035627,15734579,16422438,
   19274918,14001322,23445589,10755188,20327505,901613512362179075276209838236080155795],
[12900,15636,15574,167641,72499,544178,23120622,16141111,11033964,
   11689601,26707559,26522658,19554414,200164,5554984,7422127,23715505,6661907,
   6051118,23349360,18470603,7657813,8428268,12237416,13279472,21173321,3445408,
   13645955,15485497,3728106,18963691,22450386,16998436,7930597,25603094,25315616,
   2602520,77290,22559769,18122254,8545688,1166833,2383286,15014312,3985964,
   7780724,14195754,9770575,12822676,11279810,26259627,14894241,8736099,23217228,
   279173,23743495,21058733,128859085875767,302584190301257854494043497457634817092],
[11367,10349,12654,517843,466005,631844,23577364,16962862,18325750,
   20405923,26424874,17969733,3807777,18056872,19676313,20368113,13896896,6422597,
   5899545,4907306,2672792,12606648,1511498,7513580,6937994,2769633,26796035,
   17833461,22367600,23335430,13245878,10990742,19182090,16107782,13947361,23367922,
   2875833,7886869,15016013,1846704,8766912,17373561,20095385,20589288,20988017,
   11713641,15521477,7086530,15489396,2481353,3735863,19961159,14889046,26984001,
   19928172,24565332,407437951850260828825,940369195761683687265423407832937911489],
[4872,707,6637,786519,87246,419088,22492197,22275091,5525035,
   8431214,12343559,25600005,5911641,25517289,15780520,18518616,16295648,19615848,
   26980628,14007594,148071,20578498,14192992,18004313,9638508,18223138,5319139,
   17245848,11650647,5027882,8735255,23477866,1778764,6871715,23445721,550249,
   10137232,5742003,13244586,12790318,14390564,24251087,21215332,21574314,11616012,
   15042103,17491047,23303750,24765475,16318932,25386037,8128002,10593712,19356259,
   19108557,480034281297482724203870978599,643959145324538013709402162645961331445],
[3872,9973,2341,431687,827574,77581,563503,24652857,25759191,
   6896131,7424719,22284417,26295893,5768505,8838350,26367431,7923272,10082318,
   2802167,10179596,5252513,15117697,17967752,8101939,16080504,20756608,15472179,
   21138471,6312077,11054579,11320974,23174314,24236113,11785827,7026250,10543760,
   3588872,17844597,9016516,19539084,17513001,24131122,4800760,10588652,26889296,
   6554380,20338827,21170635,5736171,18567916,22456632,11294754,6341752,23435752,
   7739050,3447823,13277704,26609675,651833860,243424859181497459654724279440072412558],
[22282,13458,9400,657462,482646,419247,745704,6984073,1445493,
   20499116,12862966,12083415,2609323,19665135,17225856,759285,1820793,5584230,
   21093929,8461729,1514291,9503531,23594530,3460165,10637676,7938580,18301541,
   24748240,25241711,15270277,21172594,4499471,22124872,14750456,23695881,10206247,
   23249401,8170080,6064658,25443520,368782,12255891,17938848,6335116,25795985,
   13061560,15361768,11585863,1369349,11646616,22398391,22092327,22505014,16880181,
   26751058,22452809,3399297,9013153667423939,1024847049887718830896304168436066083969]
]

private def w16 : List (List ℕ) := [
[8946,21203,7811,209034,366633,444631,824362,4274413,1681999,
   1464772,17499780,18428244,6956448,11687217,10764077,9981125,26287601,19404888,
   26971154,6755951,10241103,9838122,20622348,25175750,3490223,24909166,13059352,
   19127371,10556943,26913232,23572653,25891393,5735153,671495,12950577,8464172,
   22794819,20484203,15487058,17441216,14439811,690788,5366837,14292200,17042466,
   26938990,18554477,4965030,5527872,7115043,12276976,20688153,78888,16431147,
   19601129,13347600,445103412138725504454100,1090468906380868950430843129643117647175],
[1325,3335,1656,841446,767139,376480,367304,25657878,3363917,
   17028274,10017199,14234084,4794886,8159542,12214403,4755211,13426243,11291095,
   26254794,3794390,26716818,18950310,4447753,12236108,14291392,24631915,15118114,
   23119653,16354056,22743178,7512523,13879577,10784230,21236110,5707800,21530828,
   18101862,6017728,12062518,17407285,249891,12631127,9654770,25581719,20268809,
   8408620,7407288,20989289,18915648,18268647,22582892,15324289,24384001,9613838,
   17438050,23667065860974208411559209861873,57933467196306732090556529420273148326],
[18221,21830,12034,514252,663702,401139,483939,510187,11716867,
   1195336,22848719,19700363,17569929,1415734,25462568,4754478,9604519,12603641,
   4742733,205202,26301667,310533,1573207,4592962,21567945,2529012,24140296,
   12159479,9082471,20399477,4895097,11796941,26948816,2690760,138744,1675857,
   16885074,13155753,14423280,11129249,10204179,26392928,17827877,21810371,14758538,
   16255685,25770695,7825137,6366785,10717360,22760718,18514419,13387393,21453935,
   25300641,17457867,23486218,11052717,24840876565,362992425830794071475209598270418928237],
[12517,26349,19719,823765,648751,99824,625065,280804,4694178,
   16798898,21070001,4858051,13675248,15249012,6644279,12596911,19259394,8426818,
   13117990,8132067,7020994,15063335,23695937,24481097,18132641,287991,18891926,
   9166892,12669682,4522352,6807819,1435012,13061897,21760521,8045153,23191769,
   10267237,19565841,19694793,2793895,25866902,6759533,7690929,13319754,1521236,
   4491755,16553418,23645392,24167202,154790,4640422,24752238,250345,18998744,
   11945396,21149456,728590,382822931378638581,282835569688591496417959528658372843986],
[5810,17810,17642,233129,373430,37388,492834,533045,3554312,
   12084613,4564407,20461030,16536099,20340015,21276729,8815791,19597574,5347783,
   4706375,666702,23404781,3737328,2320096,8162956,18621089,16567307,1769606,
   4594100,7965848,22504007,15241635,23287564,14853729,13818635,21248304,16255605,
   25938410,3933718,22044834,14190741,25695878,301578,10636569,15279833,24208739,
   26913161,6062630,23584372,3488097,24580401,12659104,24464007,14468466,5880458,
   12179735,7709248,26862301572314595321448878,578637824130007361181194369438885875000],
[20113,20682,24037,268740,504266,361929,754915,510485,87745,
   14755155,24478393,4508071,20716707,6722129,23201327,7636310,8478233,5016341,
   7603630,3527462,20644247,240197,23516451,6809024,11714577,6344498,26785558,
   22268293,15831251,13312337,25694551,13120868,14403690,17903112,4204706,10270192,
   3166385,13370883,15879563,21019728,7424720,8093780,5452577,26234277,21740306,
   12824181,9047493,19152160,1168716,516200,24316521,21447000,25439433,15377137,
   19569358,23650452,10105932,8171185,830648788683,553964229107776421673890244121751268131],
[7885,1545,13870,657796,746700,679239,166439,22888,139757,
   5978913,12826792,10237105,7724457,18240744,22452374,16069218,10968274,2352402,
   20033990,24222732,12200368,22559360,17975978,19063919,23647433,15310564,26648681,
   16854713,25658786,11587107,3886436,16500485,10589560,17382072,23281288,1160790,
   16803415,2937352,22153961,15983328,66886,9785131,22297363,25365153,19549484,
   14721219,19183619,23569588,6971403,5879148,25897476,4697632,26628132,16991815,
   16367797,2392234,24163080,19016153806139344515,898249647554736899567269278090165000375],
[11469,1383,22985,48332,467052,630575,737573,643409,89774,
   26329363,8787681,14915127,25833122,11813944,7756104,10000449,1575251,1728259,
   3368467,9110861,4864512,6839401,26814176,17577508,9086368,19938724,4798903,
   16386632,7060821,1183289,17379124,3483445,5888096,4653612,6338260,22041142,
   13748711,20684491,351593,13219413,4707879,11307184,21376007,16453987,14731461,
   8529378,19456492,17904815,13392695,19128997,11096376,19665110,10970373,22251888,
   12668672,6035915,180864392471807256186732778,1032459700660403693423789258585802255918]
]

private def w17 : List (List ℕ) := [
[10257,19490,12889,726064,98768,106102,366055,535247,416811,
   311567,3328045,7930532,5998965,15418474,26920110,9880238,6808845,17542757,
   4268742,10620692,11305453,8170806,793107,19433899,2575768,19345699,25744173,
   17969273,7864709,7802069,9591814,14296886,7351959,24386993,25210953,16850324,
   4196520,14099205,11817592,1362457,16298199,5592564,11277107,15779010,10522281,
   8994421,13322325,20041969,18089419,5557465,25668727,745705,21186976,23211201,
   10768114,4872865,2448852,14407236,4924591258384,1049325731649550454863427343200328844946],
[22818,20855,4779,280933,763521,343702,335328,241845,310896,
   592297,20363781,4402953,17452077,3707513,21076241,6858882,8181771,14886977,
   644547,2674425,15863398,20255976,22798537,13050987,16091159,23597795,10530312,
   24696624,3660199,21191111,22814223,15468243,8806745,22132304,25179496,24723244,
   22471873,5998991,233748,7427457,25273014,17831512,19444918,10927184,18004118,
   10257959,15991320,15010978,19031508,25826611,22610314,1334469,21318020,26223985,
   13154675,1163657,6882445,16978106203729320326,818404361885634889387502272746933564034],
[24996,180,5642,706848,779856,482424,442867,737384,583304,
   308484,21169613,9518667,21711170,15294225,25582184,14987467,15837572,22274262,
   18990324,24349844,24752134,22499938,18207919,23380421,5802729,11932943,1202959,
   19973446,5686466,26686191,24396389,8802617,2641976,18522436,13406561,7638671,
   24167179,17478905,10930567,13708544,26912288,20224696,20283737,14914112,1399277,
   11177359,2928321,18221330,19049574,6555300,20044228,26385926,804899,3615469,
   4201840,630466,21848059945575707895612325559,403023820118863822999870678391677161249],
[22577,25893,11522,594456,336108,638991,787751,557461,471145,
   592649,315178,8442883,4838825,12139105,18307314,13697185,13121313,3510821,
   5487371,13329029,23335723,3691599,16384597,5883189,18329108,26824983,7082704,
   20274317,2328054,2857777,14812811,25445613,23760672,11225825,8398937,7032579,
   19306799,20045236,209267,17027202,25577655,22817323,14719248,1165648,4603648,
   17609015,13797578,8106067,7353621,15451245,21373559,3487828,5727718,5742390,
   23174505,22227982,11155717,22161911,14194831,9980116,659536637139185171366556680040603518536],
[4672,4537,1745,495923,76967,416883,334574,840009,561359,
   79218,42095,8470039,18995206,24126241,9053575,24787577,2835063,6366996,
   22286795,8572107,19045134,20295953,8814704,8900961,18037145,12706470,13100356,
   14962434,11658968,6572848,353003,23480843,5982991,19530999,11097260,3573351,
   12588568,17840565,7684152,23567914,2151537,712111,7118467,10567829,10018999,
   23712166,23334036,4285895,16319658,24458833,22496642,4581043,21145264,9950443,
   71220,14847297,20358368,17095079,26852539390409,202388717175242104113662408704044609015],
[9453,12334,18127,210176,483986,3621,106830,383148,827776,
   278102,727394,15374454,5706137,22623993,792205,17456277,23731309,7056527,
   15773354,24694242,9974946,16527149,9185456,23464400,12914249,4862562,20726496,
   9486703,2669172,3316531,26281641,1186307,24709550,23323795,11550516,18613484,
   76533,6899128,25239756,26791952,9460522,13080183,21023946,17123332,1380933,
   15049353,9623076,2350581,14264085,12696816,17836264,22130279,11231373,3464452,
   19242152,1646022,23119209,27293637929779130389761,450958779669110404118193960896704878897],
[11686,9263,1411,794997,840004,187872,810370,629144,538953,
   110329,524887,24823107,15933588,2395686,8459570,21281537,21566670,26845194,
   14959360,4607200,1578797,5940659,22022703,13067786,4962477,22428854,3288296,
   11613772,13247209,16013650,22552036,18599416,11124837,14139476,18993721,9087212,
   3596655,13309969,662038,17981633,14724679,23530221,5921580,105257,26728674,
   19957897,18273739,20648459,15320786,3891847,24323424,18128562,1643125,5473624,
   8160529,2720170,106894495585676434081126359861,696548393969886743632402349135910966541],
[12953,19076,8773,539175,502541,107920,215435,197816,433544,
   394499,725536,443147,10893687,23232723,15764023,17616427,17294405,22488431,
   14243033,8860842,15945746,3289877,16145543,23279765,8533200,20702896,25798695,
   23594450,9644837,2725224,4999904,2443017,8033664,1367811,21286294,14200919,
   23156015,15349049,23167448,26794034,14328051,7449291,21335784,5721103,3965010,
   3803345,24788533,10166282,20209675,1808657,1747083,19169802,22406291,25247329,
   5491252,4689062,9585383,3573998,14762634,679270817,17705345304502823585645131019372829077]
]

private def w18 : List (List ℕ) := [
[233,9977,23906,157174,153144,461975,565935,416344,273874,
   211281,178731,207234,24130674,20335108,3878583,10559977,10038485,2692303,
   15324212,2563505,25407796,24655473,25705153,21368480,20458880,13114053,3474224,
   10226275,5807232,6700259,7130152,13849079,5324842,6432448,14378168,7627892,
   1512066,20583671,16360824,23343850,19694703,20163685,532142,17086090,15900813,
   5680183,2241209,13897273,23324120,17844268,17280008,22631160,17862994,1361039,
   792866,22761989,9056042,15116904,22168613487564120,401958600819406286514289418683635014693],
[19875,12466,7447,113321,482678,375096,230916,842066,793711,
   69959,118976,213484,16077604,2767888,15090372,23707992,9193696,11245937,
   8852847,23732809,13702785,20677845,3514424,23628384,21537298,8463859,26981638,
   23284904,3430085,12691531,88458,1524740,3975606,18657975,7095970,3749680,
   15501894,11786016,18243058,14193024,25834672,5443889,13993368,806222,7770734,
   15795750,26857864,19645070,6033781,9617089,24208036,5266727,9983563,8005011,
   26265609,14124373,22136047,242556518583443460771114,565175089891602747053616546063731707248],
[15046,5808,24013,662201,431577,12333,577217,353810,702466,
   86342,580166,721058,9015895,22577769,13281794,7947696,8598053,13066546,
   7487093,21511884,19354085,17179767,14322922,843300,12002855,8100662,25339204,
   15941761,1817838,2596961,11817145,18190767,8140425,6610689,23252329,22172431,
   18947464,2253864,24498282,320744,26491491,23451364,8736401,10990338,20123170,
   23876877,10538518,5472769,12717066,12949527,12083405,19664043,15207778,376404,
   18899577,1641897,3074100158832517624742930753719,229447139626207994399387795817103472774],
[464,22921,18765,465188,663621,430727,791330,121401,499915,
   77939,83376,401555,643851,26237077,16420425,10497614,16335968,1267301,
   219917,9784517,12793102,23529255,23256577,20503830,10590690,1745932,26521011,
   16452184,20724023,5776999,26678671,7488096,22045224,18122383,658482,3678253,
   25710807,9181728,15871722,19631461,15786147,9224906,7419543,17866506,21801105,
   4274913,6425890,3616007,7874770,26812589,18209356,22591724,24947776,21714345,
   1686698,4612786,14387854,15968944,21388971,12068251024,113590909583628200150443454847575732577],
[24236,13515,25299,498827,362664,764014,437012,302790,309331,
   631566,698066,738094,657943,378629,19014017,5911331,7784725,7388480,
   25314359,20263015,25272641,20316949,26429540,14468322,1868470,4710832,26456138,
   20137399,4196854,20035056,24423943,24500783,24294434,25368044,10659602,14100627,
   20979954,2826677,10797511,26987042,18102627,7515956,22231691,12748438,10271840,
   5947410,12728363,5780014,9047255,16357170,24269137,22140942,25711211,8425762,
   4411893,9929329,6703393,17111122,585679665317192801,313134941796322039852874322110654615640],
[18501,24321,12488,299507,317650,526613,53605,410738,543849,
   794663,238980,504145,598481,26630473,23175793,612711,14453522,3520142,
   24237779,11744559,21384665,2441423,5947152,532275,12292297,150161,8887882,
   16261537,6858496,1390102,10951941,16076020,1518739,26416136,22818178,6022825,
   18633323,17901301,13731616,15913046,7047800,19582145,12357685,1358257,4300529,
   15731058,15378661,22272420,14832344,17138071,13873336,6395298,24588384,4479786,
   15843929,20993463,10500628,29140220883994874478725164,434216860139774572219449484706560628888],
[6425,15052,15417,13093,1791117,15521298,14112335,25907747,7785104,
   13802776,21316206,10215584,6362851,17607830,4214513,26348724,9558192,5527569,
   18198774,756397,19090818,24959597,10169525,7974473,10997005,5705321,19222151,
   497240,19609091,7406799,26773162,10879671,2600585,19976977,1596818,16049784,
   14957961,25692587,8425266,8172856,8507466,22579558,2562195,4850023,21744168,
   10591790,8454608,22131215,1195755,2237496,23279146,13374182,5290218,13295825,
   11997461,11796681,1809418,22508866840716,145724635233281455002033929765230547467],
[4917,307,8245,7574,6393901,773290,1693442,5652008,3841838,
   3956172,6327606,17442150,9019107,8392276,15735188,11185393,23669261,16089542,
   22022479,13637294,25677165,22758156,536945,15216360,6639737,10034669,5474450,
   17044003,4851488,24613158,22623415,26645270,5735990,9124088,5464387,18600745,
   26981483,20645250,19243823,2861678,11323592,22327842,26616226,4579982,1238551,
   5774993,18468934,18309138,12933235,18272469,17424546,1380882,7651816,19637304,
   4926503,5540430,814381430370202892591,396677852048890693203711759988149577272]
]

private def w19 : List (List ℕ) := [
[21863,1265,6163,9816,12631460,26295012,26395856,21584281,26731144,
   5771014,5286627,12083473,21106338,1114841,22749322,25804949,10800301,3737226,
   11808982,6969890,24905158,9440449,16040371,11552353,3771147,6892623,6441480,
   21519918,1751350,5555887,615972,11212236,10771897,12701938,22657161,5488722,
   17172750,7602659,26989993,11961454,24535474,7983468,7809792,26909091,5947712,
   8901165,24627457,11852868,5911146,26580711,20677142,18619727,23528077,9846118,
   23215330,11278468795829220800656847010,788757938128710198364457198266661213966],
[11474,14609,23787,23008,377903,8758773,9541414,5754966,4999500,
   22816146,26974474,12081197,20030033,21117505,20976328,12230446,1520743,1671845,
   2904359,22157369,2106694,17989954,21808429,15977796,2272011,3716302,2366985,
   13322542,17540262,24518801,6696643,16926803,18330229,8914067,25290035,26819917,
   17112608,4446859,14928310,24765824,24379973,15837239,23760618,17277365,20602638,
   1131139,21430629,24186994,2514969,14161519,13719268,15945144,18634964,5718824,
   7736333,11577049,6859221,13132020,13272837,671438839391684270793214781115952717250],
[5870,8742,20553,9998,746993,25928047,25766101,12238964,7900489,
   15969061,1278022,5296881,26452608,1544400,24360533,19015464,6306476,20289105,
   2440814,13311156,23692968,15063137,15228007,14778900,698408,25222571,12598931,
   8860451,6402102,12288610,10201644,8729107,3316152,1132292,14209794,15132262,
   9659947,17610888,5691477,16156240,25514567,14291488,7873715,3778123,22840679,
   8479885,2330735,4732243,5777432,3751221,19283705,24187602,367382,22586372,
   5980524,15421650,5575042,298713144221080,955994192144330638189455008834616608202],
[8737,9913,9297,25127,712115,14426454,12636875,1286553,5312752,
   5803597,5522039,20105890,5577131,3674473,20230388,7459616,3203533,3427563,
   18459061,4208172,2903855,23584112,18940683,3904047,9917592,23758316,5650648,
   24532297,14291280,18205846,16358104,23682702,18882702,8063253,1575365,6666809,
   19173863,17548498,22380931,26293746,1515242,19009290,13908295,21371368,6333666,
   3768810,10163856,24132120,8589099,12931426,16794969,6297399,21562502,16384677,
   22550831,9144025,30034948418452832520237,1037482370074899494586061739702078379221],
[17091,1259,6477,111,449319,24618370,7487544,19074731,20235384,
   21061810,16848262,8506597,21079488,24139176,25366834,23285128,14736967,12261004,
   14894117,612107,23577154,2254314,8413333,7358024,20460281,9493261,4968081,
   2460725,25516271,25703921,23739763,11308467,10211590,17054868,9803810,4661299,
   8533745,10749956,19710413,403625,2319405,17108139,24913413,22217521,26877483,
   17538389,13278518,11981143,18920206,5880512,15336579,5736913,9783705,22660430,
   26685941,859791179047558984300864347255,639774707742589425482926286951155392787],
[10350,23000,20888,19649,89328,332281,25242255,18206232,15049282,
   19402432,6686999,8162306,4639494,22186614,18003250,13285546,6952320,22143274,
   824952,15096295,5540035,15819978,1328334,19202663,22613747,24950936,14439694,
   24809998,11032808,16285862,1409772,19351190,20341796,1707446,18067020,8793753,
   22549862,21267524,25212104,7020722,15915826,21440055,2752651,3522225,11068929,
   20185773,17272107,17979469,5482209,14014777,16155148,20258185,13983988,4511095,
   8507024,7479777,9985504,1762929,628530276,663866617820363169124341605639597244617],
[18801,3472,21295,26221,561455,201956,21700136,4917497,23398403,
   14975585,8112916,25300206,10245207,10799205,5931410,1807913,23384524,11146596,
   7940577,24695919,4721292,13837923,16275062,1229561,14763814,9981058,6382967,
   15260240,25382253,6317738,12649809,9123296,17022310,9000375,24784324,8936108,
   1482064,18266291,18881926,19020993,13361163,434228,15295763,15502679,3195918,
   8606264,5541240,20419847,20582156,11842024,8533570,8039480,11605814,5679126,
   26531082,22065486,2744845,7556382006444771,400952371535958950723785075775217910119],
[26069,11040,12873,9304,768051,428662,23244524,10641774,13281492,
   3317184,2608677,4575415,14985748,20256519,16977394,4427212,8959443,318502,
   8399940,19008555,10103491,12026499,19710402,25940672,24949069,11804134,17581442,
   8427020,20471008,2155124,26424854,2440886,8865442,12059377,20123660,26400036,
   8717461,20087225,24729859,7880500,24384966,19047864,6874156,21250157,13391275,
   13785383,17899073,19357809,22275371,21468376,22137175,14140563,15997633,21583364,
   23634983,10071759,317640487254769832014328,189695788418492805172871369079439690479]
]

private def w20 : List (List ℕ) := [
[8746,20869,15699,26097,375225,209037,14159616,15917378,26921600,
   19097312,5933699,8075545,22270319,19016782,15240874,14001546,9656985,16780069,
   2712720,20481112,1334507,22059629,1199491,4542671,14291030,18536800,18589170,
   22820144,11321975,19596901,4499552,23247155,4448998,24774221,21267699,14136003,
   13044872,14688756,13355129,17542535,19119640,5812231,17978754,17144590,13680401,
   205590,2308791,17450216,10183717,3904585,7818499,3515059,10224967,9119749,
   5456459,19907662743212799867968061968855,697538679619880135461733479971874200726],
[552,313,22040,22884,483440,272565,234857,21285030,25431857,
   3332686,8784496,8839787,24947281,6444146,15350820,8080849,23409005,5871949,
   16430392,21519545,1791208,15750966,7364652,9909442,15905323,9555383,14204000,
   8139279,15056951,19966441,19529871,25347154,25365642,13050464,26719819,23070889,
   11019415,8478324,21318791,22067211,11622662,16494728,11774647,10492590,11065545,
   24729140,26610930,21423147,2756344,13730896,13670882,21708952,9853041,1294341,
   26854530,6757996,8100377,19142273,22631191116,979080486305615574347771743898300881704],
[7340,3604,20840,14065,186073,213003,104879,23409124,12011277,
   6570404,14945418,20026577,8038568,1495529,19608696,15765175,2385107,22549965,
   20684372,10536073,17078771,17129650,8882404,21119222,25679664,1739045,11656369,
   24482574,25827337,25577090,5029410,22643398,13230763,12367123,4964705,10488627,
   9548375,21137868,22322628,18931985,21455895,18555225,26454665,7706328,10169842,
   26806785,12635296,14797161,24316313,11083779,1704406,18169056,6896140,3389046,
   13285416,16452000,10683479,842334116001666072,73467836674896599146839609534730856071],
[8577,9889,3819,7244,535310,702163,778854,3768648,14977625,
   19142801,8773809,22481238,20468017,5759648,22552057,14794123,1288879,15991376,
   2254464,121240,23894571,4562227,826519,5879056,18592935,14100792,15076545,
   11260402,15949962,4208918,19123684,7012652,6602155,26381649,2740407,6905893,
   10258006,19267811,9553605,11540914,26975874,17608358,13351124,22423601,22308263,
   5856555,14295105,4506305,24754735,1718416,21351812,17914644,10652173,2809112,
   25736323,12062114,25027380653066691556708138,954603966465876251441152288645594202887],
[5362,18066,3245,25927,229506,462604,140953,839430,3475076,
   8539791,6838698,12944695,807379,22170137,1119605,4928077,11548343,13425728,
   4233521,4658799,3385009,26717793,8741587,18071840,15411874,13994575,15846087,
   11811601,12657317,14922379,16793122,25711853,6414088,21189637,12930785,16061996,
   15129766,9871763,21220546,23651621,6075937,2434550,7060525,5791368,12681412,
   15220498,15507573,11013422,18033896,23179017,24371890,21699136,13126729,25308737,
   26238230,3817729,20351477,10500849,554406031041,539251530247037046763114838510977947110],
[1227,14081,2772,20707,6549,80932,237942,16433,1728803,
   19151043,1232264,25411971,7394857,17292435,22751731,2279763,13703907,3319957,
   22451577,15850036,21185640,5019079,17083946,20223654,23545929,26415816,7917285,
   251332,7789363,13965817,26468110,22623586,12731969,10136335,15094509,16876021,
   19114736,330540,17606285,8602058,17514040,12648728,5982352,11145708,18111501,
   19095904,20996819,17908087,18665836,8887652,478265,22394967,9442711,13833491,
   24716737,12888118,25792306,10853772047279601764,786119937192855125347280025163203119340],
[16057,19500,10392,19767,444512,241965,429711,58950,5891214,
   5967337,3515976,13315238,26301763,2672880,21432901,671959,11741849,8753357,
   25411181,13093008,6608345,4267116,21224840,20668516,7375214,20461002,21291266,
   14378327,17958373,10890464,19636907,18063566,4474607,705864,8935119,7493381,
   6873152,20730225,15745784,11221776,19596076,17515557,24171909,591109,4950644,
   2297130,5686762,14458562,24235221,20630030,9473209,21538263,12594222,17072747,
   21407798,12028312,688207336714509974621521411,97228617893845523877811533321897184933],
[23718,3638,15445,12081,692459,113066,143897,570638,445475,
   5592171,15309217,10226869,25610804,26395040,12263168,10498416,21616942,7359809,
   13254709,2631237,3456754,13810389,15779225,24196804,4542498,21278297,12033325,
   15212696,15852773,12895238,25428460,7618103,17511012,7450674,12194081,6856312,
   16992663,19597519,18537816,12165156,165588,24437835,2382008,19210616,22630568,
   12913095,24139969,145134,9439878,4316422,22660422,6410030,7693588,594389,
   10065442,16180984,23909912,3689972,11527929799054,270438834894873394942977089760315236409]
]

private def w21 : List (List ℕ) := [
[20840,10643,2788,11716,232793,566794,477301,497298,504116,
   8468807,9804420,7903657,26686224,2470154,4996816,7934501,10980824,2338863,
   2285365,6758529,25791175,7381188,23417358,209474,9549061,5721366,19207575,
   23454836,4543843,7715854,6821653,23663629,24414592,26816239,22646541,3204812,
   15441521,6390067,8021264,22307023,18556121,25204402,17947969,18514583,4905581,
   9945497,1770007,341480,24904232,18881968,1489205,13288036,12322867,19444902,
   12106880,9490866,20744756,508640735543594958891,438335511559108484294036857306926060230],
[8999,5142,22766,24662,231856,80650,239733,565962,475883,
   3190807,16010922,8993408,11647791,713124,12371238,25430196,13325490,15017537,
   8918634,1745282,1561736,19963311,20138217,2656009,18030701,6770053,23742020,
   5519137,11616581,22106416,799363,16920184,24327858,10934644,15925617,26938592,
   13351590,346914,26402436,23661711,11842578,22787249,24946146,14821769,14699633,
   12081708,16272820,23367873,6035567,4758881,25746723,26612467,17383137,26759370,
   12686575,20177492,29406632048101019083823137159,1040808386838754661528425367839476631979],
[24755,24656,17202,10733,366913,333383,433605,733711,86806,
   84360,8559001,9526392,12307215,9849925,1781294,1261676,4949760,24699334,
   13897399,21089319,6445715,15411289,23342752,12968145,10107264,14209200,12820938,
   8964599,9932237,10180375,8603992,18472452,539367,23626915,26968643,17834489,
   20268109,19342443,16143968,5956913,26420839,12357904,12670228,8139876,23267385,
   10048996,4832461,108683,11142453,478562,21168313,9962599,19541430,14229557,
   11244784,14823595,14460948,8080917,4267489,18337941,542514598191552795739692967617028113047],
[17131,242,8856,12569,504579,664595,788150,459289,285175,
   306867,14828652,15490150,22593127,14439699,11707961,4561378,20025990,16866328,
   13271540,18924759,11803314,22775237,4990355,17127661,15962698,11934040,13803602,
   25364275,21152225,5977401,16889926,26809671,2800999,26715363,432419,14934568,
   8120017,11132569,201768,3189387,3876298,13976751,19374409,18497805,22553741,
   19356856,4592872,20090273,9513111,14395417,18451090,12632214,15223508,11617747,
   78068,22492249,4229824,13130080,163950059947718,1023713967875188645264824020748818670735],
[1221,24717,13910,23554,299127,419393,479762,841961,493769,
   200456,26495371,11807303,20748930,1616516,3429585,4706866,16110839,5705344,
   22361699,18599182,13261316,4426794,11691694,1334960,20455653,7355184,2634468,
   23865356,24651853,25806223,18090023,1482195,12073171,7690700,12916019,9871544,
   23628181,15485281,18277464,13755726,22529378,22830437,21743832,16568502,14014768,
   15839434,20075818,19373129,25696672,18121221,6672815,20586624,15896128,3167862,
   26982469,5645367,15783944,12994223119941670359331,149521583938343196088637001873899002602],
[24331,15398,17879,76,43096,179495,3495,37320,81239,
   646952,3184015,21226927,17055298,11752205,15743384,7857237,1597581,24317455,
   1446162,4737571,16979369,23899686,23712303,23616753,16797995,23662601,24787745,
   4900249,17839173,11025095,23135880,22792486,25478278,22826006,24520008,14234131,
   14912845,12233412,11698958,2758372,8970475,26818897,22621806,14182056,21403659,
   21111862,19977649,20061442,3813721,25277125,7975106,5833379,22531248,1516651,
   6557258,26514771,960852080525338556775300127754,774412464527382846687949101189568378584],
[12809,5452,20171,22636,409139,671758,318885,41737,309045,
   729569,613122,11042950,1282133,22534288,26598884,24720632,8067087,21764409,
   11809458,10996534,9818183,11646288,23149361,6656558,22446883,19268334,24535590,
   10007586,24198659,5263159,6696488,8494615,18424503,4790378,2426635,3662281,
   19216521,21215276,9786516,8532773,15229366,2538848,15903795,1214740,18997255,
   20136649,11144200,1259108,15080787,6375077,23087893,11772365,22041127,3324595,
   7127220,21488883,19553893,20450088,4294157,773363466,14332788186732470546657907596689316329],
[19633,22928,21539,18550,308430,368390,82027,734291,310442,
   206228,692997,3806599,14429440,24122801,18324812,23143439,11016311,2331861,
   17582464,4761857,2499246,6425234,5522672,19632397,679603,12038608,1794789,
   18141241,23397829,12362446,10628755,24372680,17446259,17488520,14111536,20192568,
   14454215,579146,5356626,18878873,16355082,11305205,1685506,16822884,21535335,
   12105878,25582784,8479206,18633027,23090982,9584146,4799533,20690601,25216584,
   16158007,9494326,10272427,24188971,8530357797630052,225334600170558827812140767642347887138]
]

private def w22 : List (List ℕ) := [
[2663,22017,1195,4719,254297,670467,760521,239713,238740,
   419242,613774,26888360,2299001,24908352,23697904,14870121,9779746,22371443,
   11061942,22129896,23856398,19210791,15370983,245846,26583462,2892363,2579492,
   21594797,25746933,13074627,17077731,23561556,19304824,10638565,18465142,17239584,
   13945646,17575988,12051494,5652696,18226885,5907669,14438945,7496717,5771667,
   11554892,4967744,306792,19085314,19596591,24381940,8788118,18124493,20351022,
   13250101,25665632,17209081,699212682678033471694124,1033712976103096609789117525561556715571],
[21609,1700,17449,4439,840706,458892,287330,451816,492659,
   763089,789674,9443980,11055343,823672,21605888,5737712,12129320,25410157,
   26719882,25865633,15515785,497943,24762414,11221069,4433624,9083702,15010961,
   9878168,8396394,2437495,13190768,3984064,4817474,24152722,21699627,6758947,
   16329398,25643447,22559885,13830499,16310786,21737668,5482508,5254701,1581548,
   23240816,22649415,11753881,22799906,2344585,10688240,18014294,21474597,19575044,
   19976997,17090670,14246849493686076367330812089518,670699614875274447417402870378311726327],
[20504,19136,1744,1491,297625,758989,564502,211265,99609,
   809420,662611,15461,12732070,12163778,8086544,5906797,22460524,12259392,
   9645792,6970991,18310516,1851719,13751744,18956004,10642604,8177856,3360361,
   4504902,5933576,3744212,4567757,2268941,11717134,21318785,19945037,9034212,
   23421539,151978,26718225,17488180,7752469,19118255,5301673,3718660,12047975,
   1426709,25255497,12674248,26971509,17552684,18416951,16886579,25634315,24462721,
   3937608,2655656,15982344,24531534,14147719,11057414338,480145980385782310282621699147115418962],
[10278,4136,16758,16652,779284,759556,768610,248111,320748,
   470134,344489,122375,7660086,13785173,156850,1125996,14111787,1363384,
   5983372,15339176,4564682,3354957,444528,8468166,16325387,10980145,24122919,
   26744846,578323,21566124,14208215,22650512,20457135,16410024,14291238,12692216,
   1520217,19147952,17882414,11293870,22851942,12590127,2122254,24513295,11542866,
   3955265,2281520,14793862,22782763,18343012,18430082,9440884,21718210,11113952,
   11149557,8952310,12094631,2397511,474306285183683335,192048829146811894845117385419370291655],
[1380,17480,5687,14739,15634,570069,213292,515754,450153,
   544567,832872,596111,20669578,15049778,22332645,15371917,25508487,25866382,
   7454130,7968847,5594708,10166743,17389763,7127480,23450848,1445578,25218224,
   22023513,3284306,6631796,15408418,21806242,25674085,7430713,26806309,19022213,
   3907013,13671958,6596621,19254773,10256910,2527020,208420,21258639,2793687,
   20483360,5001730,8832012,22232769,6849797,5266569,14729475,2458262,3194232,
   9163306,21313203,25891251,29885250980980827326203465,118890683611912715919433863027953391114],
[22223,16130,6925,18836,262883,404482,697966,503858,217333,
   481529,515408,22969,286476,4829522,13676325,2798705,17543864,18106539,
   441688,19256887,626484,19121474,13129024,9766343,20729905,19169432,10170478,
   26478244,13908103,9837940,5516426,6397710,10686547,1780531,6815855,14698178,
   5778892,11613718,1840617,24951829,24502535,2756921,17990860,22124275,18621540,
   23673491,7358570,14295241,14247620,9969253,2283617,16896569,4954913,6477075,
   18301071,13980139,2641384,7396997,19093776,495572067415,926975903613218078131296823549282199090],
[10390,17196,24896,1166,492101,151893,629157,426739,412689,
   495622,70852,638664,451921,9579737,13739090,15017187,15437410,7524817,
   9189770,18212514,3945995,12016385,26267090,25419248,103746,13722805,15380832,
   13883496,19595504,12256905,4588216,2476167,23616659,24788517,11002471,1336818,
   19125866,12895511,26331921,9637345,22131179,22328646,9950469,14917997,22619889,
   8788480,22070384,15996967,23268077,24727649,17965638,21781875,13669748,21182774,
   10226320,13374978,16934634,668377,9734180997370103408,964654455813509650801213376986756592209],
[2512,24129,7593,14436,330135,722169,188213,447808,557590,
   498314,377925,631353,774151,5781088,25399788,4934967,5643766,15131946,
   9856532,16976579,2755627,13971910,6931851,4989094,25802799,12703348,2138551,
   15484104,26396740,22761906,8641282,9210540,26216879,24324632,18432612,23548040,
   16041717,11780502,695471,6397548,26878531,22218244,1728689,24620035,23669293,
   15060025,13995621,8882410,22333800,3475213,1180236,798006,770342,19703982,
   18486574,6896760,1748105,763138617311993476033424911,450703178077341926012494792408748647638]
]

private def w23 : List (List ℕ) := [
[4110,22548,13924,21650,282730,200096,629121,229669,240073,
   572009,747043,510273,452081,549586,278645,13912066,19039916,24953187,
   4545894,8494712,17247850,3760809,23396869,21018054,11688373,11835826,18037896,
   23549203,25615852,18562739,1282859,26403058,15472972,8014934,18159047,3158721,
   17906263,22557314,4595220,23338054,24392499,4284720,25300768,25279201,11608544,
   3768492,1528616,11971237,16868663,21159697,21277176,6342329,2855461,15980276,
   16036453,1648048,1878089,2600492,11803220,8098713867479,724071466277577883721804925862637864018],
[7616,25143,11762,7913,840931,665304,6550,337670,624692,
   441907,367073,264913,377909,45133,21535143,14396501,15910288,13796964,
   9196672,15472215,8865071,19020803,16129363,24335635,16080983,4277678,3663301,
   4393768,8979591,16952119,12203715,5518707,7376144,11083533,24222501,1376870,
   11174275,25678034,17523938,5552660,13341209,22333456,11552072,14787658,13286088,
   16983858,4606521,3856724,803177,21437138,7715205,21726658,9591408,12374021,
   16834691,26228019,22784403,7901558,62822015855536910984,348494801186178878684497109505411614743],
[18856,17601,18488,16501,810195,569711,81081,680403,471149,
   774218,645322,201268,536852,85037,4299541,549286,8509845,10804632,
   1114601,1429017,22486272,5842168,2666052,13187365,138892,23369896,9156312,
   26521044,17222827,12632778,738935,2370981,4248143,7430251,332500,21135914,
   23911649,18055282,26483187,26918222,14210090,11316867,4962507,24164625,16955511,
   2578677,22776390,15766856,15963821,18142819,9451660,4513805,2510064,8539440,
   17375023,16468771,25748491,15463811195233030536505213145,1041628094167450773335204219696697292580],
[6435,18124,8566,21752,18029,22231426,14834789,22757873,6083137,
   16377142,13872513,5001553,25530671,1346055,8604163,22191848,12050093,25711634,
   19188963,15831378,20120037,19049549,5586967,10019092,12240980,3195155,578168,
   2437764,22513921,13118515,24711561,18438958,15476151,1262862,20456823,24909098,
   16154969,23861408,7071396,16922309,1718518,22130286,14746256,15029650,18186393,
   19995424,5326580,13371616,9677518,15984038,12361970,16076500,266947,24514081,
   3618058,7486732,6841386,5642893,59150114,486510005232065693148017803132509326022],
[5425,24033,1740,16652,24078,21155052,7624163,8897089,22187064,
   9477635,20032661,15040787,21735460,8952184,24711973,17468205,25338195,14424517,
   7489101,26826070,22457409,15013581,15983044,2769184,12965074,15748386,6295305,
   5755179,7350350,2633304,778745,17422404,10217106,26622659,26850801,23374240,
   20062630,6632047,9855534,14962706,7671829,8174263,25894432,12272424,6468322,
   17122341,479788,3802532,6958137,5848450,3743021,1694854,9580661,23268690,
   21611591,8510882,18591222,24254997424773398,962923274584208956836146557069762734852],
[6469,24352,23074,14080,26308,7683123,7421603,22457521,4772656,
   17517331,10623617,24467857,18171907,12763587,23387819,7717936,20620075,25577999,
   2567941,19579297,7349433,4864271,22823946,9181575,7016226,1880535,10038288,
   12029200,12846260,1529858,10233963,1465859,12192428,9014930,25297396,25220259,
   9878916,8953570,23733805,9522634,6346989,19006767,14229139,266981,7805604,
   3919241,11802214,3296589,24331730,7661167,26810677,10564116,25400898,25638166,
   15906822,24626989,820032307916198151203630,289094328447731250563339110254185662019],
[21538,18919,273,1430,11715,3482701,22596227,2557031,17948333,
   12333856,19694752,157044,17571137,13655284,7478029,26565187,17188083,5639944,
   2474708,9625240,11575916,26885511,6836490,11984402,15849561,23093316,12653781,
   11295827,9869319,1817204,9585137,17982017,5868852,72170,26738990,18956964,
   4535799,1856879,6344169,5694727,10949042,12597930,24461612,22863411,16422248,
   25633285,4562643,21373518,6939126,18298565,12277043,14900805,4309416,26428777,
   9127558,126756675074852977748826859251,993206275326927282436329372703380542568],
[2865,25618,4174,17613,18826,445156,25715991,14870134,12038850,
   8798801,10108467,20415786,19673654,10227342,17090807,17139022,26870372,11977047,
   7395597,7719023,12115756,4504904,19136994,22754946,12629495,24283337,5918464,
   17060167,9836886,5815009,2547847,3319952,22624365,4200908,13948275,7019924,
   5948054,22848753,11732056,13643045,5444275,746819,297230,11182296,26268867,
   16785157,14730261,3882561,15904024,16994018,775276,26684559,14109770,13212933,
   7117943,19028756,19976547,8053300,9110065699,605030058542844525562887170830136614968]
]

private def w24 : List (List ℕ) := [
[7796,8610,12323,11795,8327,118504,23437090,664227,11815022,
   10204753,2658505,23308672,2101652,18463318,8735793,1192974,12031794,7095617,
   24787375,19016919,18596646,7357545,6957344,10502201,23502510,15096326,7880408,
   1433359,13841141,5300014,13735508,20335266,2903527,23692052,1708487,5450417,
   5654304,23239782,14014218,5621171,16950627,1484598,3944825,14995575,4536834,
   12898095,14429253,7754962,1323529,9951012,25217544,11216560,3300687,8588000,
   15253058,15884468,4924021,294599265398571673,873623633209196915278006766809911707659],
[6819,23564,16504,3085,24174,108328,21037560,9487751,18660995,
   14887337,25473383,24813185,6350167,9076944,2823562,17907028,16474852,18329645,
   13911716,24220113,15993443,22201710,19412642,7791752,8721458,6873228,7874564,
   10040021,18900206,19639513,8569654,15407192,12082479,20983560,11811350,3749221,
   5447714,24364037,2478510,22422136,15030560,26322987,20498917,21705815,9627315,
   793063,7453075,1561956,9786416,4918642,20133642,4869136,17426060,21568585,
   20661540,19045430,17884493806926201290995297,655536099269211958731444124023785727347],
[25611,16049,2273,8690,4313,463427,138892,14959991,13852839,
   20743431,2500043,1458181,13801764,1595473,3183095,17960160,23505586,14262921,
   21543590,12869721,352494,24757830,3839563,17162701,24450866,10949716,13294354,
   24423576,6398705,24159908,10557831,10165945,9777720,671159,17579029,9445458,
   16027238,9229045,10699513,23071237,19546599,15784325,21596630,19961880,3877940,
   18001401,25274988,17937127,23562673,2796804,17092298,11927699,21345381,7016968,
   13679256,5545491,26753613,22454593,668709439823,67130532256337217944089479717655170744],
[17711,19751,14132,3446,5736,795786,689480,7375637,13146784,
   167658,22742316,14260559,26397160,3546688,14385304,15426176,15060473,1608014,
   6772005,22158672,5669399,209703,13182027,23562980,13836310,8819308,6661236,
   12376135,21148362,7622957,24153863,21699746,5584245,18210180,26754154,10166624,
   14114450,15355218,16924403,1692772,16830951,17944370,17371512,13388148,9963654,
   24715729,1268235,20717678,22841361,25928198,25636911,7801265,13128234,23248562,
   24426649,26252803,2319923,3077197111794114610,530825971519855029300209815716565225730],
[12568,22827,20864,26324,24362,320002,727218,73348,12309252,
   11816608,5865814,24140240,1195330,25658581,2573431,2273397,17898061,6021473,
   22498449,18230457,14368151,21046064,25206163,10043621,18136647,20651782,13741706,
   24719809,302403,22846952,14420565,9146954,23160196,3409541,19700195,22360260,
   8566993,26692237,1364242,26266703,12660278,5670616,8851232,20686029,11029604,
   12238983,14819755,512568,13110581,15908917,26848777,6815914,25511662,17839631,
   7812403,24812646,171038895429732584518799817,155000090128807335272331887197727162968],
[24140,13105,3346,24589,6322,767280,472212,398984,25723137,
   22789639,24916692,18506414,12944495,23902579,24949863,4417159,17863906,25778439,
   6004811,5687445,1194259,7944982,1889769,22042828,10096388,8931370,6611565,
   2118223,20221461,12051587,21594849,10038710,10017868,20458274,6305880,18080883,
   6642113,5752185,11076108,4594978,20266028,6656532,9822734,20688111,21486122,
   10511653,2764458,7343789,18418088,6870050,6402519,15740164,9224399,11277422,
   20141764,3486774,5813782,2626837,25437193999369,656155752058562528804889588910563727640],
[1177,15372,8289,14592,13426,221739,567478,624136,8475414,
   2151658,11574703,15063245,26824937,14013154,5695086,6012593,19423274,13242026,
   9476724,16066311,18951470,18121063,6304820,2907344,16384705,626162,17437408,
   10198466,3167608,22482082,10965800,24486291,2668691,23670963,4764181,791780,
   17539631,14436916,16553622,5511504,13942384,12664088,11251862,4522541,3498679,
   23900469,5465152,6998243,17237753,6868324,15904324,26922410,25313523,9552933,
   8640818,13047894,12838243,788835572437518656648,267977858996195707549630514460347841295],
[20241,5400,14065,6259,6889,178978,238217,375472,8041770,
   15314698,23638538,2811192,11589763,23144498,7425153,1707351,3905193,18166805,
   15282358,23573955,15225240,23442041,4447252,5777005,6800398,10752812,26233249,
   1694480,3638476,20177652,26466566,5550307,22747282,25662701,19208633,16060775,
   26761866,13713187,4754444,18507110,2514528,16418249,8819445,4987407,2869425,
   4507918,218504,15745138,20622416,5460736,17385256,23381216,2698529,16359508,
   11981271,5284395,30526915851146764792839388545,47543512466097855153151225566508822993]
]

private def w25 : List (List ℕ) := [
[14472,24332,1195,4899,134,282328,460045,470262,708081,
   23365045,23500116,7492977,7015714,1463539,17847831,1722498,16107562,2121080,
   24554191,16049396,9463320,2936554,3334640,3848360,25741574,237646,5486374,
   16856545,19935952,3159334,19412521,17190981,3519274,13749636,24401065,2499735,
   8958528,26581655,494277,3376692,19709047,14926033,1885528,12259981,2810001,
   16125382,9969991,18973901,20070424,2474643,16003396,20141861,26696758,11545257,
   21147896,21281387,19675462,19056234,22781519,9058902,851641981468033887151059610759230270745],
[13992,13955,3374,22227,23956,761240,25108,76528,366733,
   2796145,2767429,10047731,2563245,15969593,17865206,4777571,18004295,15230056,
   12330152,1191525,26902868,3681322,7122474,2143831,6742496,3379701,22071529,
   16147888,12270132,6070520,11950159,6694616,26814903,12730565,17187858,23167370,
   18521608,16489125,2328011,153317,15438534,23503936,26557870,19258481,8403346,
   2249324,14270471,4539097,25502101,20063782,8900790,20711144,18319000,1313366,
   16944617,3198424,1367065,4790920,659796106874229,662095795612708289099322130658845181683],
[5408,6585,232,623,358,320161,267993,284888,16856,
   17873139,580981,16341634,9636300,5352848,16908870,14788104,1549732,6408965,
   25272913,23154048,12193325,3546848,24664521,22096950,13243858,24716536,16289881,
   1645677,4399447,13821047,12932674,18234510,22588687,10276266,5826007,20473576,
   2373271,1580403,21183825,22560467,3645226,4993202,5875055,20402762,8071202,
   7376394,22489101,1315142,19259917,26877109,13308281,10117538,20067046,21251364,
   13275937,22267587,1720408,23304234700870424966872,73762200930094915561802953030239470661],
[2318,11973,13441,22128,2183,598177,771085,495929,611652,
   11328643,14822932,23774639,12636519,658712,5463827,8436502,386325,16864045,
   18621541,2430773,23415437,15936277,6654545,13697746,22782181,11655470,21536266,
   16390659,18567407,17084896,13286105,2410863,22325515,2819411,25348897,24627406,
   9614432,4830545,602446,13155107,16364272,7110901,7456055,8545905,8161688,
   9487731,21273655,13853198,9930093,19928134,5996748,3347155,8786708,16813516,
   17059058,25668331,799095928832316662216973000716,605214310197842851197530332290945851877],
[13396,25207,16740,12554,25836,218272,361997,249366,565678,
   114935,3705451,16553187,19406897,6623348,16107809,4921505,17289685,25661859,
   16460818,3461525,13854031,11723417,7776302,20068693,20349590,25610694,13326135,
   4995241,9806570,22814353,10159842,16788069,24666415,13109920,26782273,12338470,
   9835309,9896217,3782930,4786551,640226,4891345,2136601,5692172,504281,
   6006383,11272901,7657184,8469236,22463890,21506116,23531314,25201842,21567873,
   8509510,12229972,7062531,20200673,6785427,387096711,1031796008225547535010102297947539099810],
[3300,5489,3269,24649,10452,702727,321194,208399,113460,
   36614,1773941,24923641,7842905,13777110,18657581,21416015,12755088,25743872,
   220426,19255481,11028706,26424691,2830065,12788192,2736404,3518504,5757037,
   20494740,1201641,22446226,19075712,13702465,9023641,17571182,15879905,15345174,
   25346285,10133509,2623052,833255,17828297,19149137,20666094,3976211,10990264,
   10926852,15837650,6358832,11243815,25897569,19192037,14704263,22207043,24415788,
   18110485,19673207,18042017,18567207,9864049173380834,283214541741673852963409203725996657673],
[10928,5386,13593,22215,12482,625716,157356,6691,155400,
   202320,23605285,16310930,3853551,10034347,22387784,17967321,5651795,6333684,
   24136357,23700212,10228081,26884864,6677805,17541927,15032998,23082168,15242531,
   21062157,13384723,4702259,26944055,4206868,7677614,5357839,18527570,704302,
   7617133,25547315,21486156,13065411,3749367,20123938,7397956,3475988,23138977,
   6606194,26380656,12306881,13338641,4229677,4315566,24545769,1477992,13403627,
   7348440,15410693,10495382,891953203560028455326017,66798591499413295002557507590398652753],
[9296,4710,6863,16722,17862,502176,688677,824066,296334,
   281344,5475022,400994,17980201,10652071,22525094,9210896,23317036,15316693,
   26754197,20743831,13845225,6327690,21193187,14389539,1292720,5553804,14831904,
   9180738,23707024,17933016,21615985,3393323,15207592,17011032,19176185,24204520,
   1427896,10948371,3496535,9078475,19291156,12017959,22438256,10158451,4646092,
   22779378,24446577,1326327,2766090,6657635,2245262,17903073,19014240,5290784,
   11953396,11149877,26744469660814479593599012112777,473249939228003008438728817777875273033]
]

private def w26 : List (List ℕ) := [
[4503,9709,20624,22086,1796,150833,396971,592585,242001,
   739449,269323,12654777,4477106,3464709,7667881,5522095,3357771,16397859,
   17610057,7870903,9191449,7525806,16899852,26780071,12869289,8986374,7854211,
   15304490,504467,1464436,1550928,22368548,12262039,20503875,1786354,20628939,
   6588599,15093064,9801945,22110855,3166680,11295169,8900022,25167915,6919882,
   26845198,24157554,13765240,20678902,26710039,296109,12589522,18240769,6045227,
   15393317,2429392,18891865,22761849,17143853,3693758029,517506623091769557504697639496385059366],
[2838,7715,1208,7769,22129,498306,110317,495891,74261,
   372788,66342,20300871,19281954,19176896,7396533,24258002,10986130,26887298,
   17030246,16254533,111127,2866411,15208198,13908713,25872873,26980435,21520645,
   21119416,10903917,6906401,4981237,5808537,5550798,20697325,19326443,18981572,
   4554922,1562741,3814542,8395929,14110016,26563950,8431303,1780909,22761484,
   6874227,11160611,26743881,13247494,24688294,9788693,6458667,8995526,10686480,
   13088467,10084817,11043502,23641866,925687088252588075,1010511044859889142126317004812976457525],
[650,12554,3725,12313,24727,137897,35059,727335,115125,
   11830,796050,25352288,11285508,11622440,4659313,21387399,4709746,16934112,
   22286992,571174,1752172,24221141,22750635,166387,22264098,3523064,26264744,
   9554405,25532049,15502674,13765006,6475124,26927625,2933448,8821943,11581711,
   8956212,1151608,1367440,10663417,20753617,15767350,21711362,12787827,7745240,
   20359920,1288663,1722790,14759648,6929039,16300551,2872070,18959701,10537702,
   17891911,24761745,8404274,10288509289478419441793383,554468872495161762711936318426018188758],
[16553,17735,12609,25195,6410,825472,599697,154988,706038,
   833739,530743,695432,8576556,7715353,10487982,23192714,21104198,3506353,
   24142546,21514252,18981615,1127220,8948231,674197,15407111,15347180,22100006,
   25270820,21738693,14246117,26390817,20218276,23248289,13980377,9190484,10994387,
   8403632,9217741,12106325,2345099,16442996,16368932,8851987,11590757,1576600,
   728355,1566439,16033864,11322787,13375571,13306647,2539863,12059245,22340045,
   9806402,15937639,11080757,22793251,25873645,118755182276,153140885327763673464232062798826357775],
[15541,22539,8550,10883,623,188867,173846,248019,669712,
   123383,572525,312907,14134438,15403225,8004751,2590384,1494088,24368418,
   2339370,6643060,13811850,6302185,10260929,91832,19210767,10525075,15378733,
   17990297,26499367,3397771,19611440,25210406,10732598,20047285,2241784,12968483,
   7059971,17531273,5473870,12859703,20669608,3748512,21240972,11995184,22619144,
   19532452,17960661,21705809,23599564,24382515,20503992,20461188,16147188,18106784,
   12766562,1878788,5900018,7877419,25046011344296091782,799826609835618616545468923332989944994],
[14645,22850,19189,19688,18473,55554,231785,576267,252362,
   832613,172694,284422,16529091,19247239,13187255,14123626,366257,16387818,
   12084723,17863412,5443234,1713913,7386412,8864513,22159884,3166536,21448390,
   12762150,9509381,26332843,21216536,4784857,21574658,23463529,19617574,16894125,
   21402131,14886401,18618009,10269444,10542104,6720021,482826,16096361,23863019,
   22463744,7879769,1429635,20364055,20659778,2568689,18179340,12920355,22354063,
   20386150,5472403,6297143,287394189067026425893636910,485524302848651421915142711893939249262],
[4391,8930,19685,10374,6945,266720,351028,577830,280363,
   593642,345760,24073,701699,16123467,22432266,21087456,9772623,5823861,
   11548457,9213138,20499242,1318564,16993763,23280152,18343657,11280771,26617600,
   3514086,4293174,10903653,13206702,17601133,12081741,2888211,9519277,2560662,
   1349109,8138380,5319160,3455225,5918070,14964771,15248535,18897582,13116055,
   14125105,10918542,21412472,6666296,3597043,16456752,23385363,14697144,2938610,
   8587653,7410260,13697430,14386663,644677,4984680365260,1045172746213939518594592491795828092305],
[6956,15602,14960,6185,7682,361016,116352,302230,625841,
   614701,787566,537932,170601,4822098,22651626,26452353,18658410,25899747,
   23584377,25189007,21151874,23176725,1816854,25443751,4460209,5483084,18565638,
   8957042,8398645,26403152,15501797,437548,8576788,18260332,18296969,10802305,
   13773858,2669870,12229078,26728171,17434167,14360211,19171543,19964246,10705423,
   10570990,20427424,1664653,21725260,2385048,1597647,19082421,5591232,25566957,
   6423331,20304010,7719360,15338741,594295646113339956299,536703172074219112597240296608622820483]
]

private def w27 : List (List ℕ) := [
[2791,171,9805,17807,25232,402997,240236,305177,602454,
   663225,2226,460025,344077,10062244,1233175,2594500,19119758,12846742,
   23084811,25904710,22492406,17147340,3354419,12627416,17405682,6469104,26613517,
   1619298,14934102,23118278,4727573,25795587,17947859,708070,16080919,1874258,
   26301047,18024896,4663947,3578546,5572995,8721030,22297712,11801329,9473397,
   20185476,12170935,16959127,9441848,4704519,3278262,26728721,10111798,15783017,
   5540359,15444019,5519481,9113817027206520925230290001,603032521428368408062300465377516741969],
[5235,24206,22958,13025,7253,164272,593103,665035,660275,
   50648,2250,492228,310656,313811,15076776,568919,9167274,23343877,
   22495592,4823401,20001141,9513200,2928356,25693508,3441806,25514530,18169880,
   15850794,21471013,6838861,17389295,12028352,26543624,14473857,1283635,15013273,
   21374370,16434451,13811409,12803690,152616,7922884,26334985,16165953,13181703,
   6883860,16304153,24565041,3285078,20163638,23266485,24360080,23478891,7658258,
   19052788,21095008,3375313,25531654,11180215,3429153,4810412,767554250791654088840278567123927965386],
[9537,15111,12623,24020,3377,459414,828023,107269,238315,
   766089,142055,229676,635973,415174,22846986,21177858,10725126,3859023,
   1268889,3376888,23513314,16485799,18993653,25617775,19446070,3364108,20000817,
   24143053,23178310,21302401,15893928,23081409,21554696,6437235,15737041,26294693,
   15803745,11944077,8995274,20661415,20628545,17288837,365200,23483183,4774984,
   8051025,6837298,18099928,5256843,4991407,18203392,16890038,2903044,19259781,
   2790738,3187417,22170925,347954,10269268,684525076289264,403020473524432863623366409395328825605],
[5368,3620,2830,8266,1805,393444,369101,8749,466516,
   302764,360591,469195,280601,177907,12258724,12695592,21692486,18470264,
   15244896,15214743,22127337,23249673,23701073,22554145,2625747,26713806,18177273,
   15765776,10783119,21533799,14159497,17500983,9554657,26253712,22160550,18947126,
   16502790,2477509,6597872,16471208,24216971,23274137,5000633,21416083,24282754,
   3944633,26618443,20207402,11220468,3507731,18206895,19285734,22515032,26509490,
   19572752,13263111,13361358,13712405,17305521514150734384626,536725252750554229626606898653910250774],
[13027,26026,14419,8848,3429,788707,15540,198675,564969,
   795182,787680,400870,733478,445719,22087302,16834221,2935501,23324004,
   4711465,5848631,18472309,3498337,25712198,8882571,15290983,12275474,15050517,
   4264973,10118407,10956821,26925376,23143897,16933418,5652601,6557792,12172806,
   19425002,2359664,8820003,13097141,15769784,14882304,24256142,8720402,21473891,
   21422314,14012545,4669747,730705,13419562,13227121,3344047,21369410,7782130,
   15402597,17515607,13952209,717287164910635503172803254540,236133990475005921724218690675432803847],
[4760,22210,20960,2276,5809,835729,413195,730504,311392,
   692690,218223,840236,370467,432721,713075,25906720,24170274,232624,
   14721666,24805753,21437475,7676503,10539749,24699310,8837294,4602383,5036392,
   2311288,20065711,24747499,12695329,19405985,12794671,9915397,23617871,16853544,
   1843408,4510066,5450488,10593876,10073135,6335673,6315540,9013733,23190932,
   19374829,14682506,22261295,8459911,8399459,2134761,18131617,23661696,7085481,
   4622694,11088569,17177909,23549354,25763532,26227890,488315512,431585409085536900369756120045082759600],
[12521,16664,5571,5488,1448,173703,320183,233848,393963,
   761347,810321,540074,789185,7981,602630,21339864,23567915,20235312,
   12159161,10684659,25310506,6001249,7081580,476265,6654404,1516631,9633910,
   15043634,2759116,9477397,597432,16788260,26775856,24795737,8406732,11001108,
   22086342,23551193,14010882,26683977,1424404,20665751,5459496,16530041,13161048,
   2919631,4932053,22451523,19014093,6569581,18529858,23400933,20195732,17437717,
   21415395,15773844,13738583,2385569,19582129,144287338993323,144191839078193311961875670617733849266],
[25618,5863,1262,24322,10297,432873,634990,313718,509264,
   809226,831556,564760,754957,266988,429326,20164228,14899220,15849874,
   25805941,9913131,14353721,11952356,21603442,23319349,6874288,4249046,16160328,
   23695122,25362948,1151408,6349155,11606824,2809398,19432821,2541769,17439062,
   21417327,5325205,21044904,12791207,24938752,18484548,24576227,639658,12621169,
   21160428,15514820,15753495,22023345,10784773,23579700,16041418,11257901,10569868,
   7834233,375561,12755465,6471347,892904580403396762221136,822220070066093080241297296324006363511]
]

private def w28 : List (List ℕ) := [
[22319,19735,2504,162,8778,288500,778508,109188,336921,
   441014,7782,466304,763046,306809,826934,22252306,5575214,23150689,
   19997824,7097729,3630663,7668233,10902293,25698415,13051301,18920790,4671673,
   22658216,4894167,16989548,7879301,19641696,9541164,23268005,25406724,3361421,
   16287536,1237412,15320266,26790381,4695702,6739460,1301680,22588617,3840256,
   25201460,23701991,12270849,3726360,3883378,10568993,11283575,19976205,20589636,
   12669496,14234256,12303748,27552301457753162331143952947649,303815204788549838035554501890707678324]
]

private def ws : List (List ℕ) := w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5 ++ w6 ++ w7 ++ w8 ++ w9 ++ w10 ++ w11 ++ w12 ++ w13 ++ w14 ++ w15 ++ w16 ++ w17 ++ w18 ++ w19 ++ w20 ++ w21 ++ w22 ++ w23 ++ w24 ++ w25 ++ w26 ++ w27 ++ w28

private theorem hlen : (keys 26).length = 225 := by decide +kernel
private theorem wlen : ws.length = 225 := by decide +kernel

set_option maxHeartbeats 0 in
private theorem ok (i : Fin 225) :
    verify 26 ((keys 26)[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)) (ws[i.1]'(Nat.lt_of_lt_of_eq i.2 wlen.symm)) = true := by
  fin_cases i <;> decide +kernel

theorem realize {v : Key} (h : v ∈ keys 26) : Realizes 26 (shape 26 v.t v.f v.p v.k) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  exact verify_sound 26 _ _ (ok ⟨i, Nat.lt_of_lt_of_eq hi hlen⟩)

end BHP.SmallishVerifier.Order26
end

open BHP SimpleGraph AlspachConjecture
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1_H2_R1.H3 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1_H2_R1.H3]
  rintro n hn h1 h2 h3 a hb ht hc ⟨u,v,w,x,y,z⟩ ⟨hh,hs⟩ cut rfl
  have ha : IsAncestorList 26 a := ⟨hb,ht,u,v,w,x,y,z⟩
  obtain ⟨v,hv,e⟩ := SmallishVerifier.smallish_key (by decide : 17 ≤ 26) ha hh hs
  rw [e]
  exact SmallishVerifier.Order26.realize hv
