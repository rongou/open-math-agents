import OMAReductions.R_opg_adams_conjecture_R3

/-!
# Proof of `opg-adams-conjecture.R3.H1`: Reid's conjecture

A tournament of arc-connectivity exactly three has an arc whose reversal strictly decreases the number of
directed cycles (K. B. Reid, Graph Theory Singapore 1983, Lecture Notes in Mathematics 1073, Springer 1984).

Reversing the arc `a -> b` changes the number of directed cycles by
(number of simple paths from `a` to `b`) - (number of simple paths from `b` to `a`) - 1, so it is enough to find
an arc `a -> b` with at most as many simple paths from `a` to `b` as from `b` to `a`.

Take a vertex set `X` with exactly three outgoing arcs. The proof splits by the shape of these three arcs and
of the two sides of the cut:

* `OMA.AdamBridge`: the path identity above.
* `OMA.Reid.Cut`: a cut lemma. If every vertex outside `X` has at most one out-neighbour in `X`, every head of a
  backward arc has an out-neighbour in `X`, and no vertex of `X` receives three backward arcs unless all of them
  have the same head, then some arc across the cut works (an explicit injection between path sets).
* `OMA.Reid.P4`: the path-shaped cut `C -> A`, `D -> A`, `D -> B`.
* `OMA.Reid.Trans`: a vertex of outdegree three whose out-neighbours form a transitive triangle.
* `OMA.Reid.Cyc`: a vertex of outdegree three whose out-neighbours form a directed triangle.
* `OMA.Reid.Asm`: every tournament of arc-connectivity three falls under one of these cases, for the tournament
  or for its reverse.

No case analysis by computer is used.
-/

/-!
# Gain bridge for Adam's conjecture on tournaments

Reversing the arc `a -> b` of a tournament changes the number of directed cycles by the number of
simple paths from `b` to `a` minus the number of simple paths of length at least two from `a`
to `b`. The main results are `gain_identity` and `decrease_of_paths`.
-/

namespace OMA.AdamBridge

open OMA.S_opg_adams_conjecture

/-! ## Simple directed paths -/

/-- The simple directed paths from `x` to `y` in the digraph `adj`: the duplicate-free vertex
lists that start at `x`, end at `y`, and have every pair of consecutive vertices adjacent
(`List.IsChain` is the current name of `List.Chain'`). -/
def pathSet {n : ℕ} (adj : Fin n → Fin n → Prop) (x y : Fin n) : Set (List (Fin n)) :=
  {l | l.Nodup ∧ l.IsChain adj ∧ l.head? = some x ∧ l.getLast? = some y}

/-- The number of simple directed paths from `x` to `y`. -/
noncomputable def pathCount {n : ℕ} (adj : Fin n → Fin n → Prop) (x y : Fin n) : ℕ :=
  (pathSet adj x y).ncard

theorem mem_pathSet_iff {n : ℕ} (adj : Fin n → Fin n → Prop) (x y : Fin n) (l : List (Fin n)) :
    l ∈ pathSet adj x y ↔
      l.Nodup ∧ l.IsChain adj ∧ l.head? = some x ∧ l.getLast? = some y :=
  Iff.rfl

/-! ## List facts -/

section ListFacts

variable {α : Type*}

theorem zip_cons_append_singleton (y : α) : ∀ (x : α) (t : List α),
    (x :: t).zip (t ++ [y]) = (x :: t).zip t ++ [((x :: t).getLast (List.cons_ne_nil x t), y)]
  | x, [] => by simp
  | x, z :: t => by
    rw [List.cons_append, List.zip_cons_cons, zip_cons_append_singleton y z t, List.zip_cons_cons]
    simp

theorem exists_eq_cons_of_head? {l : List α} {x : α} (hx : l.head? = some x) :
    ∃ t, l = x :: t :=
  List.head?_eq_some_iff.1 hx

/-- The arcs of the closed walk along `l` are the arcs of the path `l` and the closing arc. -/
theorem mem_zip_rotate_one {l : List α} {x y : α} (hx : l.head? = some x)
    (hy : l.getLast? = some y) (p : α × α) :
    p ∈ l.zip (l.rotate 1) ↔ p ∈ l.zip l.tail ∨ p = (y, x) := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hx
  have hy' : (x :: t).getLast (List.cons_ne_nil x t) = y := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x t)] at hy
    exact Option.some.inj hy
  have hrot : (x :: t).rotate 1 = t ++ [x] := by simp
  rw [hrot, zip_cons_append_singleton, List.mem_append, List.mem_singleton, hy', List.tail_cons]

/-- Rotating a list does not change the arcs of its closed walk. -/
theorem mem_zip_rotate_rotate (l : List α) (k : ℕ) (p : α × α) :
    p ∈ (l.rotate k).zip ((l.rotate k).rotate 1) ↔ p ∈ l.zip (l.rotate 1) := by
  have h1 : (l.rotate k).rotate 1 = (l.rotate 1).rotate k := by
    rw [List.rotate_rotate, List.rotate_rotate, Nat.add_comm]
  rw [h1, List.zip_eq_zipWith, List.zip_eq_zipWith,
    ← List.zipWith_rotate_distrib _ _ _ _ (by simp), List.mem_rotate]

theorem isChain_iff_forall_zip_tail (R : α → α → Prop) : ∀ l : List α,
    l.IsChain R ↔ ∀ p ∈ l.zip l.tail, R p.1 p.2
  | [] => by simp
  | [x] => by simp
  | x :: y :: t => by
    rw [List.isChain_cons_cons, isChain_iff_forall_zip_tail R (y :: t)]
    simp

/-- In a duplicate-free list, no arc of the path ends at its first vertex. -/
theorem snd_ne_of_mem_zip_tail {l : List α} {x : α} (hl : l.Nodup) (hx : l.head? = some x)
    {p : α × α} (hp : p ∈ l.zip l.tail) : p.2 ≠ x := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hx
  intro h
  have h2 : p.2 ∈ t := (List.of_mem_zip hp).2
  rw [h] at h2
  exact (List.nodup_cons.1 hl).1 h2

/-- A duplicate-free list is determined by its first vertex and its set of path arcs. -/
theorem eq_of_head_of_zip_tail : ∀ (l l' : List α), l.Nodup → l'.Nodup → l.head? = l'.head? →
    (∀ p, p ∈ l.zip l.tail ↔ p ∈ l'.zip l'.tail) → l = l'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | [x], [x'], _, _, h, _ => by simpa using h
  | [x], x' :: y' :: t', _, _, _, H => by
    exfalso
    have := (H (x', y')).2 (by simp)
    simp at this
  | x :: y :: t, [x'], _, _, _, H => by
    exfalso
    have := (H (x, y)).1 (by simp)
    simp at this
  | x :: y :: t, x' :: y' :: t', hl, hl', h, H => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    have hxy : y = y' := by
      have h1 := (H (x, y)).1 (by simp)
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, true_and] at h1
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd (List.of_mem_zip h1).1 (List.nodup_cons.1 hl').1
    subst hxy
    have key : ∀ p, p ∈ (y :: t).zip (y :: t).tail ↔ p ∈ (y :: t').zip (y :: t').tail := by
      intro p
      have hp := H p
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp ⊢
      constructor
      · intro hp1
        rcases hp.1 (Or.inr hp1) with h2 | h2
        · subst h2
          exact absurd (List.of_mem_zip hp1).1 (List.nodup_cons.1 hl).1
        · exact h2
      · intro hp1
        rcases hp.2 (Or.inr hp1) with h2 | h2
        · subst h2
          exact absurd (List.of_mem_zip hp1).1 (List.nodup_cons.1 hl').1
        · exact h2
    rw [eq_of_head_of_zip_tail (y :: t) (y :: t') hl.of_cons hl'.of_cons rfl key]

/-- A duplicate-free list from `a` to `b` whose path uses the arc `(a, b)` is `[a, b]`. -/
theorem eq_pair_of_mem_zip_tail {l : List α} {a b : α} (hl : l.Nodup) (ha : l.head? = some a)
    (hb : l.getLast? = some b) (hp : (a, b) ∈ l.zip l.tail) : l = [a, b] := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? ha
  rcases t with _ | ⟨y, t⟩
  · simp at hp
  · simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, true_and] at hp
    rcases hp with hy | hp
    · subst hy
      rcases t with _ | ⟨z, t⟩
      · rfl
      · exfalso
        have hmem : b ∈ z :: t := by
          rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at hb
          exact List.mem_of_getLast? hb
        exact (List.nodup_cons.1 (List.nodup_cons.1 hl).2).1 hmem
    · exact absurd (List.of_mem_zip hp).1 (List.nodup_cons.1 hl).1

end ListFacts

/-! ## Finiteness -/

variable {n : ℕ}

theorem pathSet_finite (adj : Fin n → Fin n → Prop) (x y : Fin n) : (pathSet adj x y).Finite := by
  apply (List.finite_length_le (Fin n) n).subset
  intro l hl
  have h := hl.1.length_le_card
  simpa using h

theorem cycles_finite (adj : Fin n → Fin n → Prop) : (cycles adj).Finite :=
  Set.toFinite _

/-! ## Cycles -/

theorem mem_cycles_iff (R : Fin n → Fin n → Prop) (C : Finset (Fin n × Fin n)) :
    C ∈ cycles R ↔ (∃ l : List (Fin n), l.Nodup ∧ 3 ≤ l.length ∧
      C = (l.zip (l.rotate 1)).toFinset) ∧ ∀ p ∈ C, R p.1 p.2 := by
  constructor
  · rintro ⟨l, hnd, hlen, hR, rfl⟩
    exact ⟨⟨l, hnd, hlen, rfl⟩, fun p hp => hR p (List.mem_toFinset.1 hp)⟩
  · rintro ⟨⟨l, hnd, hlen, rfl⟩, hR⟩
    exact ⟨l, hnd, hlen, fun p hp => hR p (List.mem_toFinset.2 hp), rfl⟩

/-- (i) The cycles avoiding the arc `(a, b)` are the cycles of the reversed digraph avoiding
`(b, a)`. -/
theorem cycles_sdiff_eq (adj : Fin n → Fin n → Prop) (a b : Fin n) (hne : a ≠ b)
    (hba : ¬ adj b a) :
    cycles adj \ {C | (a, b) ∈ C} = cycles (reverse adj a b) \ {C | (b, a) ∈ C} := by
  ext C
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_cycles_iff]
  constructor
  · rintro ⟨⟨hshape, hR⟩, hC⟩
    refine ⟨⟨hshape, fun p hp => Or.inl ⟨hR p hp, ?_⟩⟩, fun h => hba (hR _ h)⟩
    rintro ⟨h1, h2⟩
    apply hC
    have : p = (a, b) := Prod.ext h1 h2
    rw [← this]
    exact hp
  · rintro ⟨⟨hshape, hR⟩, hC⟩
    refine ⟨⟨hshape, fun p hp => ?_⟩, fun h => ?_⟩
    · rcases hR p hp with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · exfalso
        apply hC
        have : p = (b, a) := Prod.ext h1 h2
        rw [← this]
        exact hp
    · rcases hR _ h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 ⟨rfl, rfl⟩
      · exact hne h1

theorem three_le_length (R : Fin n → Fin n → Prop) (u v : Fin n) (hne : u ≠ v) (hvu : ¬ R v u)
    {l : List (Fin n)} (hl : l ∈ pathSet R v u) : 3 ≤ l.length := by
  obtain ⟨_, hch, hh, hlast⟩ := hl
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
  · simp at hh
  · simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hh hlast
    exact absurd (hlast.symm.trans hh) hne
  · simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
      List.getLast?_singleton] at hh hlast
    subst hh
    subst hlast
    exact absurd (List.isChain_pair.1 hch) hvu
  · simp

/-- Closing a path from `v` to `u` into its arc set (path arcs and the arc `(u, v)`) is
injective on the paths from `v` to `u`. -/
theorem injOn_closing (R : Fin n → Fin n → Prop) (u v : Fin n) :
    Set.InjOn (fun l : List (Fin n) => (l.zip (l.rotate 1)).toFinset) (pathSet R v u) := by
  rintro l ⟨hnd, _, hh, hlast⟩ l' ⟨hnd', _, hh', hlast'⟩ heq
  apply eq_of_head_of_zip_tail l l' hnd hnd' (hh.trans hh'.symm)
  intro p
  have hp : p ∈ l.zip (l.rotate 1) ↔ p ∈ l'.zip (l'.rotate 1) := by
    rw [← List.mem_toFinset, ← List.mem_toFinset]
    exact Iff.of_eq (congrArg (p ∈ ·) heq)
  rw [mem_zip_rotate_one hh hlast, mem_zip_rotate_one hh' hlast'] at hp
  constructor
  · intro h
    rcases hp.1 (Or.inl h) with h' | h'
    · exact h'
    · subst h'
      exact absurd rfl (snd_ne_of_mem_zip_tail hnd hh h)
  · intro h
    rcases hp.2 (Or.inl h) with h' | h'
    · exact h'
    · subst h'
      exact absurd rfl (snd_ne_of_mem_zip_tail hnd' hh' h)

/-- (ii) The cycles through the arc `(u, v)` are the closed paths from `v` to `u`. -/
theorem cycles_inter_eq_image (R : Fin n → Fin n → Prop) (u v : Fin n) (huv : R u v)
    (hvu : ¬ R v u) :
    cycles R ∩ {C | (u, v) ∈ C} =
      (fun l : List (Fin n) => (l.zip (l.rotate 1)).toFinset) '' pathSet R v u := by
  have hne : u ≠ v := by
    rintro rfl
    exact hvu huv
  ext C
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨⟨l, hnd, -, hR, rfl⟩, huvC⟩
    have huvl : (u, v) ∈ l.zip (l.rotate 1) := List.mem_toFinset.1 huvC
    have hvl : v ∈ l := List.mem_rotate.1 (List.of_mem_zip huvl).2
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hvl
    have hrot : (s ++ v :: t).rotate s.length = v :: t ++ s := List.rotate_append_length_eq _ _
    have hmem : ∀ p, p ∈ (v :: t ++ s).zip ((v :: t ++ s).rotate 1) ↔
        p ∈ (s ++ v :: t).zip ((s ++ v :: t).rotate 1) := by
      intro p
      rw [← hrot]
      exact mem_zip_rotate_rotate _ _ _
    have hnd' : (v :: t ++ s).Nodup := by
      rw [← hrot]
      exact List.nodup_rotate.2 hnd
    have hhead : (v :: t ++ s).head? = some v := rfl
    obtain ⟨w, hw⟩ : ∃ w, (v :: t ++ s).getLast? = some w :=
      ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil v (t ++ s))⟩
    have hu : u = w := by
      rcases (mem_zip_rotate_one hhead hw (u, v)).1 ((hmem (u, v)).2 huvl) with h | h
      · exact absurd rfl (snd_ne_of_mem_zip_tail hnd' hhead h)
      · exact (Prod.ext_iff.1 h).1
    subst hu
    refine ⟨v :: t ++ s, ⟨hnd', ?_, hhead, hw⟩, ?_⟩
    · rw [isChain_iff_forall_zip_tail]
      intro p hp
      exact hR p ((hmem p).1 ((mem_zip_rotate_one hhead hw p).2 (Or.inl hp)))
    · ext p
      simp only [List.mem_toFinset]
      exact hmem p
  · rintro ⟨l, hl, rfl⟩
    have hl3 := three_le_length R u v hne hvu hl
    obtain ⟨hnd, hch, hh, hlast⟩ := hl
    refine ⟨⟨l, hnd, hl3, fun p hp => ?_, rfl⟩, ?_⟩
    · rcases (mem_zip_rotate_one hh hlast p).1 hp with h | h
      · exact (isChain_iff_forall_zip_tail R l).1 hch p h
      · subst h
        exact huv
    · exact List.mem_toFinset.2 ((mem_zip_rotate_one hh hlast (u, v)).2 (Or.inr rfl))

theorem ncard_cycles_inter (R : Fin n → Fin n → Prop) (u v : Fin n) (huv : R u v)
    (hvu : ¬ R v u) : (cycles R ∩ {C | (u, v) ∈ C}).ncard = pathCount R v u := by
  rw [cycles_inter_eq_image R u v huv hvu, (injOn_closing R u v).ncard_image]
  rfl

/-- (iii) The paths from `a` to `b` after reversing `a -> b` are the paths from `a` to `b` other
than the single arc. -/
theorem pathSet_reverse (adj : Fin n → Fin n → Prop) (a b : Fin n) (hne : a ≠ b) :
    pathSet (reverse adj a b) a b = pathSet adj a b \ {[a, b]} := by
  ext l
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hnd, hch, hh, hlast⟩
    have hch' : l.IsChain adj := by
      rw [isChain_iff_forall_zip_tail] at hch ⊢
      intro p hp
      rcases hch p hp with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact absurd h2 (snd_ne_of_mem_zip_tail hnd hh hp)
    refine ⟨⟨hnd, hch', hh, hlast⟩, ?_⟩
    rintro rfl
    rcases List.isChain_pair.1 hch with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 ⟨rfl, rfl⟩
    · exact hne h1
  · rintro ⟨⟨hnd, hch, hh, hlast⟩, hne2⟩
    refine ⟨hnd, ?_, hh, hlast⟩
    rw [isChain_iff_forall_zip_tail] at hch ⊢
    intro p hp
    refine Or.inl ⟨hch p hp, ?_⟩
    rintro ⟨h1, h2⟩
    apply hne2
    have : p = (a, b) := Prod.ext h1 h2
    rw [this] at hp
    exact eq_pair_of_mem_zip_tail hnd hh hlast hp

theorem pair_mem_pathSet (adj : Fin n → Fin n → Prop) (a b : Fin n) (hab : adj a b)
    (hne : a ≠ b) : [a, b] ∈ pathSet adj a b := by
  refine ⟨?_, List.isChain_pair.2 hab, rfl, rfl⟩
  simp [hne]

theorem one_le_pathCount (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i) (a b : Fin n)
    (hab : adj a b) : 1 ≤ pathCount adj a b := by
  have hne : a ≠ b := by
    rintro rfl
    exact hirr a hab
  exact Nat.one_le_iff_ne_zero.2
    ((Set.ncard_pos (pathSet_finite adj a b)).2 ⟨_, pair_mem_pathSet adj a b hab hne⟩).ne'

theorem pathCount_reverse (adj : Fin n → Fin n → Prop) (a b : Fin n) (hab : adj a b)
    (hne : a ≠ b) : pathCount (reverse adj a b) a b = pathCount adj a b - 1 := by
  rw [pathCount, pathSet_reverse adj a b hne,
    Set.ncard_sdiff_singleton_of_mem (pair_mem_pathSet adj a b hab hne)]
  rfl

/-! ## The gain identity -/

/-- The gain identity for any digraph and any arc `a -> b` whose reverse `b -> a` is not an arc:
the cycles through `a -> b` match the paths from `b` to `a`, and after the reversal the cycles
through `b -> a` match the paths from `a` to `b` other than the single arc. -/
theorem gain_identity_of_not_adj {n : ℕ} (adj : Fin n → Fin n → Prop) (a b : Fin n)
    (hab : adj a b) (hba : ¬ adj b a) :
    (cycles adj).ncard + (pathCount adj a b - 1) =
      (cycles (reverse adj a b)).ncard + pathCount adj b a := by
  have hne : a ≠ b := by
    rintro rfl
    exact hba hab
  have hRba : reverse adj a b b a := Or.inr ⟨rfl, rfl⟩
  have hRab : ¬ reverse adj a b a b := by
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact h ⟨rfl, rfl⟩
    · exact hne h
  have hA := Set.ncard_inter_add_ncard_sdiff_eq_ncard (cycles adj) {C | (a, b) ∈ C}
    (cycles_finite adj)
  have hB := Set.ncard_inter_add_ncard_sdiff_eq_ncard (cycles (reverse adj a b)) {C | (b, a) ∈ C}
    (cycles_finite _)
  rw [ncard_cycles_inter adj a b hab hba] at hA
  rw [ncard_cycles_inter (reverse adj a b) b a hRba hRab, pathCount_reverse adj a b hab hne,
    ← cycles_sdiff_eq adj a b hne hba] at hB
  omega

/-- The gain identity: reversing the arc `a -> b` of a tournament, the number of cycles plus the
number of paths of length at least two from `a` to `b` equals the new number of cycles plus the
number of paths from `b` to `a`. -/
theorem gain_identity {n : ℕ} (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (a b : Fin n) (hab : adj a b) :
    (cycles adj).ncard + (pathCount adj a b - 1) =
      (cycles (reverse adj a b)).ncard + pathCount adj b a := by
  have hne : a ≠ b := by
    rintro rfl
    exact hirr a hab
  exact gain_identity_of_not_adj adj a b hab ((htour a b hne).1 hab)

/-- If there are at most as many paths from `a` to `b` as from `b` to `a`, reversing `a -> b`
decreases the number of cycles. -/
theorem decrease_of_paths {n : ℕ} (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (a b : Fin n) (hab : adj a b)
    (hle : pathCount adj a b ≤ pathCount adj b a) :
    (cycles (reverse adj a b)).ncard < (cycles adj).ncard := by
  have h := gain_identity adj hirr htour a b hab
  have h1 := one_le_pathCount adj hirr a b hab
  omega

/-- The reversal of `a -> b` decreases the number of cycles exactly when there are at most as
many paths from `a` to `b` as from `b` to `a`. -/
theorem decrease_iff {n : ℕ} (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (a b : Fin n) (hab : adj a b) :
    (cycles (reverse adj a b)).ncard < (cycles adj).ncard ↔
      pathCount adj a b ≤ pathCount adj b a := by
  have h := gain_identity adj hirr htour a b hab
  have h1 := one_le_pathCount adj hirr a b hab
  constructor
  · intro h2
    omega
  · intro h2
    omega

/-- The gain identity over the integers. -/
theorem gain_identity_int {n : ℕ} (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (a b : Fin n) (hab : adj a b) :
    ((cycles adj).ncard : ℤ) - (cycles (reverse adj a b)).ncard =
      (pathCount adj b a : ℤ) - pathCount adj a b + 1 := by
  have h := gain_identity adj hirr htour a b hab
  have h1 := one_le_pathCount adj hirr a b hab
  omega

/-! ## Further path API -/

/-- The only path from a vertex to itself is the one-vertex list. -/
theorem pathSet_self (adj : Fin n → Fin n → Prop) (x : Fin n) : pathSet adj x x = {[x]} := by
  ext l
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hnd, _, hh, hlast⟩
    obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hh
    rcases t with _ | ⟨z, t⟩
    · rfl
    · exfalso
      rw [List.getLast?_cons_cons] at hlast
      exact (List.nodup_cons.1 hnd).1 (List.mem_of_getLast? hlast)
  · rintro rfl
    exact ⟨List.nodup_singleton x, List.isChain_singleton x, rfl, rfl⟩

theorem pathCount_self (adj : Fin n → Fin n → Prop) (x : Fin n) : pathCount adj x x = 1 := by
  rw [pathCount, pathSet_self, Set.ncard_singleton]

/-- Splitting the paths from `x` to `y` by their first arc `x -> z`. -/
theorem pathSet_eq_iUnion_first (adj : Fin n → Fin n → Prop) (x y : Fin n) (hxy : x ≠ y) :
    pathSet adj x y = ⋃ z, List.cons x '' {l | l ∈ pathSet adj z y ∧ x ∉ l ∧ adj x z} := by
  ext l
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨hnd, hch, hh, hlast⟩
    obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hh
    rcases t with _ | ⟨z, t⟩
    · simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact absurd hlast hxy
    · rw [List.getLast?_cons_cons] at hlast
      rw [List.isChain_cons_cons] at hch
      exact ⟨z, z :: t, ⟨⟨(List.nodup_cons.1 hnd).2, hch.2, rfl, hlast⟩,
        (List.nodup_cons.1 hnd).1, hch.1⟩, rfl⟩
  · rintro ⟨z, l, ⟨⟨hnd, hch, hh, hlast⟩, hx, hxz⟩, rfl⟩
    obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hh
    refine ⟨List.nodup_cons.2 ⟨hx, hnd⟩, List.isChain_cons_cons.2 ⟨hxz, hch⟩, rfl, ?_⟩
    rw [List.getLast?_cons_cons]
    exact hlast

/-- First-step form, with the adjacency `x -> z` as a condition inside each term. -/
theorem pathCount_eq_sum_first' (adj : Fin n → Fin n → Prop) (x y : Fin n) (hxy : x ≠ y) :
    pathCount adj x y = ∑ z, {l | l ∈ pathSet adj z y ∧ x ∉ l ∧ adj x z}.ncard := by
  rw [pathCount, pathSet_eq_iUnion_first adj x y hxy, Set.ncard_iUnion_of_finite,
    finsum_eq_sum_of_fintype]
  · exact Finset.sum_congr rfl fun z _ => Set.ncard_image_of_injective _ List.cons_injective
  · intro z
    exact ((pathSet_finite adj z y).subset fun l hl => hl.1).image _
  · intro z z' hzz'
    show Disjoint _ _
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨l, ⟨⟨_, _, hh, _⟩, _⟩, rfl⟩ ⟨l', ⟨⟨_, _, hh', _⟩, _⟩, heq⟩
    apply hzz'
    have hl : l' = l := List.cons_injective heq
    rw [hl, hh] at hh'
    exact Option.some.inj hh'

/-- First-step form: for `x` different from `y`, the paths from `x` to `y` are counted by the
out-neighbour `z` of `x` they visit second, each contributing the paths from `z` to `y` that
avoid `x`. -/
theorem pathCount_eq_sum_first (adj : Fin n → Fin n → Prop) [DecidableRel adj] (x y : Fin n)
    (hxy : x ≠ y) :
    pathCount adj x y =
      ∑ z ∈ Finset.univ.filter (fun z => adj x z), {l | l ∈ pathSet adj z y ∧ x ∉ l}.ncard := by
  rw [pathCount_eq_sum_first' adj x y hxy, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs with h
  · congr 1
    ext l
    exact ⟨fun hl => ⟨hl.1, hl.2.1⟩, fun hl => ⟨hl.1, hl.2, h⟩⟩
  · have hempty : {l | l ∈ pathSet adj z y ∧ x ∉ l ∧ adj x z} = (∅ : Set (List (Fin n))) :=
      Set.eq_empty_of_forall_notMem fun l hl => h hl.2.2
    rw [hempty, Set.ncard_empty]

/-- Reversing a path gives a path of the converse digraph. -/
theorem reverse_mem_pathSet_iff (adj : Fin n → Fin n → Prop) (x y : Fin n) (l : List (Fin n)) :
    l.reverse ∈ pathSet (fun u v => adj v u) y x ↔ l ∈ pathSet adj x y := by
  show (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
  rw [List.nodup_reverse, List.isChain_reverse, List.head?_reverse, List.getLast?_reverse]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h4, h3⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h4, h3⟩⟩

theorem pathCount_flip (adj : Fin n → Fin n → Prop) (x y : Fin n) :
    pathCount (fun u v => adj v u) y x = pathCount adj x y := by
  have h : pathSet (fun u v => adj v u) y x = List.reverse '' pathSet adj x y := by
    ext l
    constructor
    · intro hl
      refine ⟨l.reverse, (reverse_mem_pathSet_iff adj x y l.reverse).1 ?_, List.reverse_reverse l⟩
      rw [List.reverse_reverse]
      exact hl
    · rintro ⟨l, hl, rfl⟩
      exact (reverse_mem_pathSet_iff adj x y l).2 hl
  rw [pathCount, pathCount, h, Set.ncard_image_of_injective _ List.reverse_injective]

theorem ncard_avoid_flip (adj : Fin n → Fin n → Prop) (w x y : Fin n) (P : Prop) :
    {l | l ∈ pathSet (fun u v => adj v u) y x ∧ w ∉ l ∧ P}.ncard =
      {l | l ∈ pathSet adj x y ∧ w ∉ l ∧ P}.ncard := by
  have h : {l | l ∈ pathSet (fun u v => adj v u) y x ∧ w ∉ l ∧ P} =
      List.reverse '' {l | l ∈ pathSet adj x y ∧ w ∉ l ∧ P} := by
    ext l
    constructor
    · rintro ⟨hl, hw, hP⟩
      refine ⟨l.reverse, ⟨(reverse_mem_pathSet_iff adj x y l.reverse).1 ?_, ?_, hP⟩,
        List.reverse_reverse l⟩
      · rw [List.reverse_reverse]
        exact hl
      · rw [List.mem_reverse]
        exact hw
    · rintro ⟨l, ⟨hl, hw, hP⟩, rfl⟩
      refine ⟨(reverse_mem_pathSet_iff adj x y l).2 hl, ?_, hP⟩
      rw [List.mem_reverse]
      exact hw
  rw [h, Set.ncard_image_of_injective _ List.reverse_injective]

/-- Last-step form, with the adjacency `z -> y` as a condition inside each term. -/
theorem pathCount_eq_sum_last' (adj : Fin n → Fin n → Prop) (x y : Fin n) (hxy : x ≠ y) :
    pathCount adj x y = ∑ z, {l | l ∈ pathSet adj x z ∧ y ∉ l ∧ adj z y}.ncard := by
  rw [← pathCount_flip, pathCount_eq_sum_first' _ y x hxy.symm]
  exact Finset.sum_congr rfl fun z _ => ncard_avoid_flip adj y x z (adj z y)

/-- Last-step form: for `x` different from `y`, the paths from `x` to `y` are counted by the
in-neighbour `z` of `y` they visit just before `y`, each contributing the paths from `x` to `z`
that avoid `y`. -/
theorem pathCount_eq_sum_last (adj : Fin n → Fin n → Prop) [DecidableRel adj] (x y : Fin n)
    (hxy : x ≠ y) :
    pathCount adj x y =
      ∑ z ∈ Finset.univ.filter (fun z => adj z y), {l | l ∈ pathSet adj x z ∧ y ∉ l}.ncard := by
  rw [pathCount_eq_sum_last' adj x y hxy, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs with h
  · congr 1
    ext l
    exact ⟨fun hl => ⟨hl.1, hl.2.1⟩, fun hl => ⟨hl.1, hl.2, h⟩⟩
  · have hempty : {l | l ∈ pathSet adj x z ∧ y ∉ l ∧ adj z y} = (∅ : Set (List (Fin n))) :=
      Set.eq_empty_of_forall_notMem fun l hl => h hl.2.2
    rw [hempty, Set.ncard_empty]

/-- Relabelling: an equivalence `e` carrying `adj` to `adj'` carries the paths from `x` to `y`
onto the paths from `e x` to `e y`. -/
theorem pathSet_map_equiv (adj adj' : Fin n → Fin n → Prop) (e : Fin n ≃ Fin n)
    (he : ∀ i j, adj' (e i) (e j) ↔ adj i j) (x y : Fin n) :
    pathSet adj' (e x) (e y) = List.map e '' pathSet adj x y := by
  ext l
  constructor
  · rintro ⟨hnd, hch, hh, hlast⟩
    refine ⟨l.map e.symm, ⟨hnd.map e.symm.injective, ?_, ?_, ?_⟩, ?_⟩
    · rw [List.isChain_map]
      exact hch.imp fun a b hab => (he _ _).1 (by simpa using hab)
    · rw [List.head?_map, hh]
      simp
    · rw [List.getLast?_map, hlast]
      simp
    · simp
  · rintro ⟨l, ⟨hnd, hch, hh, hlast⟩, rfl⟩
    refine ⟨hnd.map e.injective, ?_, ?_, ?_⟩
    · rw [List.isChain_map]
      exact hch.imp fun a b hab => (he a b).2 hab
    · rw [List.head?_map, hh]
      rfl
    · rw [List.getLast?_map, hlast]
      rfl

theorem pathCount_map_equiv (adj adj' : Fin n → Fin n → Prop) (e : Fin n ≃ Fin n)
    (he : ∀ i j, adj' (e i) (e j) ↔ adj i j) (x y : Fin n) :
    pathCount adj' (e x) (e y) = pathCount adj x y := by
  rw [pathCount, pathCount, pathSet_map_equiv adj adj' e he x y,
    Set.ncard_image_of_injective _ (List.map_injective_iff.2 e.injective)]

/-- Path counts are invariant under an automorphism of the digraph. -/
theorem pathCount_automorphism (adj : Fin n → Fin n → Prop) (e : Fin n ≃ Fin n)
    (he : ∀ i j, adj (e i) (e j) ↔ adj i j) (x y : Fin n) :
    pathCount adj (e x) (e y) = pathCount adj x y :=
  pathCount_map_equiv adj adj e he x y

end OMA.AdamBridge

/-!
# Adam's conjecture for tournaments of arc-connectivity three (Reid's conjecture): interfaces

This file only fixes statements. The target is `ReidThree`. It is proved from four lemmas, each
stated here as a `Prop`:

* `CutStmt`   (cut lemma),
* `P4Stmt`    (the path-shaped cut `C -> A`, `D -> A`, `D -> B`),
* `TransStmt` (a vertex of outdegree three with transitive out-neighbourhood),
* `CycStmt`   (a vertex of outdegree three with cyclic out-neighbourhood).

Conventions. `adj a b` is the arc `a -> b`. `pathCount adj x y` is the number of simple directed
paths from `x` to `y` (from `OMAReid.Bridge`). By `OMA.AdamBridge.decrease_of_paths`, reversing an
arc `a -> b` with `pathCount adj a b <= pathCount adj b a` strictly decreases the number of cycles.
A cut is given by a vertex set `X`; a backward arc is an arc `y -> x` with `y` outside `X` and `x`
in `X`.
-/

namespace OMA.Reid

open OMA.S_opg_adams_conjecture OMA.AdamBridge

/-- The arcs leaving the vertex set `S`. -/
def outArcs {n : ℕ} (adj : Fin n → Fin n → Prop) (S : Finset (Fin n)) : Set (Fin n × Fin n) :=
  {p | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}

/-- Target: a tournament in which every nonempty proper vertex set has at least three outgoing
arcs and some such set has exactly three (arc-connectivity three) has an arc whose reversal
decreases the number of directed cycles. -/
def ReidThree : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) →
    (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 3 ≤ (outArcs adj S).ncard) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧ (outArcs adj S).ncard = 3) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

/-- Cut lemma. Hypotheses, in order: (H0) there is a backward arc; (H1) every vertex outside `X`
has at most one out-neighbour in `X`; (H2) every head of a backward arc has an out-neighbour in
`X`; (H3) no vertex of `X` receives three backward arcs, or all backward arcs have the same head.
Conclusion: some backward arc `y -> x` has at most as many paths from `y` to `x` as from `x` to
`y`. -/
def CutStmt : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) →
    (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) → ∀ X : Finset (Fin n),
    (∃ y x, y ∉ X ∧ x ∈ X ∧ adj y x) →
    (∀ y x x', y ∉ X → x ∈ X → x' ∈ X → adj y x → adj y x' → x = x') →
    (∀ y x, y ∉ X → x ∈ X → adj y x → ∃ w, w ∈ X ∧ adj x w) →
    ((∀ x y1 y2 y3, x ∈ X → y1 ∉ X → y2 ∉ X → y3 ∉ X → adj y1 x → adj y2 x → adj y3 x →
        y1 = y2 ∨ y1 = y3 ∨ y2 = y3) ∨
      (∀ y x y' x', y ∉ X → x ∈ X → y' ∉ X → x' ∈ X → adj y x → adj y' x' → x = x')) →
    ∃ y x, y ∉ X ∧ x ∈ X ∧ adj y x ∧ pathCount adj y x ≤ pathCount adj x y

/-- The path-shaped cut: the backward arcs are exactly `C -> A`, `D -> A`, `D -> B`. -/
def P4Stmt : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) →
    (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) → ∀ (X : Finset (Fin n)) (A B C D : Fin n),
    A ∈ X → B ∈ X → C ∉ X → D ∉ X → A ≠ B → C ≠ D →
    (∀ y x, y ∉ X → x ∈ X →
      (adj y x ↔ (y = C ∧ x = A) ∨ (y = D ∧ x = A) ∨ (y = D ∧ x = B))) →
    (∃ w, w ∈ X ∧ w ≠ B ∧ adj A w) →
    (adj A B → ∃ w, w ∈ X ∧ adj B w) →
    pathCount adj C A ≤ pathCount adj A C ∨ pathCount adj D B ≤ pathCount adj B D

/-- A vertex `v` whose out-neighbours are exactly `s`, `a`, `b`, where `s` beats `a` and `b` and
has a further out-neighbour. -/
def TransStmt : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) →
    (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) → ∀ (v s a b : Fin n),
    s ≠ a → s ≠ b → a ≠ b →
    (∀ x, adj v x ↔ x = s ∨ x = a ∨ x = b) →
    adj s a → adj s b →
    (∃ z, z ≠ v ∧ z ≠ s ∧ z ≠ a ∧ z ≠ b ∧ adj s z) →
    pathCount adj v s ≤ pathCount adj s v

/-- A vertex `v` whose out-neighbours are exactly `s0`, `s1`, `s2`, which form a directed
triangle, each of them having two out-neighbours outside the triangle. -/
def CycStmt : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) →
    (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) → ∀ (v s0 s1 s2 : Fin n),
    (∀ x, adj v x ↔ x = s0 ∨ x = s1 ∨ x = s2) →
    adj s0 s1 → adj s1 s2 → adj s2 s0 →
    (∀ s, s = s0 ∨ s = s1 ∨ s = s2 → ∃ p q, p ≠ q ∧ adj s p ∧ adj s q ∧
      p ≠ s0 ∧ p ≠ s1 ∧ p ≠ s2 ∧ q ≠ s0 ∧ q ≠ s1 ∧ q ≠ s2) →
    pathCount adj v s0 ≤ pathCount adj s0 v ∨ pathCount adj v s1 ≤ pathCount adj s1 v ∨
      pathCount adj v s2 ≤ pathCount adj s2 v

end OMA.Reid

/-!
# Assembly: the four lemmas imply `ReidThree`

Take a set `S` with exactly three outgoing arcs. If `S` is a singleton, its vertex has outdegree
three and `TransStmt` or `CycStmt` applies. If the complement of `S` is a singleton, the same
argument applies to the converse tournament. Otherwise both sides have two vertices, and the shape
of the three arcs decides between `CutStmt` (tails distinct), `CutStmt` for the converse (heads
distinct) and `P4Stmt`.
-/

namespace OMA.Reid.Asm

open OMA.S_opg_adams_conjecture OMA.AdamBridge OMA.Reid

variable {n : ℕ}

/-- Some arc `a -> b` has at most as many paths from `a` to `b` as from `b` to `a`. -/
def Good (adj : Fin n → Fin n → Prop) : Prop :=
  ∃ a b, adj a b ∧ pathCount adj a b ≤ pathCount adj b a

/-- Every nonempty proper vertex set has at least three outgoing arcs. -/
def CutCond (adj : Fin n → Fin n → Prop) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 3 ≤ (outArcs adj S).ncard

/-! ## Tournament facts -/

theorem ne_of_adj {adj : Fin n → Fin n → Prop} (hirr : ∀ i, ¬ adj i i) {a b : Fin n}
    (h : adj a b) : a ≠ b := by
  rintro rfl
  exact hirr a h

theorem not_adj_of_adj {adj : Fin n → Fin n → Prop} (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) {a b : Fin n} (h : adj a b) : ¬ adj b a :=
  (htour a b (ne_of_adj hirr h)).1 h

theorem adj_or_adj {adj : Fin n → Fin n → Prop}
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) {a b : Fin n} (h : a ≠ b) :
    adj a b ∨ adj b a := by
  by_cases hab : adj a b
  · exact Or.inl hab
  · exact Or.inr ((htour b a h.symm).2 hab)

/-! ## The converse tournament -/

theorem tour_flip {adj : Fin n → Fin n → Prop} (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) :
    ∀ i j, i ≠ j → ((fun u v => adj v u) i j ↔ ¬ (fun u v => adj v u) j i) :=
  fun i j h => htour j i h.symm

theorem good_flip {adj : Fin n → Fin n → Prop} (h : Good (fun u v => adj v u)) : Good adj := by
  obtain ⟨a, b, hab, hle⟩ := h
  refine ⟨b, a, hab, ?_⟩
  rw [pathCount_flip adj b a, pathCount_flip adj a b] at hle
  exact hle

theorem mem_outArcs_flip (adj : Fin n → Fin n → Prop) (T : Finset (Fin n)) (e : Fin n × Fin n) :
    e ∈ outArcs (fun u v => adj v u) T ↔ e.swap ∈ outArcs adj Tᶜ := by
  obtain ⟨a, b⟩ := e
  show (a ∈ T ∧ b ∉ T ∧ adj b a) ↔ (b ∈ Tᶜ ∧ a ∉ Tᶜ ∧ adj b a)
  rw [Finset.mem_compl, Finset.mem_compl, not_not]
  tauto

theorem outArcs_flip (adj : Fin n → Fin n → Prop) (T : Finset (Fin n)) :
    outArcs (fun u v => adj v u) T = Prod.swap '' outArcs adj Tᶜ := by
  ext e
  rw [mem_outArcs_flip, Set.mem_image]
  constructor
  · intro h
    exact ⟨e.swap, h, Prod.swap_swap e⟩
  · rintro ⟨f, hf, rfl⟩
    rw [Prod.swap_swap]
    exact hf

theorem ncard_outArcs_flip (adj : Fin n → Fin n → Prop) (T : Finset (Fin n)) :
    (outArcs (fun u v => adj v u) T).ncard = (outArcs adj Tᶜ).ncard := by
  rw [outArcs_flip, Set.ncard_image_of_injective _ Prod.swap_injective]

theorem cutCond_flip {adj : Fin n → Fin n → Prop} (hcut : CutCond adj) :
    CutCond (fun u v => adj v u) := by
  intro T hT hTu
  rw [ncard_outArcs_flip]
  have hne : Tᶜ.Nonempty := by
    by_contra h
    apply hTu
    ext x
    simp only [Finset.mem_univ, iff_true]
    by_contra hx
    exact h ⟨x, Finset.mem_compl.2 hx⟩
  exact hcut _ hne ((Finset.compl_ne_univ_iff_nonempty T).2 hT)

/-! ## Small finite facts -/

theorem ncard_le_three_of_mem {α : Type*} {s : Set α} {a b c : α}
    (h : ∀ e, e ∈ s ↔ e = a ∨ e = b ∨ e = c) : s.ncard ≤ 3 := by
  have hs : s = {a, b, c} := by
    ext e
    rw [h]
    simp
  rw [hs]
  have h1 := Set.ncard_insert_le a ({b, c} : Set α)
  have h2 := Set.ncard_insert_le b ({c} : Set α)
  rw [Set.ncard_singleton] at h2
  omega

theorem one_avoid {α : Type*} {p q r : α} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (t u : α) :
    ∃ z, (z = p ∨ z = q ∨ z = r) ∧ z ≠ t ∧ z ≠ u := by
  by_cases hp : p ≠ t ∧ p ≠ u
  · exact ⟨p, Or.inl rfl, hp⟩
  by_cases hq : q ≠ t ∧ q ≠ u
  · exact ⟨q, Or.inr (Or.inl rfl), hq⟩
  refine ⟨r, Or.inr (Or.inr rfl), ?_, ?_⟩
  · rintro rfl
    grind
  · rintro rfl
    grind

theorem two_avoid {α : Type*} {p q r : α} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (t : α) :
    ∃ a b, a ≠ b ∧ (a = p ∨ a = q ∨ a = r) ∧ (b = p ∨ b = q ∨ b = r) ∧ a ≠ t ∧ b ≠ t := by
  by_cases hp : p = t
  · subst hp
    exact ⟨q, r, hqr, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hpq.symm, hpr.symm⟩
  by_cases hq : q = t
  · subst hq
    exact ⟨p, r, hpr, Or.inl rfl, Or.inr (Or.inr rfl), hpq, hqr.symm⟩
  exact ⟨p, q, hpq, Or.inl rfl, Or.inr (Or.inl rfl), hp, hq⟩

/-! ## Local degree inequalities from the cut condition -/

theorem insert_ne_univ {S : Finset (Fin n)} {x : Fin n} (hbig : ∃ x', x' ∉ S ∧ x' ≠ x) :
    insert x S ≠ Finset.univ := by
  obtain ⟨x', hx', hx'x⟩ := hbig
  intro h
  have hm : x' ∈ insert x S := h ▸ Finset.mem_univ x'
  rcases Finset.mem_insert.1 hm with h1 | h1
  · exact hx'x h1
  · exact hx' h1

/-- A vertex outside `S` receiving an arc from `S` has an out-neighbour outside `S`. -/
theorem out_nbr_one {adj : Fin n → Fin n → Prop} (hcut : CutCond adj) {S : Finset (Fin n)}
    (h3 : (outArcs adj S).ncard ≤ 3) {x y : Fin n} (hx : x ∉ S)
    (hbig : ∃ x', x' ∉ S ∧ x' ≠ x) (hy : y ∈ S) (hyx : adj y x) :
    ∃ w, w ∉ S ∧ adj x w := by
  by_contra hno
  push Not at hno
  have h4 := hcut _ (Finset.insert_nonempty x S) (insert_ne_univ hbig)
  have hsub : outArcs adj (insert x S) ⊆ outArcs adj S \ {(y, x)} := by
    rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
    rw [Finset.mem_insert, not_or] at hb
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact absurd hab (hno b hb.2)
    · refine ⟨⟨ha, hb.2, hab⟩, ?_⟩
      intro h
      rw [Set.mem_singleton_iff, Prod.mk.injEq] at h
      exact hb.1 h.2
  have hmem : (y, x) ∈ outArcs adj S := ⟨hy, hx, hyx⟩
  have h5 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h6 := Set.ncard_sdiff_singleton_add_one hmem (Set.toFinite _)
  omega

/-- A vertex outside `S` receiving two arcs from `S` has an out-neighbour outside `S` other than
any given vertex `b`. -/
theorem out_nbr_two {adj : Fin n → Fin n → Prop} (hcut : CutCond adj) {S : Finset (Fin n)}
    (h3 : (outArcs adj S).ncard ≤ 3) {x y y' : Fin n} (hx : x ∉ S)
    (hbig : ∃ x', x' ∉ S ∧ x' ≠ x) (hy : y ∈ S) (hy' : y' ∈ S) (hyy' : y ≠ y')
    (hyx : adj y x) (hy'x : adj y' x) (b : Fin n) :
    ∃ w, w ∉ S ∧ w ≠ b ∧ adj x w := by
  by_contra hno
  push Not at hno
  have h4 := hcut _ (Finset.insert_nonempty x S) (insert_ne_univ hbig)
  have hsub : outArcs adj (insert x S) ⊆ (outArcs adj S \ {(y, x)}) \ {(y', x)} ∪ {(x, b)} := by
    rintro ⟨a, c⟩ ⟨ha, hc, hac⟩
    rw [Finset.mem_insert, not_or] at hc
    rcases Finset.mem_insert.1 ha with rfl | ha
    · right
      have hcb : c = b := by
        by_contra hcb
        exact hno c hc.2 hcb hac
      rw [Set.mem_singleton_iff, hcb]
    · left
      refine ⟨⟨⟨ha, hc.2, hac⟩, ?_⟩, ?_⟩
      · intro h
        rw [Set.mem_singleton_iff, Prod.mk.injEq] at h
        exact hc.1 h.2
      · intro h
        rw [Set.mem_singleton_iff, Prod.mk.injEq] at h
        exact hc.1 h.2
  have hmem : (y, x) ∈ outArcs adj S := ⟨hy, hx, hyx⟩
  have hmem' : (y', x) ∈ outArcs adj S \ {(y, x)} := by
    refine ⟨⟨hy', hx, hy'x⟩, ?_⟩
    intro h
    rw [Set.mem_singleton_iff, Prod.mk.injEq] at h
    exact hyy' h.1.symm
  have h5 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h6 := Set.ncard_sdiff_singleton_add_one hmem (Set.toFinite _)
  have h7 := Set.ncard_sdiff_singleton_add_one hmem' (Set.toFinite _)
  have h8 := Set.ncard_union_le ((outArcs adj S \ {(y, x)}) \ {(y', x)}) {(x, b)}
  rw [Set.ncard_singleton] at h8
  omega

/-- A vertex `s` (with some other vertex around) has three distinct out-neighbours. -/
theorem three_out {adj : Fin n → Fin n → Prop} (hcut : CutCond adj) (s : Fin n)
    (hu : ∃ u, u ≠ s) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ adj s a ∧ adj s b ∧ adj s c := by
  have hnu : ({s} : Finset (Fin n)) ≠ Finset.univ := by
    obtain ⟨u, hu⟩ := hu
    intro h
    have hm : u ∈ ({s} : Finset (Fin n)) := h ▸ Finset.mem_univ u
    exact hu (Finset.mem_singleton.1 hm)
  have h3 := hcut {s} (Finset.singleton_nonempty s) hnu
  obtain ⟨⟨a1, a⟩, ⟨b1, b⟩, ⟨c1, c⟩, ⟨ha1, -, ha⟩, ⟨hb1, -, hb⟩, ⟨hc1, -, hc⟩, hab, hac, hbc⟩ :=
    (Set.two_lt_ncard_iff (s := outArcs adj {s}) (Set.toFinite _)).1 (by omega)
  dsimp only at ha1 hb1 hc1 ha hb hc
  rw [Finset.mem_singleton] at ha1 hb1 hc1
  subst a1 b1 c1
  refine ⟨a, b, c, ?_, ?_, ?_, ha, hb, hc⟩
  · rintro rfl
    exact hab rfl
  · rintro rfl
    exact hac rfl
  · rintro rfl
    exact hbc rfl

/-! ## Singleton cut -/

section Single

variable {adj : Fin n → Fin n → Prop} (hirr : ∀ i, ¬ adj i i)
  (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (hcut : CutCond adj)
include hirr htour hcut

theorem trans_case (hT : TransStmt) (v s a b : Fin n) (hsa : s ≠ a) (hsb : s ≠ b) (hab : a ≠ b)
    (hout : ∀ x, adj v x ↔ x = s ∨ x = a ∨ x = b) (has : adj s a) (hbs : adj s b) :
    Good adj := by
  have hvs : adj v s := (hout s).2 (Or.inl rfl)
  obtain ⟨p, q, r, hpq, hpr, hqr, hp, hq, hr⟩ := three_out hcut s ⟨v, ne_of_adj hirr hvs⟩
  obtain ⟨z, hz, hza, hzb⟩ := one_avoid hpq hpr hqr a b
  have hsz : adj s z := by
    rcases hz with rfl | rfl | rfl <;> assumption
  refine ⟨v, s, hvs, hT n adj hirr htour v s a b hsa hsb hab hout has hbs ⟨z, ?_, ?_, hza, hzb, hsz⟩⟩
  · rintro rfl
    exact not_adj_of_adj hirr htour hvs hsz
  · rintro rfl
    exact hirr _ hsz

theorem cyc_cond (v s t r : Fin n) (_hst : adj s t) (hrs : adj r s) (hvs : adj v s) :
    ∃ p q, p ≠ q ∧ adj s p ∧ adj s q ∧ p ≠ s ∧ p ≠ t ∧ p ≠ r ∧ q ≠ s ∧ q ≠ t ∧ q ≠ r := by
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ := three_out hcut s ⟨v, ne_of_adj hirr hvs⟩
  obtain ⟨p, q, hpq, hp, hq, hpt, hqt⟩ := two_avoid hab hac hbc t
  have hsp : adj s p := by
    rcases hp with rfl | rfl | rfl <;> assumption
  have hsq : adj s q := by
    rcases hq with rfl | rfl | rfl <;> assumption
  refine ⟨p, q, hpq, hsp, hsq, ne_of_adj hirr hsp |>.symm, hpt, ?_, ne_of_adj hirr hsq |>.symm,
    hqt, ?_⟩
  · rintro rfl
    exact not_adj_of_adj hirr htour hrs hsp
  · rintro rfl
    exact not_adj_of_adj hirr htour hrs hsq

theorem cyc_case (hY : CycStmt) (v s0 s1 s2 : Fin n)
    (hout : ∀ x, adj v x ↔ x = s0 ∨ x = s1 ∨ x = s2)
    (h01 : adj s0 s1) (h12 : adj s1 s2) (h20 : adj s2 s0) : Good adj := by
  have hv0 : adj v s0 := (hout s0).2 (Or.inl rfl)
  have hv1 : adj v s1 := (hout s1).2 (Or.inr (Or.inl rfl))
  have hv2 : adj v s2 := (hout s2).2 (Or.inr (Or.inr rfl))
  have hcond : ∀ s, s = s0 ∨ s = s1 ∨ s = s2 → ∃ p q, p ≠ q ∧ adj s p ∧ adj s q ∧
      p ≠ s0 ∧ p ≠ s1 ∧ p ≠ s2 ∧ q ≠ s0 ∧ q ≠ s1 ∧ q ≠ s2 := by
    intro s hs
    rcases hs with hs | hs | hs <;> rw [hs]
    · obtain ⟨p, q, hpq, hp, hq, h1, h2, h3, h4, h5, h6⟩ :=
        cyc_cond hirr htour hcut v s0 s1 s2 h01 h20 hv0
      exact ⟨p, q, hpq, hp, hq, h1, h2, h3, h4, h5, h6⟩
    · obtain ⟨p, q, hpq, hp, hq, h1, h2, h3, h4, h5, h6⟩ :=
        cyc_cond hirr htour hcut v s1 s2 s0 h12 h01 hv1
      exact ⟨p, q, hpq, hp, hq, h3, h1, h2, h6, h4, h5⟩
    · obtain ⟨p, q, hpq, hp, hq, h1, h2, h3, h4, h5, h6⟩ :=
        cyc_cond hirr htour hcut v s2 s0 s1 h20 h12 hv2
      exact ⟨p, q, hpq, hp, hq, h2, h3, h1, h5, h6, h4⟩
  rcases hY n adj hirr htour v s0 s1 s2 hout h01 h12 h20 hcond with h | h | h
  · exact ⟨v, s0, hv0, h⟩
  · exact ⟨v, s1, hv1, h⟩
  · exact ⟨v, s2, hv2, h⟩

/-- A singleton cut with exactly three outgoing arcs. -/
theorem single (hT : TransStmt) (hY : CycStmt) (v : Fin n)
    (h3 : (outArcs adj {v}).ncard = 3) : Good adj := by
  obtain ⟨⟨a0, s0⟩, ⟨a1, s1⟩, ⟨a2, s2⟩, h01, h02, h12, heq⟩ := Set.ncard_eq_three.1 h3
  have m0 : (a0, s0) ∈ outArcs adj {v} := by
    rw [heq]
    simp
  have m1 : (a1, s1) ∈ outArcs adj {v} := by
    rw [heq]
    simp
  have m2 : (a2, s2) ∈ outArcs adj {v} := by
    rw [heq]
    simp
  obtain ⟨ha0, -, -⟩ := m0
  obtain ⟨ha1, -, -⟩ := m1
  obtain ⟨ha2, -, -⟩ := m2
  have e0 : a0 = v := Finset.mem_singleton.1 ha0
  have e1 : a1 = v := Finset.mem_singleton.1 ha1
  have e2 : a2 = v := Finset.mem_singleton.1 ha2
  subst a0 a1 a2
  have hout : ∀ x, adj v x ↔ x = s0 ∨ x = s1 ∨ x = s2 := by
    intro x
    constructor
    · intro h
      have hm : (v, x) ∈ outArcs adj {v} := by
        refine ⟨Finset.mem_singleton_self v, ?_, h⟩
        rw [Finset.mem_singleton]
        exact (ne_of_adj hirr h).symm
      rw [heq] at hm
      simpa using hm
    · intro h
      have hm : (v, x) ∈ outArcs adj {v} := by
        rw [heq]
        rcases h with rfl | rfl | rfl <;> simp
      exact hm.2.2
  have d01 : s0 ≠ s1 := fun h => h01 (by rw [h])
  have d02 : s0 ≠ s2 := fun h => h02 (by rw [h])
  have d12 : s1 ≠ s2 := fun h => h12 (by rw [h])
  rcases adj_or_adj htour d01 with c01 | c10 <;>
  rcases adj_or_adj htour d02 with c02 | c20 <;>
  rcases adj_or_adj htour d12 with c12 | c21
  · exact trans_case hirr htour hcut hT v s0 s1 s2 d01 d02 d12 hout c01 c02
  · exact trans_case hirr htour hcut hT v s0 s1 s2 d01 d02 d12 hout c01 c02
  · exact cyc_case hirr htour hcut hY v s0 s1 s2 hout c01 c12 c20
  · exact trans_case hirr htour hcut hT v s2 s0 s1 d02.symm d12.symm d01
      (fun x => by rw [hout]; tauto) c20 c21
  · exact trans_case hirr htour hcut hT v s1 s0 s2 d01.symm d12 d02
      (fun x => by rw [hout]; tauto) c10 c12
  · exact cyc_case hirr htour hcut hY v s0 s2 s1 (fun x => by rw [hout]; tauto) c02 c21 c10
  · exact trans_case hirr htour hcut hT v s1 s0 s2 d01.symm d12 d02
      (fun x => by rw [hout]; tauto) c10 c12
  · exact trans_case hirr htour hcut hT v s2 s0 s1 d02.symm d12.symm d01
      (fun x => by rw [hout]; tauto) c20 c21

end Single

/-! ## Both sides with two vertices -/

section Big

variable {adj : Fin n → Fin n → Prop} (hirr : ∀ i, ¬ adj i i)
  (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (hcut : CutCond adj)
include hirr htour hcut

/-- Three outgoing arcs with pairwise distinct tails: the cut lemma for `X` the complement. -/
theorem tails_case (hC : CutStmt) {S : Finset (Fin n)} (hX : ∀ x, x ∉ S → ∃ x', x' ∉ S ∧ x' ≠ x)
    {y1 x1 y2 x2 y3 x3 : Fin n}
    (hmem : ∀ e, e ∈ outArcs adj S ↔ e = (y1, x1) ∨ e = (y2, x2) ∨ e = (y3, x3))
    (t12 : y1 ≠ y2) (t13 : y1 ≠ y3) (t23 : y2 ≠ y3) : Good adj := by
  have h3 := ncard_le_three_of_mem hmem
  have harc : ∀ y x, y ∈ S → x ∉ S → adj y x →
      (y = y1 ∧ x = x1) ∨ (y = y2 ∧ x = x2) ∨ (y = y3 ∧ x = x3) := by
    intro y x hy hx hyx
    have h := (hmem (y, x)).1 ⟨hy, hx, hyx⟩
    simpa only [Prod.mk.injEq] using h
  have m1 : (y1, x1) ∈ outArcs adj S := (hmem _).2 (Or.inl rfl)
  have H0 : ∃ y x, y ∉ Sᶜ ∧ x ∈ Sᶜ ∧ adj y x := by
    refine ⟨y1, x1, ?_, ?_, m1.2.2⟩
    · rw [Finset.mem_compl, not_not]
      exact m1.1
    · rw [Finset.mem_compl]
      exact m1.2.1
  have H1 : ∀ y x x', y ∉ Sᶜ → x ∈ Sᶜ → x' ∈ Sᶜ → adj y x → adj y x' → x = x' := by
    intro y x x' hy hx hx' h1 h2
    rw [Finset.mem_compl, not_not] at hy
    rw [Finset.mem_compl] at hx hx'
    have k1 := harc y x hy hx h1
    have k2 := harc y x' hy hx' h2
    grind
  have H2 : ∀ y x, y ∉ Sᶜ → x ∈ Sᶜ → adj y x → ∃ w, w ∈ Sᶜ ∧ adj x w := by
    intro y x hy hx hyx
    rw [Finset.mem_compl, not_not] at hy
    rw [Finset.mem_compl] at hx
    obtain ⟨w, hw, hxw⟩ := out_nbr_one hcut h3 hx (hX x hx) hy hyx
    exact ⟨w, Finset.mem_compl.2 hw, hxw⟩
  have H3 : (∀ x z1 z2 z3, x ∈ Sᶜ → z1 ∉ Sᶜ → z2 ∉ Sᶜ → z3 ∉ Sᶜ → adj z1 x → adj z2 x →
        adj z3 x → z1 = z2 ∨ z1 = z3 ∨ z2 = z3) ∨
      (∀ y x y' x', y ∉ Sᶜ → x ∈ Sᶜ → y' ∉ Sᶜ → x' ∈ Sᶜ → adj y x → adj y' x' → x = x') := by
    by_cases hall : x1 = x2 ∧ x2 = x3
    · right
      intro y x y' x' hy hx hy' hx' h1 h2
      rw [Finset.mem_compl, not_not] at hy hy'
      rw [Finset.mem_compl] at hx hx'
      have k1 := harc y x hy hx h1
      have k2 := harc y' x' hy' hx' h2
      grind
    · left
      intro x z1 z2 z3 hx hz1 hz2 hz3 h1 h2 h3
      rw [Finset.mem_compl, not_not] at hz1 hz2 hz3
      rw [Finset.mem_compl] at hx
      have k1 := harc z1 x hz1 hx h1
      have k2 := harc z2 x hz2 hx h2
      have k3 := harc z3 x hz3 hx h3
      grind
  obtain ⟨y, x, -, -, hyx, hle⟩ := hC n adj hirr htour Sᶜ H0 H1 H2 H3
  exact ⟨y, x, hyx, hle⟩

/-- The path-shaped cut `C -> A`, `D -> A`, `D -> B`. -/
theorem p4_case (hP : P4Stmt) {S : Finset (Fin n)} {A B C D : Fin n} (hAB : A ≠ B) (hCD : C ≠ D)
    (hmem : ∀ e, e ∈ outArcs adj S ↔ e = (C, A) ∨ e = (D, A) ∨ e = (D, B)) : Good adj := by
  have h3 := ncard_le_three_of_mem hmem
  have mCA : (C, A) ∈ outArcs adj S := (hmem _).2 (Or.inl rfl)
  have mDA : (D, A) ∈ outArcs adj S := (hmem _).2 (Or.inr (Or.inl rfl))
  have mDB : (D, B) ∈ outArcs adj S := (hmem _).2 (Or.inr (Or.inr rfl))
  have hiff : ∀ y x, y ∉ Sᶜ → x ∈ Sᶜ →
      (adj y x ↔ (y = C ∧ x = A) ∨ (y = D ∧ x = A) ∨ (y = D ∧ x = B)) := by
    intro y x hy hx
    rw [Finset.mem_compl, not_not] at hy
    rw [Finset.mem_compl] at hx
    have h := hmem (y, x)
    simp only [Prod.mk.injEq] at h
    rw [← h]
    exact ⟨fun hyx => ⟨hy, hx, hyx⟩, fun hm => hm.2.2⟩
  have hw : ∃ w, w ∈ Sᶜ ∧ w ≠ B ∧ adj A w := by
    obtain ⟨w, hw, hwB, hAw⟩ := out_nbr_two hcut h3 mCA.2.1 ⟨B, mDB.2.1, hAB.symm⟩ mCA.1 mDA.1
      hCD mCA.2.2 mDA.2.2 B
    exact ⟨w, Finset.mem_compl.2 hw, hwB, hAw⟩
  have hBw : adj A B → ∃ w, w ∈ Sᶜ ∧ adj B w := by
    intro _
    obtain ⟨w, hw, hBw⟩ := out_nbr_one hcut h3 mDB.2.1 ⟨A, mCA.2.1, hAB⟩ mDB.1 mDB.2.2
    exact ⟨w, Finset.mem_compl.2 hw, hBw⟩
  rcases hP n adj hirr htour Sᶜ A B C D (Finset.mem_compl.2 mCA.2.1) (Finset.mem_compl.2 mDB.2.1)
    (by rw [Finset.mem_compl, not_not]; exact mCA.1) (by rw [Finset.mem_compl, not_not]; exact mDA.1)
    hAB hCD hiff hw hBw with h | h
  · exact ⟨C, A, mCA.2.2, h⟩
  · exact ⟨D, B, mDB.2.2, h⟩

end Big

/-- A tournament satisfying the cut condition with a set having exactly three outgoing arcs has a
good arc. -/
theorem good_of_cut3 (hC : CutStmt) (hP : P4Stmt) (hT : TransStmt) (hY : CycStmt)
    {adj : Fin n → Fin n → Prop} (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (hcut : CutCond adj) (S : Finset (Fin n))
    (h3 : (outArcs adj S).ncard = 3) : Good adj := by
  by_cases hs1 : ∃ v, S = {v}
  · obtain ⟨v, rfl⟩ := hs1
    exact single hirr htour hcut hT hY v h3
  by_cases hs2 : ∃ v, Sᶜ = {v}
  · obtain ⟨v, hv⟩ := hs2
    apply good_flip
    apply single (adj := fun u v => adj v u) hirr (tour_flip htour) (cutCond_flip hcut) hT hY v
    rw [ncard_outArcs_flip, ← hv, compl_compl]
    exact h3
  have hX : ∀ x, x ∉ S → ∃ x', x' ∉ S ∧ x' ≠ x := by
    intro x hx
    by_contra h
    push Not at h
    apply hs2
    refine ⟨x, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_compl.2 hx, ?_⟩⟩
    intro z hz
    exact h z (Finset.mem_compl.1 hz)
  have hY' : ∀ y, y ∈ S → ∃ y', y' ∈ S ∧ y' ≠ y := by
    intro y hy
    by_contra h
    push Not at h
    exact hs1 ⟨y, Finset.eq_singleton_iff_unique_mem.2 ⟨hy, h⟩⟩
  obtain ⟨⟨y1, x1⟩, ⟨y2, x2⟩, ⟨y3, x3⟩, hpq, hpr, hqr, heq⟩ := Set.ncard_eq_three.1 h3
  have hmem : ∀ e, e ∈ outArcs adj S ↔ e = (y1, x1) ∨ e = (y2, x2) ∨ e = (y3, x3) := by
    intro e
    rw [heq]
    simp
  by_cases ht : y1 ≠ y2 ∧ y1 ≠ y3 ∧ y2 ≠ y3
  · exact tails_case hirr htour hcut hC hX hmem ht.1 ht.2.1 ht.2.2
  by_cases hh : x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3
  · apply good_flip
    have hX' : ∀ x, x ∉ Sᶜ → ∃ x', x' ∉ Sᶜ ∧ x' ≠ x := by
      intro x hx
      rw [Finset.mem_compl, not_not] at hx
      obtain ⟨y', hy', hy'x⟩ := hY' x hx
      exact ⟨y', by rw [Finset.mem_compl, not_not]; exact hy', hy'x⟩
    refine tails_case (adj := fun u v => adj v u) hirr (tour_flip htour) (cutCond_flip hcut) hC hX' (y1 := x1) (x1 := y1)
      (y2 := x2) (x2 := y2) (y3 := x3) (x3 := y3) ?_ hh.1 hh.2.1 hh.2.2
    intro e
    rw [mem_outArcs_flip, compl_compl, hmem]
    obtain ⟨a, b⟩ := e
    simp only [Prod.swap_prod_mk]
    constructor <;> rintro (h | h | h) <;> rw [Prod.ext_iff] at h <;> obtain ⟨h1, h2⟩ := h <;>
      simp only at h1 h2 <;> subst a b <;> simp
  have ht' : y1 = y2 ∨ y1 = y3 ∨ y2 = y3 := by
    by_contra hc
    exact ht ⟨fun e => hc (Or.inl e), fun e => hc (Or.inr (Or.inl e)), fun e => hc (Or.inr (Or.inr e))⟩
  have hh' : x1 = x2 ∨ x1 = x3 ∨ x2 = x3 := by
    by_contra hc
    exact hh ⟨fun e => hc (Or.inl e), fun e => hc (Or.inr (Or.inl e)), fun e => hc (Or.inr (Or.inr e))⟩
  rcases ht' with h | h | h <;> rcases hh' with g | g | g
  · exact (hpq (by rw [h, g])).elim
  · exact p4_case hirr htour hcut hP (A := x1) (B := x2) (C := y3) (D := y1)
      (fun e => hpq (by rw [h, e])) (fun e => hpr (by rw [e, g]))
      (fun e => by rw [hmem, ← h, ← g]; constructor <;> rintro (rfl | rfl | rfl) <;> simp)
  · exact p4_case hirr htour hcut hP (A := x2) (B := x1) (C := y3) (D := y1)
      (fun e => hpq (by rw [h, e])) (fun e => hqr (by rw [← h, e, g]))
      (fun e => by rw [hmem, ← h, ← g]; constructor <;> rintro (rfl | rfl | rfl) <;> simp)
  · exact p4_case hirr htour hcut hP (A := x1) (B := x3) (C := y2) (D := y1)
      (fun e => hpr (by rw [h, e])) (fun e => hpq (by rw [e, g]))
      (fun e => by rw [hmem, ← h, ← g]; constructor <;> rintro (rfl | rfl | rfl) <;> simp)
  · exact (hpr (by rw [h, g])).elim
  · exact p4_case hirr htour hcut hP (A := x3) (B := x1) (C := y2) (D := y1)
      (fun e => hpr (by rw [h, e])) (fun e => hqr (by rw [e, ← h, g]))
      (fun e => by rw [hmem, ← h, ← g]; constructor <;> rintro (rfl | rfl | rfl) <;> simp)
  · exact p4_case hirr htour hcut hP (A := x2) (B := x3) (C := y1) (D := y2)
      (fun e => hqr (by rw [h, e])) (fun e => hpq (by rw [e, g]))
      (fun e => by rw [hmem, ← h, ← g])
  · exact p4_case hirr htour hcut hP (A := x3) (B := x2) (C := y1) (D := y2)
      (fun e => hqr (by rw [h, e])) (fun e => hpr (by rw [e, g, h]))
      (fun e => by rw [hmem, ← h, ← g]; constructor <;> rintro (rfl | rfl | rfl) <;> simp)
  · exact (hqr (by rw [h, g])).elim

end OMA.Reid.Asm

/-- Lemma ASM: the cut lemma, the P4 lemma, the transitive lemma and the cyclic lemma together
imply Adam's conjecture for tournaments of arc-connectivity three. -/
theorem OMA.Reid.reidThree_of_lemmas : OMA.Reid.CutStmt → OMA.Reid.P4Stmt → OMA.Reid.TransStmt →
    OMA.Reid.CycStmt → OMA.Reid.ReidThree := by
  intro hC hP hT hY n adj hirr htour hcut hS
  obtain ⟨S, -, -, h3⟩ := hS
  obtain ⟨a, b, hab, hle⟩ := OMA.Reid.Asm.good_of_cut3 hC hP hT hY hirr htour hcut S h3
  exact ⟨a, b, hab, OMA.AdamBridge.decrease_of_paths adj hirr htour a b hab hle⟩

/-!
# Cut lemma, part A: list splitting, the map `phi`, and the shape of a path

For a path `π` from the tail `y` of a backward arc to its head `x`, write `π = A ++ S` with `S`
the longest suffix inside `X`. The map `phi` sends `π` to a path from the head of `S` back to
the last vertex of `A` (spec section 3).
-/

namespace OMA.Reid.Cut

open OMA.AdamBridge

variable {n : ℕ}

/-! ## Splitting off the longest suffix inside `X` -/

/-- `spl X l = (A, S)` with `l = A ++ S`, `S` the longest suffix of `l` inside `X`. -/
def spl (X : Finset (Fin n)) : List (Fin n) → List (Fin n) × List (Fin n)
  | [] => ([], [])
  | a :: l => if (spl X l).1 = [] ∧ a ∈ X then ([], a :: (spl X l).2)
      else (a :: (spl X l).1, (spl X l).2)

theorem spl_append (X : Finset (Fin n)) : ∀ l : List (Fin n), (spl X l).1 ++ (spl X l).2 = l
  | [] => rfl
  | a :: l => by
    have ih := spl_append X l
    by_cases h : (spl X l).1 = [] ∧ a ∈ X
    · simp only [spl, if_pos h]
      rw [h.1, List.nil_append] at ih
      rw [List.nil_append, ih]
    · simp only [spl, if_neg h]
      rw [List.cons_append, ih]

theorem spl_snd (X : Finset (Fin n)) : ∀ l : List (Fin n), ∀ v ∈ (spl X l).2, v ∈ X
  | [] => by simp [spl]
  | a :: l => by
    intro v hv
    by_cases h : (spl X l).1 = [] ∧ a ∈ X
    · simp only [spl, if_pos h, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact h.2
      · exact spl_snd X l v hv
    · simp only [spl, if_neg h] at hv
      exact spl_snd X l v hv

theorem spl_fst (X : Finset (Fin n)) : ∀ l : List (Fin n), ∀ v ∈ (spl X l).1.getLast?, v ∉ X
  | [] => by simp [spl]
  | a :: l => by
    intro v hv
    by_cases h : (spl X l).1 = [] ∧ a ∈ X
    · simp [spl, if_pos h] at hv
    · simp only [spl, if_neg h] at hv
      rcases hL : (spl X l).1 with _ | ⟨b, L⟩
      · rw [hL] at hv
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hv
        subst hv
        exact fun ha => h ⟨hL, ha⟩
      · rw [hL, List.getLast?_cons_cons, ← hL] at hv
        exact spl_fst X l v hv

/-! ## Two list facts -/

/-- A list splits uniquely as an `X`-prefix followed by a part not starting in `X`. -/
theorem head_split_unique (X : Finset (Fin n)) : ∀ (U1 U2 R1 R2 : List (Fin n)),
    (∀ v ∈ U1, v ∈ X) → (∀ v ∈ U2, v ∈ X) → (∀ r ∈ R1.head?, r ∉ X) →
    (∀ r ∈ R2.head?, r ∉ X) → U1 ++ R1 = U2 ++ R2 → U1 = U2 ∧ R1 = R2
  | [], [], _, _, _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], u :: U2, R1, R2, _, h2, hR1, _, h => by
    exfalso
    simp only [List.nil_append, List.cons_append] at h
    subst h
    exact hR1 u rfl (h2 u (by simp))
  | u :: U1, [], R1, R2, h1, _, _, hR2, h => by
    exfalso
    simp only [List.nil_append, List.cons_append] at h
    subst h
    exact hR2 u rfl (h1 u (by simp))
  | u :: U1, u' :: U2, R1, R2, h1, h2, hR1, hR2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨e1, e2⟩ := head_split_unique X U1 U2 R1 R2 (fun v hv => h1 v (by simp [hv]))
      (fun v hv => h2 v (by simp [hv])) hR1 hR2 h
    exact ⟨by rw [e1], e2⟩

/-- A chain starting outside `X` and meeting `X` enters `X` along an arc. -/
theorem first_entry (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) :
    ∀ l : List (Fin n), l.IsChain adj → (∀ r ∈ l.head?, r ∉ X) → ∀ v ∈ l, v ∈ X →
      ∃ a b, a ∉ X ∧ b ∈ X ∧ adj a b ∧ b ∈ l
  | [], _, _, v, hv, _ => by simp at hv
  | [a], _, hh, v, hv, hvX => by
    simp only [List.mem_singleton] at hv
    subst hv
    exact absurd hvX (hh v rfl)
  | a :: b :: l, hc, hh, v, hv, hvX => by
    rw [List.isChain_cons_cons] at hc
    have ha : a ∉ X := hh a rfl
    by_cases hb : b ∈ X
    · exact ⟨a, b, ha, hb, hc.1, by simp⟩
    · have hv' : v ∈ b :: l := by
        rcases List.mem_cons.1 hv with rfl | h
        · exact absurd hvX ha
        · exact h
      obtain ⟨a', b', h1, h2, h3, h4⟩ := first_entry adj X (b :: l) hc.2
        (fun r hr => by cases hr; exact hb) v hv' hvX
      exact ⟨a', b', h1, h2, h3, List.mem_cons_of_mem _ h4⟩

/-! ## The map `phi` -/

/-- The injection of spec section 3. -/
noncomputable def phi (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (π : List (Fin n)) :
    List (Fin n) :=
  if 2 ≤ (spl X π).2.length then (spl X π).2.dropLast ++ (spl X π).1
  else @dite _ (∃ w, w ∈ X ∧ (∀ v ∈ (spl X π).2, adj v w) ∧ w ∉ π) (Classical.propDecidable _)
    (fun hw => (spl X π).2 ++ Classical.choose hw :: (spl X π).1)
    (fun _ => (spl X π).2 ++ (spl X π).1.tail)

theorem phi_eq1 (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (π : List (Fin n))
    (h : 2 ≤ (spl X π).2.length) : phi adj X π = (spl X π).2.dropLast ++ (spl X π).1 := by
  unfold phi
  rw [if_pos h]

theorem phi_eq2 (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (π : List (Fin n))
    (h : ¬ 2 ≤ (spl X π).2.length)
    (hw : ∃ w, w ∈ X ∧ (∀ v ∈ (spl X π).2, adj v w) ∧ w ∉ π) :
    ∃ w, w ∈ X ∧ (∀ v ∈ (spl X π).2, adj v w) ∧ w ∉ π ∧
      phi adj X π = (spl X π).2 ++ w :: (spl X π).1 := by
  refine ⟨Classical.choose hw, (Classical.choose_spec hw).1, (Classical.choose_spec hw).2.1,
    (Classical.choose_spec hw).2.2, ?_⟩
  unfold phi
  rw [if_neg h, dif_pos hw]

theorem phi_eq3 (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (π : List (Fin n))
    (h : ¬ 2 ≤ (spl X π).2.length)
    (hw : ¬ ∃ w, w ∈ X ∧ (∀ v ∈ (spl X π).2, adj v w) ∧ w ∉ π) :
    phi adj X π = (spl X π).2 ++ (spl X π).1.tail := by
  unfold phi
  rw [if_neg h, dif_neg hw]

end OMA.Reid.Cut

/-!
# Cut lemma, part B: the shape of `phi` on a path, and its image lies in the old paths
-/

namespace OMA.Reid.Cut

open OMA.AdamBridge

variable {n : ℕ}

/-- The paths from the head of a backward arc back to its tail. -/
def OldS (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) : Set (List (Fin n)) :=
  {l | ∃ y x, y ∉ X ∧ x ∈ X ∧ adj y x ∧ l ∈ pathSet adj x y}

/-- No three distinct backward arcs into `x`. -/
def H3a (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (x : Fin n) : Prop :=
  ∀ y1 y2 y3, y1 ∉ X → y2 ∉ X → y3 ∉ X → adj y1 x → adj y2 x → adj y3 x →
    y1 = y2 ∨ y1 = y3 ∨ y2 = y3

/-- The three cases (1), (2a), (2b) of `phi`, in explicit form. -/
def Shape (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (y x : Fin n)
    (π ρ : List (Fin n)) : Prop :=
  (∃ A U u, π = A ++ (u :: U ++ [x]) ∧ A.head? = some y ∧ 2 ≤ A.length ∧
      (∀ v ∈ u :: U, v ∈ X) ∧ ρ = u :: U ++ A) ∨
  (∃ A w, π = A ++ [x] ∧ A.head? = some y ∧ 2 ≤ A.length ∧ w ∈ X ∧ ρ = x :: w :: A) ∨
  (∃ y' A4 yj, π = y :: y' :: (A4 ++ [yj, x]) ∧ ρ = x :: y' :: (A4 ++ [yj]) ∧ y' ∉ X ∧
      yj ∉ X ∧ adj yj x ∧ H3a adj X x ∧ (∀ w ∈ X, adj x w → w ∈ π))

theorem chain_junction {adj : Fin n → Fin n → Prop} {L1 L2 : List (Fin n)} {a b : Fin n}
    (h : (L1 ++ L2).IsChain adj) (ha : L1.getLast? = some a) (hb : L2.head? = some b) :
    adj a b :=
  (List.isChain_append.1 h).2.2 a ha b hb

theorem glast {L L0 : List (Fin n)} {b : Fin n} (h : L = L0 ++ [b]) : L.getLast? = some b := by
  rw [h, List.getLast?_concat]

theorem shape_core (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
    (H1 : ∀ y x x', y ∉ X → x ∈ X → x' ∈ X → adj y x → adj y x' → x = x')
    (H2 : ∀ y x, y ∉ X → x ∈ X → adj y x → ∃ w, w ∈ X ∧ adj x w)
    (H3 : (∀ x y1 y2 y3, x ∈ X → y1 ∉ X → y2 ∉ X → y3 ∉ X → adj y1 x → adj y2 x → adj y3 x →
        y1 = y2 ∨ y1 = y3 ∨ y2 = y3) ∨
      (∀ y x y' x', y ∉ X → x ∈ X → y' ∉ X → x' ∈ X → adj y x → adj y' x' → x = x'))
    {y x : Fin n} (hy : y ∉ X) (hx : x ∈ X) (hyx : adj y x)
    (A S ρ : List (Fin n)) (hπ : A ++ S ∈ pathSet adj y x) (hne : A ++ S ≠ [y, x])
    (hS : ∀ v ∈ S, v ∈ X) (hA : ∀ v ∈ A.getLast?, v ∉ X)
    (e1 : 2 ≤ S.length → ρ = S.dropLast ++ A)
    (e2 : ¬ 2 ≤ S.length → (∃ w, w ∈ X ∧ (∀ v ∈ S, adj v w) ∧ w ∉ A ++ S) →
      ∃ w, w ∈ X ∧ (∀ v ∈ S, adj v w) ∧ w ∉ A ++ S ∧ ρ = S ++ w :: A)
    (e3 : ¬ 2 ≤ S.length → (¬ ∃ w, w ∈ X ∧ (∀ v ∈ S, adj v w) ∧ w ∉ A ++ S) →
      ρ = S ++ A.tail) :
    Shape adj X y x (A ++ S) ρ ∧ ρ ∈ OldS adj X := by
  obtain ⟨hnd, hch, hh, hl⟩ := hπ
  rcases List.eq_nil_or_concat' S with rfl | ⟨U, z, rfl⟩
  · exfalso
    rw [List.append_nil] at hl
    exact hA x hl hx
  have hz : z = x := by
    rw [← List.append_assoc, List.getLast?_concat] at hl
    exact Option.some.inj hl
  subst z
  have hUX : ∀ v ∈ U, v ∈ X := fun v hv => hS v (by simp [hv])
  rcases A with _ | ⟨a, A1⟩
  · exfalso
    have hyU : y ∈ U ++ [x] := List.mem_of_mem_head? (by simpa using hh)
    exact hy (hS y hyU)
  have ha : a = y := by simpa using hh
  subst a
  rcases List.eq_nil_or_concat' A1 with rfl | ⟨A0, yj, rfl⟩
  · exfalso
    rcases U with _ | ⟨u, U'⟩
    · exact hne rfl
    · have hch' := hch
      simp only [List.cons_append, List.nil_append] at hch'
      have hau : adj y u := (List.isChain_cons_cons.1 hch').1
      have hzu := H1 y x u hy hx (hUX u (by simp)) hyx hau
      subst u
      simp at hnd
  have hyj : yj ∉ X := hA yj (glast (L0 := y :: A0) (by simp))
  rcases U with _ | ⟨u, U'⟩
  · -- S = [x]
    simp only [List.nil_append] at hnd hch e2 e3 hS ⊢
    have hlen : ¬ 2 ≤ [x].length := by simp
    have hxL : x ∉ y :: (A0 ++ [yj]) := fun h => (List.nodup_append.1 hnd).2.2 x h x (by simp) rfl
    have hyjx : adj yj x := chain_junction hch (glast (L0 := y :: A0) (by simp)) (by simp)
    by_cases hw : ∃ w, w ∈ X ∧ (∀ v ∈ [x], adj v w) ∧ w ∉ y :: (A0 ++ [yj]) ++ [x]
    · obtain ⟨w, hwX, hwa, hwπ, hρ⟩ := e2 hlen hw
      have hxw : adj x w := hwa x (by simp)
      have hwx : w ≠ x := fun h => hwπ (by simp [h])
      have hwy : adj w y := by
        refine (htour w y (fun h => hy (h ▸ hwX))).2 (fun hyw => hwx ?_)
        exact H1 y w x hy hwX hx hyw hyx
      have hρ' : ρ = x :: w :: y :: (A0 ++ [yj]) := by rw [hρ]; rfl
      refine ⟨Or.inr (Or.inl ⟨y :: (A0 ++ [yj]), w, rfl, rfl, by simp, hwX, hρ'⟩), ?_⟩
      refine ⟨yj, x, hyj, hx, hyjx, ?_⟩
      rw [hρ']
      refine ⟨?_, ?_, rfl, glast (L0 := x :: w :: y :: A0) (by simp)⟩
      · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨fun h => hwπ (List.mem_append_left _ h),
          hnd.of_append_left⟩⟩
        intro h
        rcases List.mem_cons.1 h with h | h
        · exact hwx h.symm
        · exact hxL h
      · exact List.isChain_cons_cons.2 ⟨hxw, List.isChain_cons_cons.2 ⟨hwy,
          (List.isChain_append.1 hch).1⟩⟩
    · have hρ := e3 hlen hw
      have hall : ∀ w ∈ X, adj x w → w ∈ y :: (A0 ++ [yj]) ++ [x] := by
        intro w hwX hxw
        by_contra h
        exact hw ⟨w, hwX, by simpa using hxw, h⟩
      obtain ⟨w0, hw0X, hxw0⟩ := H2 y x hy hx hyx
      have hw0 : w0 ∈ A0 := by
        have h := hall w0 hw0X hxw0
        rcases List.mem_append.1 h with h | h
        · rcases List.mem_cons.1 h with h | h
          · exact absurd (h ▸ hw0X) hy
          · rcases List.mem_append.1 h with h | h
            · exact h
            · exact absurd ((List.mem_singleton.1 h) ▸ hw0X) hyj
        · exact absurd ((List.mem_singleton.1 h) ▸ hxw0) (hirr x)
      rcases A0 with _ | ⟨y', A4⟩
      · simp at hw0
      have hnd1 := List.nodup_cons.1 (show (y :: ((y' :: A4 ++ [yj]) ++ [x])).Nodup from hnd)
      have hch1 : (y :: ((y' :: A4 ++ [yj]) ++ [x])).IsChain adj := hch
      have hL'nd : (y' :: A4 ++ [yj]).Nodup := hnd1.2.of_append_left
      have hxL' : x ∉ y' :: A4 ++ [yj] := fun h => hxL (List.mem_cons_of_mem _ h)
      have hyy' : adj y y' := (List.isChain_cons_cons.1 (show
        (y :: y' :: (A4 ++ [yj] ++ [x])).IsChain adj from hch1)).1
      have hL'ch : (y' :: A4 ++ [yj]).IsChain adj := hch1.tail.left_of_append
      have hy'X : y' ∉ X := by
        intro hy'X
        have := H1 y x y' hy hx hy'X hyx hyy'
        exact hxL' (by simp [this])
      have h3a : H3a adj X x := by
        rcases H3 with H3 | H3
        · exact fun y1 y2 y3 => H3 x y1 y2 y3 hx
        · exfalso
          obtain ⟨a, b, ha, hb, hab, hbL⟩ := first_entry adj X (y :: (y' :: A4 ++ [yj]))
            hch.left_of_append (fun r hr => by cases hr; exact hy) w0
            (List.mem_cons_of_mem _ (List.mem_append_left _ hw0)) hw0X
          have := H3 y x a b hy hx ha hb hyx hab
          subst this
          exact hxL hbL
      have hxy' : adj x y' := by
        refine (htour x y' (fun h => hxL' (by simp [h]))).2 (fun hy'x => ?_)
        have hyy'ne : y ≠ y' := fun h => hnd1.1 (by simp [h])
        have hyyj : y ≠ yj := fun h => hnd1.1 (by simp [h])
        have hy'yj : y' ≠ yj := fun h => (List.nodup_cons.1 hL'nd).1 (by simp [h])
        rcases h3a y y' yj hy hy'X hyj hyx hy'x hyjx with h | h | h
        · exact hyy'ne h
        · exact hyyj h
        · exact hy'yj h
      have hρ' : ρ = x :: y' :: (A4 ++ [yj]) := by rw [hρ]; rfl
      refine ⟨Or.inr (Or.inr ⟨y', A4, yj, by simp, hρ', hy'X, hyj, hyjx, h3a, hall⟩), ?_⟩
      refine ⟨yj, x, hyj, hx, hyjx, ?_⟩
      rw [hρ']
      refine ⟨List.nodup_cons.2 ⟨hxL', hL'nd⟩, List.isChain_cons_cons.2 ⟨hxy', hL'ch⟩, rfl,
        glast (L0 := x :: y' :: A4) (by simp)⟩
  · -- S has length at least two
    have hρ := e1 (by simp only [List.length_cons, List.length_append]; omega)
    rw [List.dropLast_concat] at hρ
    have hu : u ∈ X := hUX u (by simp)
    have hyju : adj yj u := chain_junction hch (glast (L0 := y :: A0) (by simp)) (by simp)
    refine ⟨Or.inl ⟨y :: (A0 ++ [yj]), U', u, rfl, rfl, by simp, hUX, hρ⟩, ?_⟩
    refine ⟨yj, u, hyj, hu, hyju, ?_⟩
    rw [hρ]
    have hn2 := List.nodup_append.1 hnd.of_append_right
    refine ⟨?_, ?_, rfl, glast (L0 := u :: U' ++ y :: A0) (by simp)⟩
    · have h1 : ((y :: (A0 ++ [yj])) ++ (u :: U')).Nodup := by
        rw [← List.append_assoc] at hnd
        exact hnd.of_append_left
      exact List.nodup_append_comm.1 h1
    · refine List.IsChain.append hch.right_of_append.left_of_append hch.left_of_append ?_
      intro z hz b hb
      have hb' : b = y := by simpa [eq_comm] using hb
      subst b
      have hzU : z ∈ u :: U' := List.mem_of_mem_getLast? hz
      have hzX : z ∈ X := hUX z hzU
      have hzx : z ≠ x := hn2.2.2 z hzU x (by simp)
      refine (htour z y (fun h => hy (h ▸ hzX))).2 (fun hyz => hzx ?_)
      exact H1 y z x hy hzX hx hyz hyx

end OMA.Reid.Cut

/-!
# Cut lemma, part C: `phi` is injective and misses the surplus paths
-/

namespace OMA.Reid.Cut

open OMA.AdamBridge

variable {n : ℕ}

theorem shape_phi (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
    (H1 : ∀ y x x', y ∉ X → x ∈ X → x' ∈ X → adj y x → adj y x' → x = x')
    (H2 : ∀ y x, y ∉ X → x ∈ X → adj y x → ∃ w, w ∈ X ∧ adj x w)
    (H3 : (∀ x y1 y2 y3, x ∈ X → y1 ∉ X → y2 ∉ X → y3 ∉ X → adj y1 x → adj y2 x → adj y3 x →
        y1 = y2 ∨ y1 = y3 ∨ y2 = y3) ∨
      (∀ y x y' x', y ∉ X → x ∈ X → y' ∉ X → x' ∈ X → adj y x → adj y' x' → x = x'))
    {y x : Fin n} (hy : y ∉ X) (hx : x ∈ X) (hyx : adj y x) {π : List (Fin n)}
    (hπ : π ∈ pathSet adj y x) (hne : π ≠ [y, x]) :
    Shape adj X y x π (phi adj X π) ∧ phi adj X π ∈ OldS adj X := by
  have h := shape_core adj X hirr htour H1 H2 H3 hy hx hyx (spl X π).1 (spl X π).2 (phi adj X π)
    (by rw [spl_append]; exact hπ) (by rw [spl_append]; exact hne) (spl_snd X π) (spl_fst X π)
    (phi_eq1 adj X π) (by rw [spl_append]; exact phi_eq2 adj X π)
    (by rw [spl_append]; exact phi_eq3 adj X π)
  rw [spl_append] at h
  exact h

theorem head_notin {A : List (Fin n)} {y : Fin n} {X : Finset (Fin n)} (h : A.head? = some y)
    (hy : y ∉ X) : ∀ r ∈ A.head?, r ∉ X := by
  intro r hr
  rw [h] at hr
  cases hr
  exact hy

/-- Two paths with the same image under `phi` are equal (all nine pairs of cases). -/
theorem shape_inj (adj : Fin n → Fin n → Prop) (X : Finset (Fin n))
    (H1 : ∀ y x x', y ∉ X → x ∈ X → x' ∈ X → adj y x → adj y x' → x = x')
    {y1 x1 y2 x2 : Fin n} (hy1 : y1 ∉ X) (hx1 : x1 ∈ X) (hyx1 : adj y1 x1)
    (hy2 : y2 ∉ X) (hx2 : x2 ∈ X) (hyx2 : adj y2 x2) {π1 π2 ρ : List (Fin n)}
    (hπ1 : π1 ∈ pathSet adj y1 x1) (hπ2 : π2 ∈ pathSet adj y2 x2)
    (s1 : Shape adj X y1 x1 π1 ρ) (s2 : Shape adj X y2 x2 π2 ρ) : π1 = π2 := by
  rcases s1 with ⟨A1, U1, u1, e1, h1, l1, X1, r1⟩ | ⟨A1, w1, e1, h1, l1, w1X, r1⟩ |
      ⟨y1', A1, yj1, e1, r1, hy1', hyj1, hyjx1, h3a1, hall1⟩ <;>
    rcases s2 with ⟨A2, U2, u2, e2, h2, l2, X2, r2⟩ | ⟨A2, w2, e2, h2, l2, w2X, r2⟩ |
      ⟨y2', A2, yj2, e2, r2, hy2', hyj2, hyjx2, h3a2, hall2⟩
  · -- (1) and (1)
    rw [r1] at r2
    obtain ⟨hU, hA⟩ := head_split_unique X _ _ _ _ X1 X2 (head_notin h1 hy1) (head_notin h2 hy2) r2
    subst hA
    have hyy : y1 = y2 := Option.some.inj (h1.symm.trans h2)
    subst hyy
    have hxx := H1 y1 x1 x2 hy1 hx1 hx2 hyx1 hyx2
    subst hxx
    rw [e1, e2, hU]
  · -- (1) and (2a)
    exfalso
    rw [r1] at r2
    obtain ⟨hU, hA⟩ := head_split_unique X (u1 :: U1) [x2, w2] A1 A2 X1
      (by simp [hx2, w2X]) (head_notin h1 hy1) (head_notin h2 hy2) r2
    subst hA
    have hyy : y1 = y2 := Option.some.inj (h1.symm.trans h2)
    subst hyy
    have hxx := H1 y1 x1 x2 hy1 hx1 hx2 hyx1 hyx2
    subst hxx
    have hnd := hπ1.1
    rw [e1, hU] at hnd
    have h3 := (List.nodup_append.1 hnd).2.1
    simp at h3
  · -- (1) and (2b)
    exfalso
    rw [r1] at r2
    obtain ⟨hU, hA⟩ := head_split_unique X (u1 :: U1) [x2] A1 (y2' :: (A2 ++ [yj2])) X1
      (by simp [hx2]) (head_notin h1 hy1) (fun r hr => by cases hr; exact hy2') r2
    have hnd := hπ1.1
    have hch := hπ1.2.1
    rw [e1, hU] at hnd hch
    have hx21 : adj x2 x1 := by
      rw [show A1 ++ ([x2] ++ [x1]) = (A1 ++ [x2]) ++ [x1] by simp] at hch
      exact chain_junction hch (by simp) rfl
    have hmem := hall2 x1 hx1 hx21
    rw [e2] at hmem
    have hn := List.nodup_append.1 hnd
    have hx1A : x1 ∉ A1 := fun h => hn.2.2 x1 h x1 (by simp) rfl
    have hx12 : x2 ≠ x1 := by simpa using hn.2.1
    rw [hA] at hx1A
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hmem hx1A
    rcases hmem with h | h
    · exact hy2 (h ▸ hx1)
    · have := hx12.symm
      tauto
  · -- (2a) and (1)
    exfalso
    rw [r2] at r1
    obtain ⟨hU, hA⟩ := head_split_unique X (u2 :: U2) [x1, w1] A2 A1 X2
      (by simp [hx1, w1X]) (head_notin h2 hy2) (head_notin h1 hy1) r1
    subst hA
    have hyy : y2 = y1 := Option.some.inj (h2.symm.trans h1)
    subst hyy
    have hxx := H1 y2 x2 x1 hy2 hx2 hx1 hyx2 hyx1
    subst hxx
    have hnd := hπ2.1
    rw [e2, hU] at hnd
    have h3 := (List.nodup_append.1 hnd).2.1
    simp at h3
  · -- (2a) and (2a)
    rw [r1] at r2
    simp only [List.cons.injEq] at r2
    obtain ⟨hx, -, hA⟩ := r2
    rw [e1, e2, hx, hA]
  · -- (2a) and (2b)
    exfalso
    rw [r1] at r2
    simp only [List.cons.injEq] at r2
    exact hy2' (r2.2.1 ▸ w1X)
  · -- (2b) and (1)
    exfalso
    rw [r2] at r1
    obtain ⟨hU, hA⟩ := head_split_unique X (u2 :: U2) [x1] A2 (y1' :: (A1 ++ [yj1])) X2
      (by simp [hx1]) (head_notin h2 hy2) (fun r hr => by cases hr; exact hy1') r1
    have hnd := hπ2.1
    have hch := hπ2.2.1
    rw [e2, hU] at hnd hch
    have hx12 : adj x1 x2 := by
      rw [show A2 ++ ([x1] ++ [x2]) = (A2 ++ [x1]) ++ [x2] by simp] at hch
      exact chain_junction hch (by simp) rfl
    have hmem := hall1 x2 hx2 hx12
    rw [e1] at hmem
    have hn := List.nodup_append.1 hnd
    have hx2A : x2 ∉ A2 := fun h => hn.2.2 x2 h x2 (by simp) rfl
    have hx21 : x1 ≠ x2 := by simpa using hn.2.1
    rw [hA] at hx2A
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hmem hx2A
    rcases hmem with h | h
    · exact hy1 (h ▸ hx2)
    · have := hx21.symm
      tauto
  · -- (2b) and (2a)
    exfalso
    rw [r1] at r2
    simp only [List.cons.injEq] at r2
    exact hy1' (r2.2.1 ▸ w2X)
  · -- (2b) and (2b)
    rw [r1] at r2
    simp only [List.cons.injEq] at r2
    obtain ⟨hx, hy', hA⟩ := r2
    obtain ⟨hA4, hyj⟩ := List.append_inj' hA rfl
    simp only [List.cons.injEq, and_true] at hyj
    subst hx hy' hA4 hyj
    have hnd1 := hπ1.1
    have hnd2 := hπ2.1
    rw [e1] at hnd1
    rw [e2] at hnd2
    have hne1 : y1 ≠ yj1 := fun h => (List.nodup_cons.1 hnd1).1 (by simp [h])
    have hne2 : y2 ≠ yj1 := fun h => (List.nodup_cons.1 hnd2).1 (by simp [h])
    rcases h3a1 y1 y2 yj1 hy1 hy2 hyj1 hyx1 hyx2 hyjx1 with h | h | h
    · rw [e1, e2, h]
    · exact absurd h hne1
    · exact absurd h hne2

/-- A surplus path `[x, w, y]` is never an image of `phi`. -/
theorem shape_sur (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) {y1 x1 x w y : Fin n}
    (hy1 : y1 ∉ X) (hx : x ∈ X) (hw : w ∈ X) (hy : y ∉ X) {π : List (Fin n)}
    (s : Shape adj X y1 x1 π [x, w, y]) : False := by
  rcases s with ⟨A, U, u, -, h1, l1, X1, r1⟩ | ⟨A, w1, -, -, l1, -, r1⟩ |
      ⟨y', A4, yj, -, r1, hy', -⟩
  · obtain ⟨-, hA⟩ := head_split_unique X [x, w] (u :: U) [y] A
      (by simp [hx, hw]) X1
      (fun r hr => by cases hr; exact hy) (head_notin h1 hy1) r1
    subst hA
    simp at l1
  · simp only [List.cons.injEq] at r1
    obtain ⟨-, -, rfl⟩ := r1
    simp at l1
  · simp only [List.cons.injEq] at r1
    exact hy' (r1.2.1 ▸ hw)

end OMA.Reid.Cut

/-!
# Cut lemma (spec section 3)

Assume every backward arc `y -> x` had more paths from `y` to `x` than from `x` to `y`. The map
`phi` sends the paths `New` (from the tail to the head of a backward arc, other than the arc)
injectively into the paths `Old` (from the head back to the tail), and misses one surplus path
`[x, w, y]` per backward arc. So `|New| + |backward arcs| ≤ |Old|`, while the assumption gives
`|Old| ≤ |New|`: a contradiction, as there is a backward arc.
-/

namespace OMA.Reid.Cut

open OMA.AdamBridge

variable {n : ℕ}

/-- A fixed out-neighbour of `x` inside `X` (when there is one). -/
noncomputable def wsel (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (x : Fin n) : Fin n :=
  @dite _ (∃ w, w ∈ X ∧ adj x w) (Classical.propDecidable _) (fun h => Classical.choose h)
    (fun _ => x)

theorem wsel_spec (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (x : Fin n)
    (h : ∃ w, w ∈ X ∧ adj x w) : wsel adj X x ∈ X ∧ adj x (wsel adj X x) := by
  unfold wsel
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- The backward arcs. -/
def BA (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) : Set (Fin n × Fin n) :=
  {p | p.1 ∉ X ∧ p.2 ∈ X ∧ adj p.1 p.2}

/-- The paths from the tail to the head of the backward arc `p`, other than the arc. -/
def NewP (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (p : Fin n × Fin n) :
    Set (List (Fin n)) :=
  {l | p ∈ BA adj X ∧ l ∈ pathSet adj p.1 p.2 ∧ l ≠ [p.1, p.2]}

/-- The paths from the head back to the tail of the backward arc `p`. -/
def OldP (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (p : Fin n × Fin n) :
    Set (List (Fin n)) :=
  {l | p ∈ BA adj X ∧ l ∈ pathSet adj p.2 p.1}

theorem newP_finite (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (p : Fin n × Fin n) :
    (NewP adj X p).Finite :=
  (pathSet_finite adj p.1 p.2).subset fun _ hl => hl.2.1

theorem oldP_finite (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (p : Fin n × Fin n) :
    (OldP adj X p).Finite :=
  (pathSet_finite adj p.2 p.1).subset fun _ hl => hl.2

theorem newP_disj (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) :
    Pairwise (Function.onFun Disjoint (NewP adj X)) := by
  intro p q hpq
  refine Set.disjoint_left.2 ?_
  rintro l ⟨-, ⟨-, -, hh, hl⟩, -⟩ ⟨-, ⟨-, -, hh', hl'⟩, -⟩
  exact hpq (Prod.ext (Option.some.inj (hh.symm.trans hh')) (Option.some.inj (hl.symm.trans hl')))

theorem oldP_disj (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) :
    Pairwise (Function.onFun Disjoint (OldP adj X)) := by
  intro p q hpq
  refine Set.disjoint_left.2 ?_
  rintro l ⟨-, -, -, hh, hl⟩ ⟨-, -, -, hh', hl'⟩
  exact hpq (Prod.ext (Option.some.inj (hl.symm.trans hl')) (Option.some.inj (hh.symm.trans hh')))

theorem ncard_new (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) :
    (⋃ p, NewP adj X p).ncard = ∑ p, (NewP adj X p).ncard := by
  rw [Set.ncard_iUnion_of_finite (fun p => newP_finite adj X p) (newP_disj adj X),
    finsum_eq_sum_of_fintype]

theorem ncard_old (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) :
    (⋃ p, OldP adj X p).ncard = ∑ p, (OldP adj X p).ncard := by
  rw [Set.ncard_iUnion_of_finite (fun p => oldP_finite adj X p) (oldP_disj adj X),
    finsum_eq_sum_of_fintype]

theorem newP_ncard (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (p : Fin n × Fin n)
    (hp : p ∈ BA adj X) : (NewP adj X p).ncard + 1 = pathCount adj p.1 p.2 := by
  have hne : p.1 ≠ p.2 := fun h => hp.1 (h ▸ hp.2.1)
  have heq : NewP adj X p = pathSet adj p.1 p.2 \ {[p.1, p.2]} := by
    ext l
    exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hp, h.1, h.2⟩⟩
  rw [heq, Set.ncard_sdiff_singleton_add_one (pair_mem_pathSet adj p.1 p.2 hp.2.2 hne)
    (pathSet_finite adj p.1 p.2)]
  rfl

theorem oldP_ncard (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (p : Fin n × Fin n)
    (hp : p ∈ BA adj X) : (OldP adj X p).ncard = pathCount adj p.2 p.1 := by
  have heq : OldP adj X p = pathSet adj p.2 p.1 := by
    ext l
    exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
  rw [heq]
  rfl

/-- The surplus path `[x, w, y]` of the backward arc `y -> x`. -/
theorem sur_mem (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
    (H1 : ∀ y x x', y ∉ X → x ∈ X → x' ∈ X → adj y x → adj y x' → x = x')
    {y x w : Fin n} (hy : y ∉ X) (hx : x ∈ X) (hyx : adj y x) (hw : w ∈ X) (hxw : adj x w) :
    [x, w, y] ∈ pathSet adj x y := by
  have hwx : w ≠ x := fun h => hirr x (h ▸ hxw)
  have hwy : adj w y :=
    (htour w y (fun h => hy (h ▸ hw))).2 (fun hyw => hwx (H1 y w x hy hw hx hyw hyx))
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  have hwy' : w ≠ y := fun h => hy (h ▸ hw)
  refine ⟨?_, List.isChain_cons_cons.2 ⟨hxw, List.isChain_pair.2 hwy⟩, rfl, rfl⟩
  simp [hwx.symm, hxy, hwy']

end OMA.Reid.Cut

open OMA.AdamBridge OMA.Reid.Cut in
theorem OMA.Reid.cutStmt : OMA.Reid.CutStmt := by
  intro n adj hirr htour X H0 H1 H2 H3
  by_contra hcon0
  have hcon : ∀ y x, y ∉ X → x ∈ X → adj y x → pathCount adj x y < pathCount adj y x :=
    fun y x hy hx hyx => Nat.lt_of_not_le (fun h => hcon0 ⟨y, x, hy, hx, hyx, h⟩)
  set New := ⋃ p, NewP adj X p with hNew
  set Old := ⋃ p, OldP adj X p with hOld
  have hOldfin : Old.Finite := Set.finite_iUnion (fun p => oldP_finite adj X p)
  have hNewfin : New.Finite := Set.finite_iUnion (fun p => newP_finite adj X p)
  have hle1 : Old.ncard ≤ New.ncard := by
    rw [hNew, hOld, ncard_old, ncard_new]
    refine Finset.sum_le_sum (fun p _ => ?_)
    by_cases hp : p ∈ BA adj X
    · have h1 := newP_ncard adj X p hp
      have h2 := oldP_ncard adj X p hp
      have h3 := hcon p.1 p.2 hp.1 hp.2.1 hp.2.2
      omega
    · have h : OldP adj X p = ∅ := Set.eq_empty_of_forall_notMem (fun l hl => hp hl.1)
      rw [h, Set.ncard_empty]
      exact Nat.zero_le _
  let f : Fin n × Fin n → List (Fin n) := fun p => [p.2, wsel adj X p.2, p.1]
  have hf : Function.Injective f := by
    intro p q h
    simp only [f, List.cons.injEq] at h
    exact Prod.ext h.2.2.1 h.1
  have hSur : (f '' BA adj X).ncard = (BA adj X).ncard := Set.ncard_image_of_injective _ hf
  have hB : 1 ≤ (BA adj X).ncard := by
    obtain ⟨y, x, hy, hx, hyx⟩ := H0
    have hm : (y, x) ∈ BA adj X := ⟨hy, hx, hyx⟩
    exact Nat.one_le_iff_ne_zero.2 ((Set.ncard_pos (Set.toFinite _)).2 ⟨_, hm⟩).ne'
  have hinj : Set.InjOn (phi adj X) New := by
    intro π1 h1 π2 h2 heq
    obtain ⟨p1, hp1, hπ1, hne1⟩ := Set.mem_iUnion.1 h1
    obtain ⟨p2, hp2, hπ2, hne2⟩ := Set.mem_iUnion.1 h2
    have s1 := (shape_phi adj X hirr htour H1 H2 H3 hp1.1 hp1.2.1 hp1.2.2 hπ1 hne1).1
    have s2 := (shape_phi adj X hirr htour H1 H2 H3 hp2.1 hp2.2.1 hp2.2.2 hπ2 hne2).1
    rw [heq] at s1
    exact shape_inj adj X H1 hp1.1 hp1.2.1 hp1.2.2 hp2.1 hp2.2.1 hp2.2.2 hπ1 hπ2 s1 s2
  have hdisj : Disjoint (phi adj X '' New) (f '' BA adj X) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨π, hπ, rfl⟩ ⟨p, hp, heq⟩
    obtain ⟨p1, hp1, hπ1, hne1⟩ := Set.mem_iUnion.1 hπ
    have s1 := (shape_phi adj X hirr htour H1 H2 H3 hp1.1 hp1.2.1 hp1.2.2 hπ1 hne1).1
    rw [← heq] at s1
    have hw := wsel_spec adj X p.2 (H2 p.1 p.2 hp.1 hp.2.1 hp.2.2)
    exact shape_sur adj X hp1.1 hp.2.1 hw.1 hp.1 s1
  have hsub : phi adj X '' New ∪ f '' BA adj X ⊆ Old := by
    rintro _ (⟨π, hπ, rfl⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨p1, hp1, hπ1, hne1⟩ := Set.mem_iUnion.1 hπ
      obtain ⟨y, x, hy, hx, hyx, hl⟩ :=
        (shape_phi adj X hirr htour H1 H2 H3 hp1.1 hp1.2.1 hp1.2.2 hπ1 hne1).2
      have hm : (y, x) ∈ BA adj X := ⟨hy, hx, hyx⟩
      have hm2 : _ ∈ OldP adj X (y, x) := ⟨hm, hl⟩
      exact Set.mem_iUnion.2 ⟨(y, x), hm2⟩
    · have hw := wsel_spec adj X p.2 (H2 p.1 p.2 hp.1 hp.2.1 hp.2.2)
      show _ ∈ ⋃ p, OldP adj X p
      exact Set.mem_iUnion.2 ⟨p, hp, sur_mem adj X hirr htour H1 hp.1 hp.2.1 hp.2.2 hw.1 hw.2⟩
  have h1 : (phi adj X '' New ∪ f '' BA adj X).ncard = New.ncard + (BA adj X).ncard := by
    rw [Set.ncard_union_eq hdisj (hNewfin.image _) (Set.toFinite _), hinj.ncard_image, hSur]
  have h2 := Set.ncard_le_ncard hsub hOldfin
  omega

/-!
# Lemma P4, part A: the cut, list helpers and the decomposition of paths

The cut `X` has exactly the backward arcs `C -> A`, `D -> A`, `D -> B`. A path from `C` to `A`
(other than the arc) or from `D` to `B` (other than the arc) splits as `P ++ S`, where `P` is its
longest prefix outside `X` and `S` the rest; `S` lies inside `X`.
-/

namespace OMA.Reid.P4

open OMA.S_opg_adams_conjecture OMA.AdamBridge

variable {n : ℕ}

/-- The hypotheses on the cut. -/
structure Cfg (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (A B C D : Fin n) : Prop where
  irr : ∀ i, ¬ adj i i
  tour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)
  hA : A ∈ X
  hB : B ∈ X
  hC : C ∉ X
  hD : D ∉ X
  hAB : A ≠ B
  hCD : C ≠ D
  cut : ∀ y x, y ∉ X → x ∈ X →
    (adj y x ↔ (y = C ∧ x = A) ∨ (y = D ∧ x = A) ∨ (y = D ∧ x = B))

section CfgFacts

variable {adj : Fin n → Fin n → Prop} {X : Finset (Fin n)} {A B C D : Fin n}

theorem Cfg.asymm (H : Cfg adj X A B C D) {x y : Fin n} (h : adj x y) : ¬ adj y x := by
  by_cases hxy : x = y
  · subst hxy
    exact absurd h (H.irr x)
  · exact (H.tour x y hxy).1 h

theorem Cfg.of_not (H : Cfg adj X A B C D) {x y : Fin n} (hxy : x ≠ y) (h : ¬ adj y x) :
    adj x y :=
  (H.tour x y hxy).2 h

theorem Cfg.ne_of_mem (_ : Cfg adj X A B C D) {x y : Fin n} (hx : x ∈ X) (hy : y ∉ X) :
    x ≠ y := by
  rintro rfl
  exact hy hx

theorem Cfg.fwd (H : Cfg adj X A B C D) {x y : Fin n} (hx : x ∈ X) (hy : y ∉ X)
    (h1 : y = C → x ≠ A) (h2 : y = D → x ≠ A ∧ x ≠ B) : adj x y := by
  apply H.of_not (H.ne_of_mem hx hy)
  intro hyx
  rcases (H.cut y x hy hx).1 hyx with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact h1 e1 e2
  · exact (h2 e1).1 e2
  · exact (h2 e1).2 e2

theorem Cfg.fwdC (H : Cfg adj X A B C D) {x : Fin n} (hx : x ∈ X) (hxA : x ≠ A) : adj x C :=
  H.fwd hx H.hC (fun _ => hxA) (fun e => absurd e H.hCD)

theorem Cfg.fwdD (H : Cfg adj X A B C D) {x : Fin n} (hx : x ∈ X) (hxA : x ≠ A) (hxB : x ≠ B) :
    adj x D :=
  H.fwd hx H.hD (fun e => absurd e.symm H.hCD) (fun _ => ⟨hxA, hxB⟩)

theorem Cfg.fwdY (H : Cfg adj X A B C D) {x y : Fin n} (hx : x ∈ X) (hy : y ∉ X) (hyC : y ≠ C)
    (hyD : y ≠ D) : adj x y :=
  H.fwd hx hy (fun e => absurd e hyC) (fun e => absurd e hyD)

theorem Cfg.adjCA (H : Cfg adj X A B C D) : adj C A :=
  (H.cut C A H.hC H.hA).2 (Or.inl ⟨rfl, rfl⟩)

theorem Cfg.adjDB (H : Cfg adj X A B C D) : adj D B :=
  (H.cut D B H.hD H.hB).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))

theorem Cfg.back (H : Cfg adj X A B C D) {y x : Fin n} (hy : y ∉ X) (hx : x ∈ X)
    (h : adj y x) : (y = C ∧ x = A) ∨ (y = D ∧ x = A) ∨ (y = D ∧ x = B) :=
  (H.cut y x hy hx).1 h

end CfgFacts

/-! ## List helpers -/

section ListHelpers

variable {α : Type*}

theorem eq_singleton_of_head_last {l : List α} {x : α} (hnd : l.Nodup) (hh : l.head? = some x)
    (hl : l.getLast? = some x) : l = [x] := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hh
  cases t with
  | nil => rfl
  | cons y t =>
    exfalso
    have hx : x ∈ y :: t := by
      rw [List.getLast?_cons_cons] at hl
      exact List.mem_of_getLast? hl
    exact (List.nodup_cons.1 hnd).1 hx

theorem takeWhile_app {p : α → Bool} : ∀ (U R : List α), (∀ v ∈ U, p v = true) →
    (∀ r, R.head? = some r → p r = false) →
    (U ++ R).takeWhile p = U ∧ (U ++ R).dropWhile p = R
  | [], [], _, _ => by simp
  | [], r :: R, _, h => by
    have hr := h r rfl
    simp [hr]
  | u :: U, R, hU, hR => by
    have hu := hU u (by simp)
    obtain ⟨h1, h2⟩ := takeWhile_app U R (fun v hv => hU v (by simp [hv])) hR
    simp [hu, h1, h2]

end ListHelpers

/-- A chain ending in `X` in which no vertex outside `X` has an arc to a vertex of the list
inside `X` lies inside `X`. -/
theorem all_in_of_chain (X : Finset (Fin n)) (adj : Fin n → Fin n → Prop) :
    ∀ l : List (Fin n), l.IsChain adj → (∀ z, l.getLast? = some z → z ∈ X) →
      (∀ v ∈ l, ∀ x ∈ l, v ∉ X → x ∈ X → ¬ adj v x) → ∀ v ∈ l, v ∈ X
  | [], _, _, _ => by simp
  | [a], _, hl, _ => by
    intro v hv
    rw [List.mem_singleton] at hv
    subst hv
    exact hl v rfl
  | a :: b :: t, hch, hl, hno => by
    have ih := all_in_of_chain X adj (b :: t) (List.isChain_cons_cons.1 hch).2
      (fun z hz => hl z (by rw [List.getLast?_cons_cons]; exact hz))
      (fun v hv x hx => hno v (List.mem_cons_of_mem _ hv) x (List.mem_cons_of_mem _ hx))
    have hb : b ∈ X := ih b (by simp)
    have hab : adj a b := (List.isChain_cons_cons.1 hch).1
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · by_contra ha
      exact hno v (by simp) b (by simp) ha hb hab
    · exact ih v hv

/-! ## Splitting a list at the first vertex of `X` -/

/-- The longest prefix outside `X`. -/
def pre (X : Finset (Fin n)) (l : List (Fin n)) : List (Fin n) :=
  l.takeWhile (fun v => decide (v ∉ X))

/-- The rest of the list after the longest prefix outside `X`. -/
def suf (X : Finset (Fin n)) (l : List (Fin n)) : List (Fin n) :=
  l.dropWhile (fun v => decide (v ∉ X))

theorem pre_append_suf (X : Finset (Fin n)) (l : List (Fin n)) : pre X l ++ suf X l = l :=
  List.takeWhile_append_dropWhile

theorem not_mem_of_mem_pre {X : Finset (Fin n)} {l : List (Fin n)} {v : Fin n}
    (h : v ∈ pre X l) : v ∉ X := by
  have := List.mem_takeWhile_imp h
  simpa using this

theorem suf_head (X : Finset (Fin n)) : ∀ (l : List (Fin n)) (s : Fin n),
    (suf X l).head? = some s → s ∈ X
  | [], s, h => by simp [suf] at h
  | a :: l, s, h => by
    by_cases ha : a ∈ X
    · have e : suf X (a :: l) = a :: l := by simp [suf, ha]
      rw [e] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      exact h ▸ ha
    · have e : suf X (a :: l) = suf X l := by simp [suf, ha]
      rw [e] at h
      exact suf_head X l s h

end OMA.Reid.P4

/-!
# Lemma P4, part B: the shape of the paths from `C` to `A` and from `D` to `B`
-/

namespace OMA.Reid.P4

open OMA.S_opg_adams_conjecture OMA.AdamBridge

variable {n : ℕ} {adj : Fin n → Fin n → Prop} {X : Finset (Fin n)} {A B C D : Fin n}

/-- Common part of the decomposition: a path from `x0` to a vertex of `X`, starting outside
`X`, is `P ++ (s :: S')` with `P` nonempty outside `X`, ending at `d`, `adj d s`, `s ∈ X`. -/
theorem split_basic (_H : Cfg adj X A B C D) {π : List (Fin n)} {x0 y0 : Fin n}
    (hπ : π ∈ pathSet adj x0 y0) (hx0 : x0 ∉ X) (hy0 : y0 ∈ X) :
    (pre X π).Nodup ∧ (pre X π).IsChain adj ∧ (pre X π).head? = some x0 ∧
    (∀ v ∈ pre X π, v ∉ X) ∧ (suf X π).Nodup ∧ (suf X π).IsChain adj ∧
    (suf X π).getLast? = some y0 ∧ (∀ v ∈ pre X π, ∀ w ∈ suf X π, v ≠ w) ∧
    ∃ d s, (pre X π).getLast? = some d ∧ (suf X π).head? = some s ∧ s ∈ X ∧ d ∉ X ∧
      adj d s := by
  obtain ⟨hnd, hch, hh, hl⟩ := hπ
  have hsplit := pre_append_suf X π
  have hPY : ∀ v ∈ pre X π, v ∉ X := fun v hv => not_mem_of_mem_pre hv
  have hSh : ∀ s, (suf X π).head? = some s → s ∈ X := suf_head X π
  generalize pre X π = P at *
  generalize suf X π = S at *
  subst hsplit
  obtain ⟨hPnd, hSnd, hdisj⟩ := List.nodup_append.1 hnd
  obtain ⟨hPch, hSch, hjn⟩ := List.isChain_append.1 hch
  cases S with
  | nil =>
    exfalso
    simp only [List.append_nil] at hl
    exact hPY y0 (List.mem_of_getLast? hl) hy0
  | cons s S' =>
    cases P with
    | nil =>
      exfalso
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh
      exact hx0 (hh ▸ hSh s rfl)
    | cons p P' =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hh
      subst hh
      have hl' : (s :: S').getLast? = some y0 := by
        rw [List.getLast?_append] at hl
        simpa using hl
      obtain ⟨d, hd⟩ : ∃ d, (p :: P').getLast? = some d :=
        ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
      have hds : adj d s := hjn d (by rw [hd]; rfl) s rfl
      refine ⟨hPnd, hPch, rfl, hPY, hSnd, hSch, hl', hdisj, d, s, hd, rfl, hSh s rfl,
        hPY d (List.mem_of_getLast? hd), hds⟩

theorem decompCA (H : Cfg adj X A B C D) {π : List (Fin n)} (hπ : π ∈ pathSet adj C A)
    (hne : π ≠ [C, A]) :
    (pre X π).Nodup ∧ (pre X π).IsChain adj ∧ (pre X π).head? = some C ∧
    (pre X π).getLast? = some D ∧ (∀ v ∈ pre X π, v ∉ X) ∧ (suf X π).Nodup ∧
    (suf X π).IsChain adj ∧ (suf X π).getLast? = some A ∧ (∀ v ∈ suf X π, v ∈ X) ∧
    ((suf X π).head? = some B ∨ suf X π = [A]) := by
  obtain ⟨hPnd, hPch, hPh, hPY, hSnd, hSch, hSl, hdisj, d, s, hd, hs, hsX, hdY, hds⟩ :=
    split_basic H hπ H.hC H.hA
  have hsplit := pre_append_suf X π
  generalize pre X π = P at *
  generalize suf X π = S at *
  have hdD : d = D := by
    rcases H.back hdY hsX hds with ⟨e1, e2⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
    · exfalso
      subst e1 e2
      have h1 : P = [d] := eq_singleton_of_head_last hPnd hPh hd
      have h2 : S = [s] := eq_singleton_of_head_last hSnd hs hSl
      subst h1 h2
      exact hne hsplit.symm
    · exact e1
    · exact e1
  subst hdD
  have hall : ∀ v ∈ S, v ∈ X := by
    apply all_in_of_chain X adj S hSch (fun z hz => by rw [hSl] at hz; cases hz; exact H.hA)
    intro v hv x _ hvX hxX hvx
    rcases H.back hvX hxX hvx with ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
    · subst e1
      obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hPh
      exact hdisj v (by simp) v hv rfl
    · subst e1
      exact hdisj v (List.mem_of_getLast? hd) v hv rfl
    · subst e1
      exact hdisj v (List.mem_of_getLast? hd) v hv rfl
  refine ⟨hPnd, hPch, hPh, hd, hPY, hSnd, hSch, hSl, hall, ?_⟩
  rcases H.back hdY hsX hds with ⟨e1, _⟩ | ⟨_, e2⟩ | ⟨_, e2⟩
  · exact absurd e1.symm H.hCD
  · subst e2
    exact Or.inr (eq_singleton_of_head_last hSnd hs hSl)
  · subst e2
    exact Or.inl hs

theorem decompDB (H : Cfg adj X A B C D) {π : List (Fin n)} (hπ : π ∈ pathSet adj D B)
    (hne : π ≠ [D, B]) :
    (pre X π).Nodup ∧ (pre X π).IsChain adj ∧ (pre X π).head? = some D ∧
    (pre X π = [D] ∨ (pre X π).getLast? = some C) ∧ (∀ v ∈ pre X π, v ∉ X) ∧
    (suf X π).Nodup ∧ (suf X π).IsChain adj ∧ (suf X π).head? = some A ∧
    (suf X π).getLast? = some B ∧ (∀ v ∈ suf X π, v ∈ X) := by
  obtain ⟨hPnd, hPch, hPh, hPY, hSnd, hSch, hSl, hdisj, d, s, hd, hs, hsX, hdY, hds⟩ :=
    split_basic H hπ H.hD H.hB
  have hsplit := pre_append_suf X π
  generalize pre X π = P at *
  generalize suf X π = S at *
  have hsA : s = A := by
    rcases H.back hdY hsX hds with ⟨_, e2⟩ | ⟨_, e2⟩ | ⟨e1, e2⟩
    · exact e2
    · exact e2
    · exfalso
      subst e1 e2
      have h1 : P = [d] := eq_singleton_of_head_last hPnd hPh hd
      have h2 : S = [s] := eq_singleton_of_head_last hSnd hs hSl
      subst h1 h2
      exact hne hsplit.symm
  subst hsA
  have hall : ∀ v ∈ S, v ∈ X := by
    obtain ⟨S', rfl⟩ := exists_eq_cons_of_head? hs
    have hAS' : s ∉ S' := (List.nodup_cons.1 hSnd).1
    have hall' : ∀ v ∈ S', v ∈ X := by
      cases S' with
      | nil => simp
      | cons a t =>
        apply all_in_of_chain X adj (a :: t) (List.isChain_cons_cons.1 hSch).2
          (fun z hz => by
            rw [List.getLast?_cons_cons, hz] at hSl
            cases hSl
            exact H.hB)
        intro v hv x hx hvX hxX hvx
        rcases H.back hvX hxX hvx with ⟨_, e2⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
        · subst e2
          exact hAS' hx
        · subst e1
          obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hPh
          exact hdisj v (by simp) v (List.mem_cons_of_mem _ hv) rfl
        · subst e1
          obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hPh
          exact hdisj v (by simp) v (List.mem_cons_of_mem _ hv) rfl
    intro v hv
    rcases List.mem_cons.1 hv with e | hv'
    · exact e ▸ hsX
    · exact hall' v hv'
  refine ⟨hPnd, hPch, hPh, ?_, hPY, hSnd, hSch, hs, hSl, hall⟩
  rcases H.back hdY hsX hds with ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨_, e2⟩
  · subst e1
    exact Or.inr hd
  · subst e1
    exact Or.inl (eq_singleton_of_head_last hPnd hPh hd)
  · exact absurd e2 H.hAB

end OMA.Reid.P4

/-!
# Lemma P4, part C: the decoding map and the case lemmas

Each case lemma shows that the image of a path lies in the right path set and that the decoding
map `dec` recovers the path.
-/

namespace OMA.Reid.P4

open OMA.S_opg_adams_conjecture OMA.AdamBridge

variable {n : ℕ}

/-- The longest prefix inside `X`. -/
def tX (X : Finset (Fin n)) (l : List (Fin n)) : List (Fin n) :=
  l.takeWhile (fun v => decide (v ∈ X))

/-- The rest after the longest prefix inside `X`. -/
def dX (X : Finset (Fin n)) (l : List (Fin n)) : List (Fin n) :=
  l.dropWhile (fun v => decide (v ∈ X))

theorem tX_dX_app {X : Finset (Fin n)} {U R : List (Fin n)} (hU : ∀ v ∈ U, v ∈ X)
    (hR : ∀ r, R.head? = some r → r ∉ X) : tX X (U ++ R) = U ∧ dX X (U ++ R) = R :=
  takeWhile_app U R (fun v hv => by simpa using hU v hv) (fun r hr => by simpa using hR r hr)

theorem tX_dX_cons {X : Finset (Fin n)} {a : Fin n} {R : List (Fin n)} (ha : a ∈ X)
    (hR : ∀ r, R.head? = some r → r ∉ X) : tX X (a :: R) = [a] ∧ dX X (a :: R) = R :=
  tX_dX_app (U := [a]) (by simpa using ha) hR

/-- The decoding map: recovers a path from its image. -/
def dec (X : Finset (Fin n)) (A B C D h : Fin n) (ab : Bool) (ρ : List (Fin n)) :
    List (Fin n) :=
  if ρ.head? = some B then
    if ρ = [B, C, A, h, D] then [C, A]
    else if (dX X ρ).head? = some D then [D, A, B]
    else if A ∈ tX X ρ ∨ (ab = true ∧ tX X ρ = [B]) then dX X ρ ++ [A]
    else dX X ρ ++ (tX X ρ ++ [A])
  else
    if dX X ρ = [D, B, C] then [D, C, A, B]
    else if tX X ρ = [A] then D :: (dX X ρ ++ [A, B])
    else if (dX X ρ).head? = some D then dX X ρ ++ (tX X ρ ++ [B])
    else D :: (tX X ρ ++ [B])

theorem path_app {adj : Fin n → Fin n → Prop} {X : Finset (Fin n)} {U R : List (Fin n)}
    (hUnd : U.Nodup) (hRnd : R.Nodup) (hUch : U.IsChain adj) (hRch : R.IsChain adj)
    (hU : ∀ v ∈ U, v ∈ X) (hR : ∀ v ∈ R, v ∉ X)
    (hj : ∀ x y, U.getLast? = some x → R.head? = some y → adj x y) :
    (U ++ R).Nodup ∧ (U ++ R).IsChain adj := by
  refine ⟨List.nodup_append.2 ⟨hUnd, hRnd, ?_⟩, List.IsChain.append hUch hRch ?_⟩
  · intro a ha b hb e
    subst e
    exact hR a hb (hU a ha)
  · intro x hx y hy
    exact hj x y hx hy

theorem head_app {U R : List (Fin n)} {x : Fin n} (h : U.head? = some x) :
    (U ++ R).head? = some x := by
  simp [h]

theorem last_app {U R : List (Fin n)} {y : Fin n} (h : R.getLast? = some y) :
    (U ++ R).getLast? = some y := by
  simp [h]

theorem exists_last {l : List (Fin n)} {x : Fin n} (h : l.head? = some x) :
    ∃ z, l.getLast? = some z := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? h
  exact ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩

variable {adj : Fin n → Fin n → Prop} {X : Finset (Fin n)} {A B C D : Fin n}

/-! ## Images of the paths from `C` to `A` -/

theorem caseCA_sp (H : Cfg adj X A B C D) {h : Fin n} (hhX : h ∈ X) (hhB : h ≠ B)
    (hAh : adj A h) (ab : Bool) :
    [B, C, A, h, D] ∈ pathSet adj B D ∧ dec X A B C D h ab [B, C, A, h, D] = [C, A] := by
  have hhA : h ≠ A := fun e => H.irr A (e ▸ hAh)
  have hBC := H.ne_of_mem H.hB H.hC
  have hBD := H.ne_of_mem H.hB H.hD
  have hAC := H.ne_of_mem H.hA H.hC
  have hAD := H.ne_of_mem H.hA H.hD
  have hhC := H.ne_of_mem hhX H.hC
  have hhD := H.ne_of_mem hhX H.hD
  refine ⟨⟨?_, ?_, rfl, rfl⟩, ?_⟩
  · simp [hBC, hBD, hAD, hhD, H.hAB.symm, hhB.symm, hhA.symm, H.hCD,
      hAC.symm, hhC.symm]
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨H.fwdC H.hB H.hAB.symm, H.adjCA, hAh, H.fwdD hhX hhA hhB⟩
  · unfold dec
    rw [if_pos List.head?_cons, if_pos rfl]

theorem caseCA_a (H : Cfg adj X A B C D) (h : Fin n) (ab : Bool) (hab : ab = true → adj A B)
    {P S0 : List (Fin n)} (hPnd : P.Nodup) (hPch : P.IsChain adj) (hPh : P.head? = some C)
    (hPl : P.getLast? = some D) (hPY : ∀ v ∈ P, v ∉ X) (hSnd : (S0 ++ [A]).Nodup)
    (hSch : (S0 ++ [A]).IsChain adj) (hSX : ∀ v ∈ S0, v ∈ X) (hSh : S0.head? = some B) :
    S0 ++ P ∈ pathSet adj B D ∧ dec X A B C D h ab (S0 ++ P) = P ++ (S0 ++ [A]) := by
  obtain ⟨z, hz⟩ := exists_last hSh
  have hAS0 : A ∉ S0 := fun hA => (List.nodup_append.1 hSnd).2.2 A hA A (by simp) rfl
  have hzX : z ∈ X := hSX z (List.mem_of_getLast? hz)
  have hzA : z ≠ A := fun e => hAS0 (e ▸ List.mem_of_getLast? hz)
  obtain ⟨hnd, hch⟩ := path_app (List.nodup_append.1 hSnd).1 hPnd hSch.left_of_append hPch
    hSX hPY (fun x y hx hy => by
      rw [hz] at hx
      rw [hPh] at hy
      cases hx
      cases hy
      exact H.fwdC hzX hzA)
  refine ⟨⟨hnd, hch, head_app hSh, last_app hPl⟩, ?_⟩
  have hAP : A ∉ P := fun hA => hPY A hA H.hA
  have hsp : S0 ++ P ≠ [B, C, A, h, D] := by
    intro e
    have hA : A ∈ S0 ++ P := by rw [e]; simp
    rcases List.mem_append.1 hA with hA | hA
    · exact hAS0 hA
    · exact hAP hA
  obtain ⟨ht, hd⟩ := tX_dX_app (R := P) hSX (fun r hr => by
    rw [hPh] at hr
    cases hr
    exact H.hC)
  unfold dec
  rw [if_pos (head_app hSh), if_neg hsp, ht, hd, hPh]
  rw [if_neg (by simp [H.hCD]), if_neg]
  rintro (hA | ⟨hab1, hS1⟩)
  · exact hAS0 hA
  · subst hS1
    have hBA : adj B A := by simpa using hSch
    exact H.asymm (hab hab1) hBA

theorem caseCA_b (H : Cfg adj X A B C D) (h : Fin n) {P : List (Fin n)} (hPnd : P.Nodup)
    (hPch : P.IsChain adj) (hPh : P.head? = some C) (hPl : P.getLast? = some D)
    (hPY : ∀ v ∈ P, v ∉ X) :
    B :: P ∈ pathSet adj B D ∧ dec X A B C D h true (B :: P) = P ++ [A] := by
  obtain ⟨hnd, hch⟩ := path_app (U := [B]) (List.nodup_singleton B) hPnd
    (List.isChain_singleton B) hPch (by simpa using H.hB) hPY (fun x y hx hy => by
      simp only [List.getLast?_singleton, Option.some.injEq] at hx
      rw [hPh] at hy
      cases hy
      subst hx
      exact H.fwdC H.hB H.hAB.symm)
  refine ⟨⟨hnd, hch, rfl, last_app (U := [B]) hPl⟩, ?_⟩
  have hAP : A ∉ P := fun hA => hPY A hA H.hA
  have hsp : B :: P ≠ [B, C, A, h, D] := by
    intro e
    simp only [List.cons.injEq, true_and] at e
    exact hAP (by rw [e]; simp)
  obtain ⟨ht, hd⟩ := tX_dX_cons (R := P) H.hB (fun r hr => by
    rw [hPh] at hr
    cases hr
    exact H.hC)
  unfold dec
  rw [if_pos List.head?_cons, if_neg hsp, ht, hd, hPh]
  rw [if_neg (by simp [H.hCD]), if_pos (Or.inr ⟨rfl, rfl⟩)]

theorem caseCA_c (H : Cfg adj X A B C D) {h : Fin n} (hhX : h ∈ X) (hhB : h ≠ B)
    (hAh : adj A h) (ab : Bool) (hnab : ¬ adj A B) {P : List (Fin n)} (hPnd : P.Nodup)
    (hPch : P.IsChain adj) (hPh : P.head? = some C) (hPl : P.getLast? = some D)
    (hPY : ∀ v ∈ P, v ∉ X) :
    B :: A :: h :: P ∈ pathSet adj B D ∧
      dec X A B C D h ab (B :: A :: h :: P) = P ++ [A] := by
  have hhA : h ≠ A := fun e => H.irr A (e ▸ hAh)
  have hBA : adj B A := H.of_not H.hAB.symm hnab
  have hU : ∀ v ∈ [B, A, h], v ∈ X := by simp [H.hA, H.hB, hhX]
  obtain ⟨hnd, hch⟩ := path_app (U := [B, A, h]) (by simp [H.hAB.symm, hhB.symm, hhA.symm])
    hPnd (by simp [hBA, hAh]) hPch hU hPY (fun x y hx hy => by
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hx
      rw [hPh] at hy
      cases hy
      subst hx
      exact H.fwdC hhX hhA)
  refine ⟨⟨hnd, hch, rfl, last_app (U := [B, A, h]) hPl⟩, ?_⟩
  have hsp : B :: A :: h :: P ≠ [B, C, A, h, D] := by
    intro e
    simp only [List.cons.injEq, true_and] at e
    exact H.ne_of_mem H.hA H.hC e.1
  obtain ⟨ht, hd⟩ := tX_dX_app (U := [B, A, h]) (R := P) hU (fun r hr => by
    rw [hPh] at hr
    cases hr
    exact H.hC)
  have ht' : tX X (B :: A :: h :: P) = [B, A, h] := ht
  have hd' : dX X (B :: A :: h :: P) = P := hd
  unfold dec
  rw [if_pos List.head?_cons, if_neg hsp, ht', hd', hPh]
  rw [if_neg (by simp [H.hCD]), if_pos (Or.inl (by simp))]

/-! ## Images of the paths from `D` to `B` -/

theorem caseDB_d (H : Cfg adj X A B C D) (h : Fin n) (ab : Bool) {w' : Fin n}
    (hw' : w' ∈ X) (hBw' : adj B w') (hAB : adj A B) :
    [B, w', D] ∈ pathSet adj B D ∧ dec X A B C D h ab [B, w', D] = [D, A, B] := by
  have hw'B : w' ≠ B := fun e => H.irr B (e ▸ hBw')
  have hw'A : w' ≠ A := fun e => H.asymm hAB (e ▸ hBw')
  have hBD := H.ne_of_mem H.hB H.hD
  have hw'D := H.ne_of_mem hw' H.hD
  refine ⟨⟨?_, ?_, rfl, rfl⟩, ?_⟩
  · simp [hw'B.symm, hBD, hw'D]
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨hBw', H.fwdD hw' hw'A hw'B⟩
  · have hd : dX X [B, w', D] = [D] := by
      simp [dX, H.hB, hw', H.hD]
    unfold dec
    rw [if_pos List.head?_cons, if_neg (by simp), hd, if_pos List.head?_cons]

theorem caseDB_e (H : Cfg adj X A B C D) (h : Fin n) (ab : Bool) {S0 : List (Fin n)}
    (hSnd : (S0 ++ [B]).Nodup) (hSch : (S0 ++ [B]).IsChain adj) (hSX : ∀ v ∈ S0, v ∈ X)
    (hSh : S0.head? = some A) (hne : S0 ≠ [A]) :
    S0 ++ [C] ∈ pathSet adj A C ∧ dec X A B C D h ab (S0 ++ [C]) = [D] ++ (S0 ++ [B]) := by
  obtain ⟨z, hz⟩ := exists_last hSh
  have hS0nd := (List.nodup_append.1 hSnd).1
  have hBS0 : B ∉ S0 := fun hB => (List.nodup_append.1 hSnd).2.2 B hB B (by simp) rfl
  have hzX : z ∈ X := hSX z (List.mem_of_getLast? hz)
  have hzA : z ≠ A := by
    rintro rfl
    exact hne (eq_singleton_of_head_last hS0nd hSh hz)
  obtain ⟨hnd, hch⟩ := path_app (R := [C]) hS0nd (List.nodup_singleton C)
    hSch.left_of_append (List.isChain_singleton C) hSX (by simpa using H.hC)
    (fun x y hx hy => by
      rw [hz] at hx
      cases hx
      simp only [List.head?_cons, Option.some.injEq] at hy
      subst hy
      exact H.fwdC hzX hzA)
  refine ⟨⟨hnd, hch, head_app hSh, last_app List.getLast?_singleton⟩, ?_⟩
  obtain ⟨ht, hd⟩ := tX_dX_app (R := [C]) hSX (fun r hr => by
    simp only [List.head?_cons, Option.some.injEq] at hr
    subst hr
    exact H.hC)
  unfold dec
  rw [if_neg (by rw [head_app hSh]; simp [H.hAB]), ht, hd, if_neg (by simp), if_neg hne,
    if_neg (by simp [H.hCD])]
  rfl

theorem caseDB_g (H : Cfg adj X A B C D) (h : Fin n) (ab : Bool) {P S0 : List (Fin n)}
    (hPnd : P.Nodup) (hPch : P.IsChain adj) (hPh : P.head? = some D)
    (hPl : P.getLast? = some C) (hPY : ∀ v ∈ P, v ∉ X)
    (hSnd : (S0 ++ [B]).Nodup) (hSch : (S0 ++ [B]).IsChain adj) (hSX : ∀ v ∈ S0, v ∈ X)
    (hSh : S0.head? = some A) (hne : S0 ≠ [A]) :
    S0 ++ P ∈ pathSet adj A C ∧ dec X A B C D h ab (S0 ++ P) = P ++ (S0 ++ [B]) := by
  obtain ⟨z, hz⟩ := exists_last hSh
  have hS0nd := (List.nodup_append.1 hSnd).1
  have hBS0 : B ∉ S0 := fun hB => (List.nodup_append.1 hSnd).2.2 B hB B (by simp) rfl
  have hzX : z ∈ X := hSX z (List.mem_of_getLast? hz)
  have hzA : z ≠ A := by
    rintro rfl
    exact hne (eq_singleton_of_head_last hS0nd hSh hz)
  have hzB : z ≠ B := fun e => hBS0 (e ▸ List.mem_of_getLast? hz)
  obtain ⟨hnd, hch⟩ := path_app hS0nd hPnd hSch.left_of_append hPch hSX hPY
    (fun x y hx hy => by
      rw [hz] at hx
      cases hx
      rw [hPh] at hy
      cases hy
      exact H.fwdD hzX hzA hzB)
  refine ⟨⟨hnd, hch, head_app hSh, last_app hPl⟩, ?_⟩
  obtain ⟨ht, hd⟩ := tX_dX_app (R := P) hSX (fun r hr => by
    rw [hPh] at hr
    cases hr
    exact H.hD)
  have hPne : P ≠ [D, B, C] := by
    intro e
    exact hPY B (by rw [e]; simp) H.hB
  unfold dec
  rw [if_neg (by rw [head_app hSh]; simp [H.hAB]), ht, hd, if_neg hPne, if_neg hne, if_pos hPh]

theorem caseDB_h (H : Cfg adj X A B C D) (h : Fin n) (ab : Bool) {P' : List (Fin n)}
    (hPnd : (D :: P').Nodup) (hPch : (D :: P').IsChain adj) (hPl : (D :: P').getLast? = some C)
    (hPY : ∀ v ∈ D :: P', v ∉ X) (hne1 : P' ≠ []) (hne2 : P' ≠ [C]) :
    A :: P' ∈ pathSet adj A C ∧ dec X A B C D h ab (A :: P') = D :: P' ++ [A, B] := by
  obtain ⟨d1, P'', rfl⟩ := List.exists_cons_of_ne_nil hne1
  have hl' : (d1 :: P'').getLast? = some C := by
    rw [List.getLast?_cons_cons] at hPl
    exact hPl
  have hPnd' := (List.nodup_cons.1 hPnd).2
  have hd1C : d1 ≠ C := by
    rintro rfl
    exact hne2 (eq_singleton_of_head_last hPnd' rfl hl')
  have hd1D : d1 ≠ D := by
    rintro rfl
    exact (List.nodup_cons.1 hPnd).1 (by simp)
  have hd1Y : d1 ∉ X := hPY d1 (by simp)
  obtain ⟨hnd, hch⟩ := path_app (U := [A]) (R := d1 :: P'') (List.nodup_singleton A) hPnd'
    (List.isChain_singleton A) (List.isChain_cons_cons.1 hPch).2 (by simpa using H.hA)
    (fun v hv => hPY v (List.mem_cons_of_mem _ hv)) (fun x y hx hy => by
      simp only [List.getLast?_singleton, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.some.injEq] at hy
      subst hx hy
      exact H.fwdY H.hA hd1Y hd1C hd1D)
  refine ⟨⟨hnd, hch, rfl, last_app (U := [A]) hl'⟩, ?_⟩
  obtain ⟨ht, hd⟩ := tX_dX_cons (R := d1 :: P'') H.hA (fun r hr => by
    simp only [List.head?_cons, Option.some.injEq] at hr
    subst hr
    exact hd1Y)
  unfold dec
  rw [if_neg (by simp [H.hAB]), ht, hd, if_neg (by simp [hd1D]), if_pos rfl]
  simp

theorem caseDB_i (H : Cfg adj X A B C D) {h : Fin n} (hhX : h ∈ X) (hhB : h ≠ B)
    (hAh : adj A h) (ab : Bool) :
    [A, h, D, B, C] ∈ pathSet adj A C ∧ dec X A B C D h ab [A, h, D, B, C] = [D, C, A, B] := by
  have hhA : h ≠ A := fun e => H.irr A (e ▸ hAh)
  have hBC := H.ne_of_mem H.hB H.hC
  have hBD := H.ne_of_mem H.hB H.hD
  have hAC := H.ne_of_mem H.hA H.hC
  have hAD := H.ne_of_mem H.hA H.hD
  have hhC := H.ne_of_mem hhX H.hC
  have hhD := H.ne_of_mem hhX H.hD
  refine ⟨⟨?_, ?_, rfl, rfl⟩, ?_⟩
  · simp [hBC, hAC, hAD, hhC, hhD, hhB, hhA.symm, H.hCD.symm, H.hAB,
      hBD.symm]
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨hAh, H.fwdD hhX hhA hhB, H.adjDB, H.fwdC H.hB H.hAB.symm⟩
  · have hd : dX X [A, h, D, B, C] = [D, B, C] := by
      simp [dX, H.hA, hhX, H.hD]
    unfold dec
    rw [if_neg (by simp [H.hAB]), hd, if_pos rfl]

end OMA.Reid.P4

/-!
# Lemma P4: the path-shaped cut `C -> A`, `D -> A`, `D -> B`

The injection `psi` maps the paths from `C` to `A` and the paths from `D` to `B` other than the
arc `[D, B]` into the paths from `A` to `C` and from `B` to `D`; the arc `[C, A]` goes to the
path `[B, C, A, h, D]`. The map `dec` is a left inverse, so `psi` is injective, and
`P(C,A) + P(D,B) - 1 ≤ P(A,C) + P(B,D)`.
-/

namespace OMA.Reid.P4

open OMA.S_opg_adams_conjecture OMA.AdamBridge

variable {n : ℕ}

/-- The injection. -/
def psi (X : Finset (Fin n)) (A B C D h w' : Fin n) (ab : Bool) (π : List (Fin n)) :
    List (Fin n) :=
  if π.head? = some C then
    if π = [C, A] then [B, C, A, h, D]
    else if suf X π = [A] then (if ab then B :: pre X π else B :: A :: h :: pre X π)
    else (suf X π).dropLast ++ pre X π
  else
    if (suf X π).dropLast = [A] then
      (if pre X π = [D] then [B, w', D]
        else if pre X π = [D, C] then [A, h, D, B, C] else A :: (pre X π).tail)
    else
      (if pre X π = [D] then (suf X π).dropLast ++ [C] else (suf X π).dropLast ++ pre X π)

variable {adj : Fin n → Fin n → Prop} {X : Finset (Fin n)} {A B C D : Fin n}

theorem glueCA (H : Cfg adj X A B C D) {h : Fin n} (hhX : h ∈ X) (hhB : h ≠ B)
    (hAh : adj A h) (ab : Bool) (hab : ab = true ↔ adj A B) (w' : Fin n) {π : List (Fin n)}
    (hπ : π ∈ pathSet adj C A) :
    psi X A B C D h w' ab π ∈ pathSet adj B D ∧
      dec X A B C D h ab (psi X A B C D h w' ab π) = π := by
  have hhd : π.head? = some C := hπ.2.2.1
  by_cases h0 : π = [C, A]
  · subst h0
    unfold psi
    rw [if_pos List.head?_cons, if_pos rfl]
    exact caseCA_sp H hhX hhB hAh ab
  · obtain ⟨hPnd, hPch, hPh, hPl, hPY, hSnd, hSch, hSl, hSX, hS⟩ := decompCA H hπ h0
    have hsplit := pre_append_suf X π
    unfold psi
    rw [if_pos hhd, if_neg h0]
    generalize pre X π = P at *
    generalize suf X π = S at *
    subst hsplit
    rcases hS with hSB | rfl
    · have hne : S ≠ [A] := by
        rintro rfl
        simp only [List.head?_cons, Option.some.injEq] at hSB
        exact H.hAB hSB
      rw [if_neg hne]
      obtain ⟨S0, rfl⟩ : ∃ S0, S = S0 ++ [A] :=
        ⟨_, (List.dropLast_append_getLast? A hSl).symm⟩
      rw [List.dropLast_concat]
      have hSh : S0.head? = some B := by
        cases S0 with
        | nil =>
          simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hSB
          exact absurd hSB H.hAB
        | cons s t => simpa using hSB
      exact caseCA_a H h ab hab.1 hPnd hPch hPh hPl hPY hSnd hSch
        (fun v hv => hSX v (List.mem_append_left _ hv)) hSh
    · rw [if_pos rfl]
      cases ab with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact caseCA_c H hhX hhB hAh false (fun e => absurd (hab.2 e) (by simp)) hPnd hPch
          hPh hPl hPY
      | true =>
        simp only [↓reduceIte]
        exact caseCA_b H h hPnd hPch hPh hPl hPY

theorem glueDB (H : Cfg adj X A B C D) {h : Fin n} (hhX : h ∈ X) (hhB : h ≠ B)
    (hAh : adj A h) (ab : Bool) {w' : Fin n} (hw' : adj A B → w' ∈ X ∧ adj B w')
    {π : List (Fin n)} (hπ : π ∈ pathSet adj D B) (h0 : π ≠ [D, B]) :
    psi X A B C D h w' ab π ∈ pathSet adj A C ∪ pathSet adj B D ∧
      dec X A B C D h ab (psi X A B C D h w' ab π) = π := by
  have hhd : π.head? = some D := hπ.2.2.1
  obtain ⟨hPnd, hPch, hPh, hPshape, hPY, hSnd, hSch, hSh, hSl, hSX⟩ := decompDB H hπ h0
  have hsplit := pre_append_suf X π
  unfold psi
  rw [if_neg (by rw [hhd]; simpa using H.hCD.symm)]
  generalize pre X π = P at *
  generalize suf X π = S at *
  subst hsplit
  obtain ⟨S0, rfl⟩ : ∃ S0, S = S0 ++ [B] :=
    ⟨_, (List.dropLast_append_getLast? B hSl).symm⟩
  rw [List.dropLast_concat]
  have hSh0 : S0.head? = some A := by
    cases S0 with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hSh
      exact absurd hSh.symm H.hAB
    | cons s t => simpa using hSh
  have hSX0 : ∀ v ∈ S0, v ∈ X := fun v hv => hSX v (List.mem_append_left _ hv)
  by_cases hS0 : S0 = [A]
  · subst hS0
    rw [if_pos rfl]
    have hAB : adj A B := by simpa using hSch
    rcases hPshape with rfl | hPl
    · rw [if_pos rfl]
      obtain ⟨hw'X, hBw'⟩ := hw' hAB
      obtain ⟨h1, h2⟩ := caseDB_d H h ab hw'X hBw' hAB
      exact ⟨Or.inr h1, by rw [h2]; rfl⟩
    · have hPD : P ≠ [D] := by
        rintro rfl
        simp only [List.getLast?_singleton, Option.some.injEq] at hPl
        exact H.hCD hPl.symm
      rw [if_neg hPD]
      by_cases hDC : P = [D, C]
      · subst hDC
        rw [if_pos rfl]
        obtain ⟨h1, h2⟩ := caseDB_i H hhX hhB hAh ab
        exact ⟨Or.inl h1, by rw [h2]; rfl⟩
      · rw [if_neg hDC]
        obtain ⟨P', rfl⟩ := exists_eq_cons_of_head? hPh
        have hne1 : P' ≠ [] := by
          rintro rfl
          exact hPD rfl
        have hne2 : P' ≠ [C] := by
          rintro rfl
          exact hDC rfl
        obtain ⟨h1, h2⟩ := caseDB_h H h ab hPnd hPch hPl hPY hne1 hne2
        refine ⟨Or.inl h1, ?_⟩
        rw [List.tail_cons, h2]
        simp
  · rw [if_neg hS0]
    rcases hPshape with rfl | hPl
    · rw [if_pos rfl]
      obtain ⟨h1, h2⟩ := caseDB_e H h ab hSnd hSch hSX0 hSh0 hS0
      exact ⟨Or.inl h1, h2⟩
    · have hPD : P ≠ [D] := by
        rintro rfl
        simp only [List.getLast?_singleton, Option.some.injEq] at hPl
        exact H.hCD hPl.symm
      rw [if_neg hPD]
      obtain ⟨h1, h2⟩ := caseDB_g H h ab hPnd hPch hPh hPl hPY hSnd hSch hSX0 hSh0 hS0
      exact ⟨Or.inl h1, h2⟩

/-- The counting inequality. -/
theorem key (H : Cfg adj X A B C D) {h : Fin n} (hhX : h ∈ X) (hhB : h ≠ B) (hAh : adj A h)
    (hw : ∃ w', adj A B → w' ∈ X ∧ adj B w') :
    pathCount adj C A + pathCount adj D B ≤ pathCount adj A C + pathCount adj B D + 1 := by
  classical
  obtain ⟨w', hw'⟩ := hw
  have hab : decide (adj A B) = true ↔ adj A B := decide_eq_true_iff
  set ab := decide (adj A B)
  have hmaps : ∀ π ∈ pathSet adj C A ∪ (pathSet adj D B \ {[D, B]}),
      psi X A B C D h w' ab π ∈ pathSet adj A C ∪ pathSet adj B D ∧
        dec X A B C D h ab (psi X A B C D h w' ab π) = π := by
    rintro π (hπ | ⟨hπ, hne⟩)
    · obtain ⟨h1, h2⟩ := glueCA H hhX hhB hAh ab hab w' hπ
      exact ⟨Or.inr h1, h2⟩
    · exact glueDB H hhX hhB hAh ab hw' hπ hne
  have hle : (pathSet adj C A ∪ (pathSet adj D B \ {[D, B]})).ncard ≤
      (pathSet adj A C ∪ pathSet adj B D).ncard := by
    refine Set.ncard_le_ncard_of_injOn (psi X A B C D h w' ab) (fun π hπ => (hmaps π hπ).1)
      ?_ ((pathSet_finite adj A C).union (pathSet_finite adj B D))
    intro a ha b hb e
    rw [← (hmaps a ha).2, ← (hmaps b hb).2]
    exact congrArg (dec X A B C D h ab) e
  have hdisj1 : Disjoint (pathSet adj C A) (pathSet adj D B \ {[D, B]}) := by
    refine Set.disjoint_left.2 fun l h1 h2 => H.hCD ?_
    have e := h1.2.2.1.symm.trans h2.1.2.2.1
    simpa using e
  have hdisj2 : Disjoint (pathSet adj A C) (pathSet adj B D) := by
    refine Set.disjoint_left.2 fun l h1 h2 => H.hAB ?_
    have e := h1.2.2.1.symm.trans h2.2.2.1
    simpa using e
  rw [Set.ncard_union_eq hdisj1 (pathSet_finite adj C A) ((pathSet_finite adj D B).sdiff),
    Set.ncard_union_eq hdisj2 (pathSet_finite adj A C) (pathSet_finite adj B D)] at hle
  have hDB : [D, B] ∈ pathSet adj D B :=
    pair_mem_pathSet adj D B H.adjDB (H.ne_of_mem H.hB H.hD).symm
  have h1 := Set.ncard_sdiff_singleton_add_one hDB (pathSet_finite adj D B)
  unfold pathCount
  omega

end OMA.Reid.P4

namespace OMA.Reid

open OMA.S_opg_adams_conjecture OMA.AdamBridge

theorem p4Stmt : P4Stmt := by
  intro n adj hirr htour X A B C D hA hB hC hD hAB hCD hcut hw hBw
  have H : P4.Cfg adj X A B C D := ⟨hirr, htour, hA, hB, hC, hD, hAB, hCD, hcut⟩
  obtain ⟨h, hhX, hhB, hAh⟩ := hw
  have hw' : ∃ w', adj A B → w' ∈ X ∧ adj B w' := by
    by_cases hab : adj A B
    · obtain ⟨w', hw'X, hBw'⟩ := hBw hab
      exact ⟨w', fun _ => ⟨hw'X, hBw'⟩⟩
    · exact ⟨A, fun e => absurd e hab⟩
  have hk := P4.key H hhX hhB hAh hw'
  by_contra hcon
  rw [not_or] at hcon
  omega

end OMA.Reid

/-!
# Lemma TRANS

A vertex `v` whose out-neighbours are exactly `s`, `a`, `b`, where `s` beats `a` and `b` and has a
further out-neighbour `z`, satisfies `pathCount adj v s ≤ pathCount adj s v`.

The injection: `[v, s] ↦ [s, z, v]`, and `[v] ++ M ++ [s] ↦ [s] ++ M ++ [v]` for `M` nonempty.
-/

namespace OMA.Reid.Trans

open OMA.S_opg_adams_conjecture OMA.AdamBridge

variable {n : ℕ}

/-- A path from `v` to `s` with `v ≠ s` is the arc `[v, s]` or has an inner part `m :: K`. -/
theorem decomp {adj : Fin n → Fin n → Prop} {v s : Fin n} (hvs : v ≠ s) {l : List (Fin n)}
    (hl : l ∈ pathSet adj v s) : l = [v, s] ∨ ∃ m K, l = v :: m :: (K ++ [s]) := by
  obtain ⟨_, _, hh, hlast⟩ := hl
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hh
  rcases List.eq_nil_or_concat t with h | ⟨L, b, h⟩
  · subst h
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    exact absurd hlast hvs
  · rw [List.concat_eq_append] at h
    subst h
    have hb : b = s := by
      rw [← List.cons_append, List.getLast?_concat] at hlast
      exact Option.some.inj hlast
    subst hb
    rcases L with _ | ⟨m, K⟩
    · left
      rfl
    · right
      exact ⟨m, K, rfl⟩

/-- The map of the injection. -/
noncomputable def img (v s z : Fin n) (l : List (Fin n)) : List (Fin n) := by
  classical
  exact if l = [v, s] then [s, z, v] else s :: (l.tail.dropLast ++ [v])

theorem img_pair (v s z : Fin n) : img v s z [v, s] = [s, z, v] := by
  simp [img]

theorem img_long (v s z m : Fin n) (K : List (Fin n)) :
    img v s z (v :: m :: (K ++ [s])) = s :: m :: (K ++ [v]) := by
  have h : (v :: m :: (K ++ [s])) ≠ [v, s] := by
    intro h
    simp at h
  simp only [img, h, if_false, List.tail_cons]
  rw [show m :: (K ++ [s]) = (m :: K) ++ [s] from rfl, List.dropLast_concat]
  rfl

section Tour

variable {adj : Fin n → Fin n → Prop} (hirr : ∀ i, ¬ adj i i)
  (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
  {v s a b : Fin n} (hout : ∀ x, adj v x ↔ x = s ∨ x = a ∨ x = b) (hsa : adj s a) (hsb : adj s b)

include htour in
theorem not_adj_of_adj {x y : Fin n} (hxy : x ≠ y) (h : adj x y) : ¬ adj y x :=
  (htour x y hxy).1 h

include htour in
theorem adj_of_not_adj {x y : Fin n} (hxy : x ≠ y) (h : ¬ adj x y) : adj y x :=
  (htour y x hxy.symm).2 h

include hirr hout in
theorem v_ne_s : v ≠ s := by
  intro h
  have : adj v s := (hout s).2 (Or.inl rfl)
  rw [h] at this
  exact hirr s this

include htour hout hsa hsb in
/-- An in-neighbour of `s` other than `v` beats `v`. -/
theorem adj_v_of_adj_s {w : Fin n} (hwv : w ≠ v) (hws : w ≠ s) (hw : adj w s) : adj w v := by
  apply adj_of_not_adj htour hwv.symm
  intro hvw
  rcases (hout w).1 hvw with h | h | h
  · exact hws h
  · subst h
    exact not_adj_of_adj htour (Ne.symm hws) hsa hw
  · subst h
    exact not_adj_of_adj htour (Ne.symm hws) hsb hw

include htour hout hsa hsb in
/-- The image of a long path from `v` to `s` is a path from `s` to `v`. -/
theorem long_mem {m : Fin n} {K : List (Fin n)}
    (hl : v :: m :: (K ++ [s]) ∈ pathSet adj v s) :
    s :: m :: (K ++ [v]) ∈ pathSet adj s v ∧ (m = a ∨ m = b) := by
  obtain ⟨hnd, hch, _, _⟩ := hl
  have hvm : adj v m := (List.isChain_cons_cons.1 hch).1
  have hch2 : (m :: (K ++ [s])).IsChain adj := (List.isChain_cons_cons.1 hch).2
  rw [← List.cons_append, List.isChain_append] at hch2
  obtain ⟨hchK, -, hlastK⟩ := hch2
  have hv : v ∉ m :: K := by
    intro h
    apply (List.nodup_cons.1 hnd).1
    rw [← List.cons_append]
    exact List.mem_append_left _ h
  have hs : s ∉ m :: K := by
    have h2 := (List.nodup_cons.1 hnd).2
    rw [← List.cons_append, List.nodup_append] at h2
    intro h
    exact h2.2.2 s h s (List.mem_singleton_self s) rfl
  have hms : m ≠ s := fun h => hs (h ▸ List.mem_cons_self)
  have hm : m = a ∨ m = b := by
    rcases (hout m).1 hvm with h | h
    · exact absurd h hms
    · exact h
  have hvs : v ≠ s := by
    intro h
    apply (List.nodup_cons.1 hnd).1
    rw [h]
    simp
  refine ⟨⟨?_, ?_, rfl, ?_⟩, hm⟩
  · have hp : (s :: m :: (K ++ [v])).Perm (v :: m :: (K ++ [s])) := by
      have h1 : (s :: m :: (K ++ [v])).Perm (s :: v :: m :: K) := by
        rw [← List.cons_append]
        exact List.Perm.cons s (List.perm_append_singleton v (m :: K))
      have h2 : (v :: m :: (K ++ [s])).Perm (v :: s :: m :: K) := by
        rw [← List.cons_append]
        exact List.Perm.cons v (List.perm_append_singleton s (m :: K))
      exact h1.trans ((List.Perm.swap v s (m :: K)).trans h2.symm)
    exact hp.nodup_iff.2 hnd
  · rw [List.isChain_cons_cons]
    refine ⟨?_, ?_⟩
    · rcases hm with h | h
      · rw [h]
        exact hsa
      · rw [h]
        exact hsb
    · rw [← List.cons_append, List.isChain_append]
      refine ⟨hchK, List.isChain_singleton v, ?_⟩
      intro x hx y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      have hxK : x ∈ m :: K := List.mem_of_getLast? hx
      have hxs : adj x s := hlastK x hx s rfl
      exact adj_v_of_adj_s htour hout hsa hsb (fun h => hv (h ▸ hxK)) (fun h => hs (h ▸ hxK)) hxs
  · rw [← List.cons_append, ← List.cons_append, List.getLast?_concat]

end Tour

end OMA.Reid.Trans

namespace OMA.Reid

open OMA.S_opg_adams_conjecture OMA.AdamBridge OMA.Reid.Trans

theorem transStmt : TransStmt := by
  intro n adj hirr htour v s a b hsa_ne hsb_ne hab hout hsa hsb hz
  obtain ⟨z, hzv, hzs, hza, hzb, hsz⟩ := hz
  have hvs : v ≠ s := v_ne_s hirr hout
  have hzpath : [s, z, v] ∈ pathSet adj s v := by
    refine ⟨?_, ?_, rfl, rfl⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨fun h => h.elim (fun h => hzs h.symm) (fun h => hvs h.symm), hzv⟩
    · rw [List.isChain_cons_cons, List.isChain_pair]
      refine ⟨hsz, ?_⟩
      apply adj_of_not_adj htour hzv.symm
      intro hvz
      rcases (hout z).1 hvz with h | h | h
      · exact hzs h
      · exact hza h
      · exact hzb h
  unfold pathCount
  apply Set.ncard_le_ncard_of_injOn (img v s z) _ _ (pathSet_finite adj s v)
  · intro l hl
    rcases decomp hvs hl with h | ⟨m, K, h⟩
    · subst h
      rw [img_pair]
      exact hzpath
    · subst h
      rw [img_long]
      exact (long_mem htour hout hsa hsb hl).1
  · intro l hl l' hl' heq
    rcases decomp hvs hl with h | ⟨m, K, h⟩ <;> rcases decomp hvs hl' with h' | ⟨m', K', h'⟩
    · rw [h, h']
    · exfalso
      subst h h'
      rw [img_pair, img_long] at heq
      have hm : z = m' := (List.cons.inj (List.cons.inj heq).2).1
      subst hm
      rcases (long_mem htour hout hsa hsb hl').2 with h | h
      · exact hza h
      · exact hzb h
    · exfalso
      subst h h'
      rw [img_pair, img_long] at heq
      have hm : m = z := (List.cons.inj (List.cons.inj heq).2).1
      subst hm
      rcases (long_mem htour hout hsa hsb hl).2 with h | h
      · exact hza h
      · exact hzb h
    · subst h h'
      rw [img_long, img_long] at heq
      have h1 := (List.cons.inj heq).2
      have h2 := (List.cons.inj h1)
      rw [h2.1, List.append_cancel_right h2.2]

end OMA.Reid

/-!
# Lemma CYC, part A: setup

The hypotheses of `CycStmt` bundled in `Hyp`, the triangle `s0 -> s1 -> s2 -> s0`, its successor
function `nx`, and small tournament facts.
-/

namespace OMA.Reid.Cyc

open OMA.S_opg_adams_conjecture OMA.AdamBridge

variable {n : ℕ}

/-- The hypotheses of `CycStmt`. -/
structure Hyp (adj : Fin n → Fin n → Prop) (v s0 s1 s2 : Fin n) : Prop where
  irr : ∀ i, ¬ adj i i
  tour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)
  out : ∀ x, adj v x ↔ x = s0 ∨ x = s1 ∨ x = s2
  a01 : adj s0 s1
  a12 : adj s1 s2
  a20 : adj s2 s0
  two : ∀ s, s = s0 ∨ s = s1 ∨ s = s2 → ∃ p q, p ≠ q ∧ adj s p ∧ adj s q ∧
      p ≠ s0 ∧ p ≠ s1 ∧ p ≠ s2 ∧ q ≠ s0 ∧ q ≠ s1 ∧ q ≠ s2

/-- Membership in the triangle. -/
def InS (s0 s1 s2 x : Fin n) : Prop := x = s0 ∨ x = s1 ∨ x = s2

/-- The successor on the triangle. -/
def nx (s0 s1 s2 x : Fin n) : Fin n := if x = s0 then s1 else if x = s1 then s2 else s0

section Basic

variable {adj : Fin n → Fin n → Prop} {v s0 s1 s2 : Fin n}

theorem Hyp.ne_of_adj (H : Hyp adj v s0 s1 s2) {x y : Fin n} (h : adj x y) : x ≠ y := by
  rintro rfl
  exact H.irr x h

theorem Hyp.not_adj (H : Hyp adj v s0 s1 s2) {x y : Fin n} (h : adj x y) : ¬ adj y x :=
  (H.tour x y (H.ne_of_adj h)).1 h

theorem Hyp.adj_of_not (H : Hyp adj v s0 s1 s2) {x y : Fin n} (hxy : x ≠ y) (h : ¬ adj x y) :
    adj y x :=
  (H.tour y x hxy.symm).2 h

theorem Hyp.ne01 (H : Hyp adj v s0 s1 s2) : s0 ≠ s1 := H.ne_of_adj H.a01
theorem Hyp.ne12 (H : Hyp adj v s0 s1 s2) : s1 ≠ s2 := H.ne_of_adj H.a12
theorem Hyp.ne20 (H : Hyp adj v s0 s1 s2) : s2 ≠ s0 := H.ne_of_adj H.a20

theorem Hyp.adj_v (H : Hyp adj v s0 s1 s2) {x : Fin n} (hx : InS s0 s1 s2 x) : adj v x :=
  (H.out x).2 hx

theorem Hyp.ne_v (H : Hyp adj v s0 s1 s2) {x : Fin n} (hx : InS s0 s1 s2 x) : x ≠ v := by
  rintro rfl
  exact H.irr x (H.adj_v hx)

theorem Hyp.notS_v (H : Hyp adj v s0 s1 s2) : ¬ InS s0 s1 s2 v := fun h => H.ne_v h rfl

/-- An out-neighbour of a triangle vertex is not `v`. -/
theorem Hyp.ne_v_of_adj (H : Hyp adj v s0 s1 s2) {s p : Fin n} (hs : InS s0 s1 s2 s)
    (hp : adj s p) : p ≠ v := by
  rintro rfl
  exact H.not_adj (H.adj_v hs) hp

/-- A vertex other than `v` outside the triangle beats `v`. -/
theorem Hyp.adj_to_v (H : Hyp adj v s0 s1 s2) {x : Fin n} (hxv : x ≠ v)
    (hx : ¬ InS s0 s1 s2 x) : adj x v :=
  H.adj_of_not hxv.symm (fun h => hx ((H.out x).1 h))

theorem Hyp.of_adj_to_v (H : Hyp adj v s0 s1 s2) {x : Fin n} (h : adj x v) :
    x ≠ v ∧ ¬ InS s0 s1 s2 x :=
  ⟨H.ne_of_adj h, fun hx => H.not_adj h (H.adj_v hx)⟩

theorem Hyp.nx_mem (H : Hyp adj v s0 s1 s2) {a : Fin n} (ha : InS s0 s1 s2 a) :
    InS s0 s1 s2 (nx s0 s1 s2 a) := by
  have h01 := H.ne01
  have h12 := H.ne12
  have h20 := H.ne20
  unfold InS nx
  rcases ha with rfl | rfl | rfl
  · simp
  · simp [h01.symm]
  · simp [h20, h12.symm]

theorem Hyp.adj_nx (H : Hyp adj v s0 s1 s2) {a : Fin n} (ha : InS s0 s1 s2 a) :
    adj a (nx s0 s1 s2 a) := by
  have h01 := H.ne01
  have h12 := H.ne12
  have h20 := H.ne20
  unfold nx
  rcases ha with rfl | rfl | rfl
  · simpa using H.a01
  · simpa [h01.symm] using H.a12
  · simpa [h20, h12.symm] using H.a20

theorem Hyp.nx3 (H : Hyp adj v s0 s1 s2) {a : Fin n} (ha : InS s0 s1 s2 a) :
    nx s0 s1 s2 (nx s0 s1 s2 (nx s0 s1 s2 a)) = a := by
  have h01 := H.ne01
  have h12 := H.ne12
  have h20 := H.ne20
  unfold nx
  rcases ha with rfl | rfl | rfl
  · simp [h01.symm, h12.symm, h20]
  · simp [h01.symm, h12.symm, h20]
  · simp [h01.symm, h12.symm, h20]

theorem Hyp.nx_ne (H : Hyp adj v s0 s1 s2) {a : Fin n} (ha : InS s0 s1 s2 a) :
    nx s0 s1 s2 a ≠ a :=
  (H.ne_of_adj (H.adj_nx ha)).symm

theorem Hyp.nx2_ne (H : Hyp adj v s0 s1 s2) {a : Fin n} (ha : InS s0 s1 s2 a) :
    nx s0 s1 s2 (nx s0 s1 s2 a) ≠ a := by
  intro h
  have h1 := H.adj_nx (H.nx_mem ha)
  rw [h] at h1
  exact H.not_adj h1 (H.adj_nx ha)

theorem Hyp.S_cases (H : Hyp adj v s0 s1 s2) {a x : Fin n} (ha : InS s0 s1 s2 a)
    (hx : InS s0 s1 s2 x) :
    x = a ∨ x = nx s0 s1 s2 a ∨ x = nx s0 s1 s2 (nx s0 s1 s2 a) := by
  have h01 := H.ne01
  have h12 := H.ne12
  have h20 := H.ne20
  unfold nx
  rcases ha with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;>
    simp [h01, h12, h20, h01.symm, h12.symm, h20.symm]

theorem Hyp.adj_S_iff (H : Hyp adj v s0 s1 s2) {a b : Fin n} (ha : InS s0 s1 s2 a)
    (hb : InS s0 s1 s2 b) : adj a b ↔ b = nx s0 s1 s2 a := by
  constructor
  · intro h
    rcases H.S_cases ha hb with rfl | h1 | h1
    · exact absurd h (H.irr _)
    · exact h1
    · exfalso
      rw [h1] at h
      apply H.not_adj h
      have := H.adj_nx (H.nx_mem (H.nx_mem ha))
      rwa [H.nx3 ha] at this
  · rintro rfl
    exact H.adj_nx ha

theorem Hyp.adj_nx2 (H : Hyp adj v s0 s1 s2) {a : Fin n} (ha : InS s0 s1 s2 a) :
    adj (nx s0 s1 s2 (nx s0 s1 s2 a)) a := by
  have := H.adj_nx (H.nx_mem (H.nx_mem ha))
  rwa [H.nx3 ha] at this

/-- An out-neighbour outside the triangle, other than a given vertex. -/
theorem Hyp.exists_out (H : Hyp adj v s0 s1 s2) {t : Fin n} (ht : InS s0 s1 s2 t) (q : Fin n) :
    ∃ p, adj t p ∧ ¬ InS s0 s1 s2 p ∧ p ≠ q := by
  obtain ⟨p, p', hpp, hp, hp', h1, h2, h3, h4, h5, h6⟩ := H.two t ht
  by_cases hq : p = q
  · refine ⟨p', hp', ?_, ?_⟩
    · rintro (h | h | h)
      · exact h4 h
      · exact h5 h
      · exact h6 h
    · rintro rfl
      exact hpp hq
  · refine ⟨p, hp, ?_, hq⟩
    rintro (h | h | h)
    · exact h1 h
    · exact h2 h
    · exact h3 h

/-- Two distinct out-neighbours outside the triangle. -/
theorem Hyp.exists_two (H : Hyp adj v s0 s1 s2) {t : Fin n} (ht : InS s0 s1 s2 t) :
    ∃ p q, p ≠ q ∧ adj t p ∧ adj t q ∧ ¬ InS s0 s1 s2 p ∧ ¬ InS s0 s1 s2 q := by
  obtain ⟨p, p', hpp, hp, hp', h1, h2, h3, h4, h5, h6⟩ := H.two t ht
  refine ⟨p, p', hpp, hp, hp', ?_, ?_⟩
  · rintro (h | h | h)
    · exact h1 h
    · exact h2 h
    · exact h3 h
  · rintro (h | h | h)
    · exact h4 h
    · exact h5 h
    · exact h6 h

end Basic

end OMA.Reid.Cyc

/-!
# Lemma CYC, part B: the path sets and their shapes

`Pos`: `v`-avoiding paths from a triangle vertex to a vertex outside the triangle.
`Neg`: `v`-avoiding paths between two different triangle vertices.
The pieces `D0`, `D1`, `D2a`, `D2b` of the `Neg` paths that leave the triangle, and their maps.
-/

namespace OMA.Reid.Cyc

open OMA.S_opg_adams_conjecture OMA.AdamBridge

variable {n : ℕ}

/-! ## List helpers -/

theorem decomp {l : List (Fin n)} {a c : Fin n} (ha : l.head? = some a)
    (hc : l.getLast? = some c) (hne : a ≠ c) : ∃ M, l = a :: (M ++ [c]) := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? ha
  rcases List.eq_nil_or_concat t with h | ⟨M, b, h⟩
  · subst h
    simp only [List.getLast?_singleton, Option.some.injEq] at hc
    exact absurd hc hne
  · rw [List.concat_eq_append] at h
    subst h
    have hb : b = c := by
      rw [← List.cons_append, List.getLast?_concat] at hc
      exact Option.some.inj hc
    subst hb
    exact ⟨M, rfl⟩

theorem nodup_finite : {l : List (Fin n) | l.Nodup}.Finite := by
  apply (List.finite_length_le (Fin n) n).subset
  intro l hl
  have h := List.Nodup.length_le_card (show l.Nodup from hl)
  simpa using h

theorem chain_swap {R : Fin n → Fin n → Prop} {l1 l2 : List (Fin n)}
    (h : (l1 ++ l2).IsChain R) (hl : ∀ x ∈ l2.getLast?, ∀ y ∈ l1.head?, R x y) :
    (l2 ++ l1).IsChain R := by
  rw [List.isChain_append] at h
  exact List.IsChain.append h.2.1 h.1 hl

theorem dropLast_cons_concat (a c : Fin n) (M : List (Fin n)) :
    (a :: (M ++ [c])).dropLast = a :: M := by
  rw [← List.cons_append, List.dropLast_concat]

theorem nodup_ends {a c : Fin n} {M : List (Fin n)} (h : (a :: (M ++ [c])).Nodup) :
    a ∉ M ∧ c ∉ M ∧ a ≠ c := by
  simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_singleton,
    not_or] at h
  refine ⟨h.1.1, fun hc => ?_, h.1.2⟩
  simp at h
  exact (h.2.2 c hc) rfl

/-! ## The sets -/

/-- `v`-avoiding paths from a triangle vertex to a vertex outside the triangle. -/
def Pos (adj : Fin n → Fin n → Prop) (v s0 s1 s2 : Fin n) : Set (List (Fin n)) :=
  {ρ | ρ.Nodup ∧ ρ.IsChain adj ∧ v ∉ ρ ∧ (∃ a, InS s0 s1 s2 a ∧ ρ.head? = some a) ∧
    ∃ q, ¬ InS s0 s1 s2 q ∧ ρ.getLast? = some q}

/-- `v`-avoiding paths between two different triangle vertices. -/
def Neg (adj : Fin n → Fin n → Prop) (v s0 s1 s2 : Fin n) : Set (List (Fin n)) :=
  {π | π.Nodup ∧ π.IsChain adj ∧ v ∉ π ∧ ∃ a c, InS s0 s1 s2 a ∧ InS s0 s1 s2 c ∧ a ≠ c ∧
    π.head? = some a ∧ π.getLast? = some c}

/-- `Neg` paths inside the triangle. -/
def NegS (adj : Fin n → Fin n → Prop) (v s0 s1 s2 : Fin n) : Set (List (Fin n)) :=
  {π | π ∈ Neg adj v s0 s1 s2 ∧ ∀ x ∈ π, InS s0 s1 s2 x}

/-- `Neg` paths leaving the triangle. -/
def NegO (adj : Fin n → Fin n → Prop) (v s0 s1 s2 : Fin n) : Set (List (Fin n)) :=
  {π | π ∈ Neg adj v s0 s1 s2 ∧ ∃ x ∈ π, ¬ InS s0 s1 s2 x}

/-- The shape `(s) Q (u)` whose last outside vertex beats `t`, with `t ∉ π`. -/
def Cond2 (adj : Fin n → Fin n → Prop) (s0 s1 s2 : Fin n) (π : List (Fin n)) : Prop :=
  ∃ h q, π.head? = some h ∧ π.dropLast.getLast? = some q ∧
    π.getLast? = some (nx s0 s1 s2 (nx s0 s1 s2 h)) ∧ nx s0 s1 s2 h ∉ π ∧ adj q (nx s0 s1 s2 h)

/-- A fixed out-neighbour of `t` outside the triangle, other than `q`. -/
noncomputable def pick (adj : Fin n → Fin n → Prop) (s0 s1 s2 t q : Fin n) : Fin n := by
  classical
  exact if h : ∃ p, adj t p ∧ ¬ InS s0 s1 s2 p ∧ p ≠ q then Classical.choose h else t

/-- The vertex `z` of the last case of THETA. -/
noncomputable def zz (adj : Fin n → Fin n → Prop) (v s0 s1 s2 : Fin n) (π : List (Fin n)) :
    Fin n :=
  pick adj s0 s1 s2 (nx s0 s1 s2 (π.headD v)) (π.tail.headD v)

def D1 (adj : Fin n → Fin n → Prop) (v s0 s1 s2 : Fin n) : Set (List (Fin n)) :=
  {π | π ∈ NegO adj v s0 s1 s2 ∧ ∃ q, π.dropLast.getLast? = some q ∧ InS s0 s1 s2 q}

def D0 (adj : Fin n → Fin n → Prop) (v s0 s1 s2 : Fin n) : Set (List (Fin n)) :=
  {π | π ∈ NegO adj v s0 s1 s2 ∧ (∃ q, π.dropLast.getLast? = some q ∧ ¬ InS s0 s1 s2 q) ∧
    ¬ Cond2 adj s0 s1 s2 π}

def D2a (adj : Fin n → Fin n → Prop) (v s0 s1 s2 : Fin n) : Set (List (Fin n)) :=
  {π | π ∈ NegO adj v s0 s1 s2 ∧ Cond2 adj s0 s1 s2 π ∧ zz adj v s0 s1 s2 π ∉ π}

def D2b (adj : Fin n → Fin n → Prop) (v s0 s1 s2 : Fin n) : Set (List (Fin n)) :=
  {π | π ∈ NegO adj v s0 s1 s2 ∧ Cond2 adj s0 s1 s2 π ∧ zz adj v s0 s1 s2 π ∈ π}

def th1 (π : List (Fin n)) : List (Fin n) := π.rotate (π.length - 2)

noncomputable def th2a (adj : Fin n → Fin n → Prop) (v s0 s1 s2 : Fin n) (π : List (Fin n)) :
    List (Fin n) :=
  π.rotate (π.length - 1) ++ [nx s0 s1 s2 (π.headD v), zz adj v s0 s1 s2 π]

noncomputable def th2b (adj : Fin n → Fin n → Prop) (v s0 s1 s2 : Fin n) (π : List (Fin n)) :
    List (Fin n) :=
  nx s0 s1 s2 (π.headD v) :: π.rotate (π.idxOf (zz adj v s0 s1 s2 π))

section Shapes

variable {adj : Fin n → Fin n → Prop} {v s0 s1 s2 : Fin n}

theorem Hyp.pick_spec (H : Hyp adj v s0 s1 s2) {t : Fin n} (ht : InS s0 s1 s2 t) (q : Fin n) :
    adj t (pick adj s0 s1 s2 t q) ∧ ¬ InS s0 s1 s2 (pick adj s0 s1 s2 t q) ∧
      pick adj s0 s1 s2 t q ≠ q := by
  have hex := H.exists_out ht q
  unfold pick
  rw [dif_pos hex]
  exact Classical.choose_spec hex

/-- Shape of a `Neg` path. -/
theorem neg_shape {π : List (Fin n)} (hπ : π ∈ Neg adj v s0 s1 s2) :
    ∃ a c M, InS s0 s1 s2 a ∧ InS s0 s1 s2 c ∧ a ≠ c ∧ π = a :: (M ++ [c]) := by
  obtain ⟨_, _, _, a, c, ha, hc, hac, hh, hl⟩ := hπ
  obtain ⟨M, rfl⟩ := decomp hh hl hac
  exact ⟨a, c, M, ha, hc, hac, rfl⟩

theorem Hyp.shape1 (H : Hyp adj v s0 s1 s2) {π : List (Fin n)} (hπ : π ∈ D1 adj v s0 s1 s2) :
    ∃ s Q, InS s0 s1 s2 s ∧
      π = s :: (Q ++ [nx s0 s1 s2 s, nx s0 s1 s2 (nx s0 s1 s2 s)]) ∧ Q ≠ [] ∧
      ∀ x ∈ Q, ¬ InS s0 s1 s2 x := by
  obtain ⟨⟨hN, x, hx, hxS⟩, q, hq, hqS⟩ := hπ
  obtain ⟨a, c, M, ha, hc, hac, rfl⟩ := neg_shape hN
  obtain ⟨hnd, hch, -, -⟩ := hN
  rw [dropLast_cons_concat] at hq
  rcases List.eq_nil_or_concat M with hM | ⟨M', q', hM⟩
  · subst hM
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact absurd ha hxS
    · exact absurd hc hxS
  rw [List.concat_eq_append] at hM
  subst hM
  have hq' : q' = q := by
    rw [← List.cons_append, List.getLast?_concat] at hq
    exact Option.some.inj hq
  subst hq'
  have hqc : adj q' c := by
    rw [show a :: (M' ++ [q'] ++ [c]) = (a :: M' ++ [q']) ++ [c] by simp] at hch
    exact (List.isChain_append.1 hch).2.2 q' hq c (by simp)
  have hc' : c = nx s0 s1 s2 q' := (H.adj_S_iff hqS hc).1 hqc
  have hnd1 := nodup_ends hnd
  have hnd2 := nodup_ends (show (a :: (M' ++ [q'])).Nodup from
    (List.Nodup.sublist (by simp) hnd))
  have haq : a ≠ q' := hnd2.2.2
  have ha' : a = nx s0 s1 s2 (nx s0 s1 s2 q') := by
    rcases H.S_cases hqS ha with h | h | h
    · exact absurd h haq
    · exact absurd (h.trans hc'.symm) hac
    · exact h
  have h1 : nx s0 s1 s2 a = q' := by rw [ha', H.nx3 hqS]
  have h2 : nx s0 s1 s2 (nx s0 s1 s2 a) = c := by rw [h1, hc']
  refine ⟨a, M', ha, by rw [h2, h1]; simp, ?_, ?_⟩
  · rintro rfl
    simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with h | h | h <;> subst h
    · exact absurd ha hxS
    · exact absurd hqS hxS
    · exact absurd hc hxS
  · intro y hy hyS
    rcases H.S_cases ha hyS with h | h | h
    · subst h
      exact hnd2.1 hy
    · rw [h1] at h
      subst h
      exact hnd2.2.1 hy
    · rw [h2] at h
      subst h
      exact hnd1.2.1 (List.mem_append_left _ hy)

theorem Hyp.shape2 (H : Hyp adj v s0 s1 s2) {π : List (Fin n)} (hN : π ∈ Neg adj v s0 s1 s2)
    (hc2 : Cond2 adj s0 s1 s2 π) :
    ∃ h Q, InS s0 s1 s2 h ∧ π = h :: (Q ++ [nx s0 s1 s2 (nx s0 s1 s2 h)]) ∧ Q ≠ [] ∧
      (∀ x ∈ Q, ¬ InS s0 s1 s2 x) ∧ nx s0 s1 s2 h ∉ π ∧
      ∃ q, Q.getLast? = some q ∧ adj q (nx s0 s1 s2 h) := by
  obtain ⟨h, q, hh, hq, hl, hnot, hadj⟩ := hc2
  obtain ⟨a, c, M, ha, hc, hac, rfl⟩ := neg_shape hN
  obtain ⟨hnd, hch, -, -⟩ := hN
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst hh
  have hc' : c = nx s0 s1 s2 (nx s0 s1 s2 a) := by
    rw [← List.cons_append, List.getLast?_concat] at hl
    exact Option.some.inj hl
  subst hc'
  rw [dropLast_cons_concat] at hq
  rcases M with _ | ⟨m, M'⟩
  · exfalso
    have hac2 : adj a (nx s0 s1 s2 (nx s0 s1 s2 a)) := List.isChain_pair.1 hch
    have := (H.adj_S_iff ha hc).1 hac2
    exact H.nx_ne (H.nx_mem ha) this
  refine ⟨a, m :: M', ha, rfl, List.cons_ne_nil _ _, ?_, hnot, q, ?_, hadj⟩
  · have hnd1 := nodup_ends hnd
    intro y hy hyS
    rcases H.S_cases ha hyS with h | h | h
    · subst h
      exact hnd1.1 hy
    · subst h
      exact hnot (List.mem_cons_of_mem _ (List.mem_append_left _ hy))
    · subst h
      exact hnd1.2.1 hy
  · rw [List.getLast?_cons_cons] at hq
    exact hq

end Shapes

end OMA.Reid.Cyc

/-!
# Lemma CYC, part C: the maps of THETA land in `Pos`, are injective, and have separated images
-/

namespace OMA.Reid.Cyc

open OMA.S_opg_adams_conjecture OMA.AdamBridge

variable {n : ℕ} {adj : Fin n → Fin n → Prop} {v s0 s1 s2 : Fin n}

/-- All three triangle vertices lie on the list. -/
def AllS (s0 s1 s2 : Fin n) (ρ : List (Fin n)) : Prop := ∀ x, InS s0 s1 s2 x → x ∈ ρ

theorem Hyp.allS_of (H : Hyp adj v s0 s1 s2) {a : Fin n} (ha : InS s0 s1 s2 a)
    {ρ : List (Fin n)} (h1 : a ∈ ρ) (h2 : nx s0 s1 s2 a ∈ ρ)
    (h3 : nx s0 s1 s2 (nx s0 s1 s2 a) ∈ ρ) : AllS s0 s1 s2 ρ := by
  intro x hx
  rcases H.S_cases ha hx with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3

theorem getLast?_mem_notS {Q : List (Fin n)} (hQ : Q ≠ []) (P : Fin n → Prop)
    (hP : ∀ x ∈ Q, ¬ P x) : ∃ q, ¬ P q ∧ Q.getLast? = some q :=
  ⟨Q.getLast hQ, hP _ (List.getLast_mem hQ), List.getLast?_eq_some_getLast hQ⟩

/-! ## Piece `D0`: drop the last vertex -/

theorem Hyp.th0_pos (H : Hyp adj v s0 s1 s2) {π : List (Fin n)} (hπ : π ∈ D0 adj v s0 s1 s2) :
    π.dropLast ∈ Pos adj v s0 s1 s2 := by
  obtain ⟨⟨hN, -⟩, ⟨q, hq, hqS⟩, -⟩ := hπ
  obtain ⟨a, c, M, ha, hc, hac, rfl⟩ := neg_shape hN
  obtain ⟨hnd, hch, hv, -⟩ := hN
  rw [dropLast_cons_concat] at hq ⊢
  refine ⟨hnd.sublist (by simp), ?_, ?_, ⟨a, ha, rfl⟩, ⟨q, hqS, hq⟩⟩
  · rw [← List.cons_append] at hch
    exact hch.left_of_append
  · intro h
    exact hv (by simp only [List.mem_cons, List.mem_append] at h ⊢; tauto)

theorem Hyp.th0_notAllS (H : Hyp adj v s0 s1 s2) {π : List (Fin n)}
    (hπ : π ∈ D0 adj v s0 s1 s2) : ¬ AllS s0 s1 s2 π.dropLast := by
  obtain ⟨⟨hN, -⟩, -, -⟩ := hπ
  obtain ⟨a, c, M, ha, hc, hac, rfl⟩ := neg_shape hN
  obtain ⟨hnd, -, -, -⟩ := hN
  have h := nodup_ends hnd
  rw [dropLast_cons_concat]
  intro hall
  rcases List.mem_cons.1 (hall c hc) with h1 | h1
  · exact hac h1.symm
  · exact h.2.1 h1

/-- Two `Neg` paths that differ only in the last vertex: the one ending at the predecessor of
the first vertex satisfies `Cond2`. -/
theorem Hyp.cond2_of_twin (H : Hyp adj v s0 s1 s2) {a q : Fin n} {M : List (Fin n)}
    (ha : InS s0 s1 s2 a)
    (hN : a :: (M ++ [nx s0 s1 s2 (nx s0 s1 s2 a)]) ∈ Neg adj v s0 s1 s2)
    (hN' : a :: (M ++ [nx s0 s1 s2 a]) ∈ Neg adj v s0 s1 s2)
    (hq : (a :: M).getLast? = some q) :
    Cond2 adj s0 s1 s2 (a :: (M ++ [nx s0 s1 s2 (nx s0 s1 s2 a)])) := by
  obtain ⟨hnd', hch', -, -⟩ := hN'
  have h' := nodup_ends hnd'
  refine ⟨a, q, rfl, by rw [dropLast_cons_concat]; exact hq, ?_, ?_, ?_⟩
  · rw [← List.cons_append, List.getLast?_concat]
  · intro hm
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1
    · exact H.nx_ne ha h1
    · exact h'.2.1 h1
    · exact H.nx_ne (H.nx_mem ha) h1.symm
  · rw [← List.cons_append] at hch'
    exact (List.isChain_append.1 hch').2.2 q hq _ (by simp)

theorem Hyp.th0_injOn (H : Hyp adj v s0 s1 s2) :
    Set.InjOn List.dropLast (D0 adj v s0 s1 s2) := by
  intro π hπ π' hπ' heq
  obtain ⟨⟨hN, -⟩, ⟨q, hq, -⟩, hc2⟩ := hπ
  obtain ⟨⟨hN', -⟩, ⟨q', hq', -⟩, hc2'⟩ := hπ'
  obtain ⟨a, c, M, ha, hc, hac, rfl⟩ := neg_shape hN
  obtain ⟨a', c', M', ha', hc', hac', rfl⟩ := neg_shape hN'
  rw [dropLast_cons_concat, dropLast_cons_concat] at heq
  rw [dropLast_cons_concat] at hq hq'
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 heq
  by_cases hcc : c = c'
  · rw [hcc]
  exfalso
  rcases H.S_cases ha hc with h1 | h1 | h1
  · exact hac h1.symm
  · rcases H.S_cases ha hc' with h2 | h2 | h2
    · exact hac' h2.symm
    · exact hcc (h1.trans h2.symm)
    · subst h1
      subst h2
      exact hc2' (H.cond2_of_twin ha hN' hN hq)
  · rcases H.S_cases ha hc' with h2 | h2 | h2
    · exact hac' h2.symm
    · subst h1
      subst h2
      exact hc2 (H.cond2_of_twin ha hN hN' hq)
    · exact hcc (h1.trans h2.symm)

/-! ## Piece `D1`: rotate the last two vertices to the front -/

theorem th1_eq (s t u : Fin n) (Q : List (Fin n)) :
    th1 (s :: (Q ++ [t, u])) = t :: u :: s :: Q := by
  unfold th1
  rw [show s :: (Q ++ [t, u]) = (s :: Q) ++ [t, u] by simp]
  have : ((s :: Q) ++ [t, u]).length - 2 = (s :: Q).length := by simp
  rw [this, List.rotate_append_length_eq]
  simp

theorem Hyp.th1_pos (H : Hyp adj v s0 s1 s2) {π : List (Fin n)} (hπ : π ∈ D1 adj v s0 s1 s2) :
    th1 π ∈ Pos adj v s0 s1 s2 := by
  have hN := hπ.1.1
  obtain ⟨s, Q, hs, rfl, hQ, hQS⟩ := H.shape1 hπ
  obtain ⟨hnd, hch, hv, -⟩ := hN
  have hnd' : (th1 (s :: (Q ++ [nx s0 s1 s2 s, nx s0 s1 s2 (nx s0 s1 s2 s)]))).Nodup :=
    List.nodup_rotate.2 hnd
  have hv' : v ∉ th1 (s :: (Q ++ [nx s0 s1 s2 s, nx s0 s1 s2 (nx s0 s1 s2 s)])) := by
    unfold th1
    rw [List.mem_rotate]
    exact hv
  rw [th1_eq] at hnd' hv' ⊢
  refine ⟨hnd', ?_, hv', ⟨_, H.nx_mem hs, rfl⟩, ?_⟩
  · rw [show s :: (Q ++ [nx s0 s1 s2 s, nx s0 s1 s2 (nx s0 s1 s2 s)]) =
        (s :: Q) ++ [nx s0 s1 s2 s, nx s0 s1 s2 (nx s0 s1 s2 s)] by simp] at hch
    have := chain_swap hch (by
      intro x hx y hy
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq, List.head?_cons] at hx hy
      subst hx
      subst hy
      exact H.adj_nx2 hs)
    simpa using this
  · obtain ⟨q, hq, hql⟩ := getLast?_mem_notS hQ _ hQS
    refine ⟨q, hq, ?_⟩
    rw [List.getLast?_cons_cons, List.getLast?_cons_cons]
    obtain ⟨m, Q', rfl⟩ := List.exists_cons_of_ne_nil hQ
    rw [List.getLast?_cons_cons]
    exact hql

theorem Hyp.th1_sig (H : Hyp adj v s0 s1 s2) {π : List (Fin n)} (hπ : π ∈ D1 adj v s0 s1 s2) :
    AllS s0 s1 s2 (th1 π) ∧ (∃ b, (th1 π)[1]? = some b ∧ InS s0 s1 s2 b) ∧
      ∃ c, (th1 π)[2]? = some c ∧ InS s0 s1 s2 c := by
  obtain ⟨s, Q, hs, rfl, -, -⟩ := H.shape1 hπ
  rw [th1_eq]
  refine ⟨H.allS_of hs (by simp) (by simp) (by simp), ⟨_, rfl, H.nx_mem (H.nx_mem hs)⟩,
    ⟨_, rfl, hs⟩⟩

theorem th1_injOn (D : Set (List (Fin n))) : Set.InjOn th1 D := by
  intro π _ π' _ heq
  unfold th1 at heq
  have hl : π.length = π'.length := by
    have := congrArg List.length heq
    simpa using this
  rw [hl] at heq
  exact List.rotate_eq_rotate.1 heq

/-! ## Pieces `D2a` and `D2b` -/

theorem Hyp.shape2a (H : Hyp adj v s0 s1 s2) {π : List (Fin n)}
    (hN : π ∈ Neg adj v s0 s1 s2) (hc2 : Cond2 adj s0 s1 s2 π) :
    ∃ h q1 Q', InS s0 s1 s2 h ∧ π = h :: (q1 :: Q' ++ [nx s0 s1 s2 (nx s0 s1 s2 h)]) ∧
      (∀ x ∈ q1 :: Q', ¬ InS s0 s1 s2 x) ∧ nx s0 s1 s2 h ∉ π ∧
      (∃ q, (q1 :: Q').getLast? = some q ∧ adj q (nx s0 s1 s2 h)) ∧
      zz adj v s0 s1 s2 π = pick adj s0 s1 s2 (nx s0 s1 s2 h) q1 := by
  obtain ⟨h, Q, hh, rfl, hQ, hQS, hnot, hq⟩ := H.shape2 hN hc2
  obtain ⟨q1, Q', rfl⟩ := List.exists_cons_of_ne_nil hQ
  exact ⟨h, q1, Q', hh, rfl, hQS, hnot, hq, rfl⟩

theorem th2a_eq (h u t z q1 : Fin n) (Q' : List (Fin n)) (adj : Fin n → Fin n → Prop)
    (v s0 s1 s2 : Fin n) (ht : nx s0 s1 s2 h = t)
    (hz : zz adj v s0 s1 s2 (h :: (q1 :: Q' ++ [u])) = z) :
    th2a adj v s0 s1 s2 (h :: (q1 :: Q' ++ [u])) = u :: h :: (q1 :: Q' ++ [t, z]) := by
  unfold th2a
  rw [hz]
  have e : h :: (q1 :: Q' ++ [u]) = (h :: q1 :: Q') ++ [u] := by simp
  have hl : (h :: (q1 :: Q' ++ [u])).length - 1 = (h :: q1 :: Q').length := by simp
  rw [hl, e, List.rotate_append_length_eq]
  simp [ht]

theorem Hyp.th2a_pos (H : Hyp adj v s0 s1 s2) {π : List (Fin n)}
    (hπ : π ∈ D2a adj v s0 s1 s2) : th2a adj v s0 s1 s2 π ∈ Pos adj v s0 s1 s2 := by
  obtain ⟨⟨hN, -⟩, hc2, hzn⟩ := hπ
  obtain ⟨h, q1, Q', hh, rfl, hQS, hnot, ⟨q, hq, hqt⟩, hz⟩ := H.shape2a hN hc2
  obtain ⟨hnd, hch, hv, -⟩ := hN
  have ht := H.nx_mem hh
  obtain ⟨hzadj, hzS, -⟩ := H.pick_spec ht q1
  rw [← hz] at hzadj hzS
  generalize hzdef : zz adj v s0 s1 s2 (h :: (q1 :: Q' ++ [nx s0 s1 s2 (nx s0 s1 s2 h)])) = z
    at hzn hzadj hzS
  have hnd' : (th2a adj v s0 s1 s2
      (h :: (q1 :: Q' ++ [nx s0 s1 s2 (nx s0 s1 s2 h)]))).Nodup := by
    unfold th2a
    rw [List.nodup_append, hzdef]
    refine ⟨List.nodup_rotate.2 hnd, ?_, ?_⟩
    · simp only [List.headD_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_false_eq_true, List.nodup_nil, and_true]
      intro e
      exact hzS (e ▸ ht)
    · intro a ha b hb
      rw [List.mem_rotate] at ha
      simp only [List.headD_cons, List.mem_cons, List.not_mem_nil, or_false] at hb
      intro e
      subst e
      rcases hb with hb | hb
      · rw [hb] at ha
        exact hnot ha
      · rw [hb] at ha
        exact hzn ha
  rw [th2a_eq h _ _ z q1 Q' adj v s0 s1 s2 rfl hzdef] at hnd' ⊢
  refine ⟨hnd', ?_, ?_, ⟨_, H.nx_mem ht, rfl⟩, ⟨z, hzS, ?_⟩⟩
  rotate_right
  · rw [show (nx s0 s1 s2 (nx s0 s1 s2 h) :: h :: (q1 :: Q' ++ [nx s0 s1 s2 h, z])) =
      (nx s0 s1 s2 (nx s0 s1 s2 h) :: h :: (q1 :: Q' ++ [nx s0 s1 s2 h])) ++ [z] by simp,
      List.getLast?_concat]
  · have c1 : (nx s0 s1 s2 (nx s0 s1 s2 h) :: h :: q1 :: Q').IsChain adj := by
      rw [show h :: (q1 :: Q' ++ [nx s0 s1 s2 (nx s0 s1 s2 h)]) =
          (h :: q1 :: Q') ++ [nx s0 s1 s2 (nx s0 s1 s2 h)] by simp] at hch
      have := chain_swap hch (by
        intro x hx y hy
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq,
          List.head?_cons] at hx hy
        subst hx
        subst hy
        exact H.adj_nx2 hh)
      simpa using this
    have := List.IsChain.append c1 (List.isChain_pair.2 hzadj) (by
      intro x hx y hy
      rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
      rw [hq] at hx
      cases hx
      subst hy
      exact hqt)
    simpa using this
  · have f1 := (H.ne_v (H.nx_mem ht)).symm
    have f2 := (H.ne_v hh).symm
    have f3 := (H.ne_v ht).symm
    have f4 := (H.ne_v_of_adj ht hzadj).symm
    intro hm
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm hv
    tauto

theorem Hyp.th2a_sig (H : Hyp adj v s0 s1 s2) {π : List (Fin n)}
    (hπ : π ∈ D2a adj v s0 s1 s2) :
    AllS s0 s1 s2 (th2a adj v s0 s1 s2 π) ∧
      (∃ b, (th2a adj v s0 s1 s2 π)[1]? = some b ∧ InS s0 s1 s2 b) ∧
      ∃ c, (th2a adj v s0 s1 s2 π)[2]? = some c ∧ ¬ InS s0 s1 s2 c := by
  obtain ⟨⟨hN, -⟩, hc2, -⟩ := hπ
  obtain ⟨h, q1, Q', hh, rfl, hQS, -, -, -⟩ := H.shape2a hN hc2
  rw [th2a_eq h _ _ _ q1 Q' adj v s0 s1 s2 rfl rfl]
  exact ⟨H.allS_of hh (by simp) (by simp) (by simp), ⟨h, rfl, hh⟩,
    ⟨q1, rfl, hQS q1 (by simp)⟩⟩

theorem th2a_injOn (adj : Fin n → Fin n → Prop) (v s0 s1 s2 : Fin n)
    (D : Set (List (Fin n))) : Set.InjOn (th2a adj v s0 s1 s2) D := by
  intro π _ π' _ heq
  unfold th2a at heq
  have hl : π.length = π'.length := by
    have := congrArg List.length heq
    simp only [List.length_append, List.length_rotate, List.length_cons, List.length_nil] at this
    omega
  have h1 := List.append_inj_left heq (by simp [hl])
  rw [hl] at h1
  exact List.rotate_eq_rotate.1 h1

theorem Hyp.shape2b (H : Hyp adj v s0 s1 s2) {π : List (Fin n)}
    (hπ : π ∈ D2b adj v s0 s1 s2) :
    ∃ h A z B, InS s0 s1 s2 h ∧ π = h :: (A ++ z :: B ++ [nx s0 s1 s2 (nx s0 s1 s2 h)]) ∧
      A ≠ [] ∧ (∀ x ∈ A, ¬ InS s0 s1 s2 x) ∧ (∀ x ∈ B, ¬ InS s0 s1 s2 x) ∧
      ¬ InS s0 s1 s2 z ∧ adj (nx s0 s1 s2 h) z ∧ z ∉ h :: A ∧ zz adj v s0 s1 s2 π = z ∧
      nx s0 s1 s2 h ∉ π := by
  obtain ⟨⟨hN, -⟩, hc2, hzin⟩ := hπ
  obtain ⟨h, q1, Q', hh, rfl, hQS, hnot, -, hz⟩ := H.shape2a hN hc2
  have hnd := hN.1
  have ht := H.nx_mem hh
  obtain ⟨hzadj, hzS, hzq⟩ := H.pick_spec ht q1
  rw [← hz] at hzadj hzS hzq
  generalize hzdef : zz adj v s0 s1 s2 (h :: (q1 :: Q' ++ [nx s0 s1 s2 (nx s0 s1 s2 h)])) = z
    at hzin hzadj hzS hzq
  have hzQ : z ∈ q1 :: Q' := by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hzin
    rcases hzin with e | e | e
    · exact absurd (e ▸ hh) hzS
    · exact List.mem_cons.2 e
    · exact absurd (e ▸ H.nx_mem ht) hzS
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hzQ
  have hndQ : (A ++ z :: B).Nodup := by
    rw [← hAB]
    exact (List.nodup_cons.1 hnd).2.sublist (by simp)
  have hzA : z ∉ A := fun hm => (List.nodup_append.1 hndQ).2.2 z hm z (by simp) rfl
  refine ⟨h, A, z, B, hh, by rw [hAB], ?_, fun x hx => hQS x (by rw [hAB]; simp [hx]),
    fun x hx => hQS x (by rw [hAB]; simp [hx]), hzS, hzadj, ?_, rfl, hnot⟩
  · rintro rfl
    simp only [List.nil_append, List.cons.injEq] at hAB
    exact hzq hAB.1.symm
  · intro hm
    rcases List.mem_cons.1 hm with e | e
    · exact hzS (e ▸ hh)
    · exact hzA e

theorem th2b_eq (adj : Fin n → Fin n → Prop) (v s0 s1 s2 h z u : Fin n) (A B : List (Fin n))
    (hzA : z ∉ h :: A) (hz : zz adj v s0 s1 s2 (h :: (A ++ z :: B ++ [u])) = z) :
    th2b adj v s0 s1 s2 (h :: (A ++ z :: B ++ [u])) =
      nx s0 s1 s2 h :: (z :: (B ++ [u]) ++ h :: A) := by
  unfold th2b
  rw [hz]
  have e : h :: (A ++ z :: B ++ [u]) = (h :: A) ++ (z :: (B ++ [u])) := by simp
  rw [e, List.idxOf_append_of_notMem hzA, List.idxOf_cons_self, Nat.add_zero,
    List.rotate_append_length_eq]
  rfl

theorem Hyp.th2b_pos (H : Hyp adj v s0 s1 s2) {π : List (Fin n)}
    (hπ : π ∈ D2b adj v s0 s1 s2) : th2b adj v s0 s1 s2 π ∈ Pos adj v s0 s1 s2 := by
  have hN := hπ.1.1
  obtain ⟨h, A, z, B, hh, rfl, hA, hAS, hBS, hzS, hzadj, hzA, hz, hnot⟩ := H.shape2b hπ
  obtain ⟨hnd, hch, hv, -⟩ := hN
  have ht := H.nx_mem hh
  have hnd' : (th2b adj v s0 s1 s2 (h :: (A ++ z :: B ++ [nx s0 s1 s2 (nx s0 s1 s2 h)]))).Nodup := by
    unfold th2b
    refine List.nodup_cons.2 ⟨?_, List.nodup_rotate.2 hnd⟩
    rw [List.mem_rotate]
    exact hnot
  have hv' : v ∉ th2b adj v s0 s1 s2 (h :: (A ++ z :: B ++ [nx s0 s1 s2 (nx s0 s1 s2 h)])) := by
    unfold th2b
    rw [List.mem_cons, List.mem_rotate]
    rintro (e | e)
    · exact H.ne_v ht e.symm
    · exact hv e
  rw [th2b_eq adj v s0 s1 s2 h z _ A B hzA hz] at hnd' hv' ⊢
  refine ⟨hnd', ?_, hv', ⟨_, ht, rfl⟩, ?_⟩
  · rw [show h :: (A ++ z :: B ++ [nx s0 s1 s2 (nx s0 s1 s2 h)]) =
        (h :: A) ++ (z :: (B ++ [nx s0 s1 s2 (nx s0 s1 s2 h)])) by simp] at hch
    have c1 := chain_swap hch (by
      intro x hx y hy
      rw [← List.cons_append, List.getLast?_concat] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
      subst hx
      subst hy
      exact H.adj_nx2 hh)
    refine List.isChain_cons.2 ⟨?_, c1⟩
    intro y hy
    simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact hzadj
  · rcases List.eq_nil_or_concat A with e | ⟨A', q, e⟩
    · exact absurd e hA
    rw [List.concat_eq_append] at e
    subst e
    refine ⟨q, hAS q (by simp), ?_⟩
    rw [show nx s0 s1 s2 h :: (z :: (B ++ [nx s0 s1 s2 (nx s0 s1 s2 h)]) ++ h :: (A' ++ [q])) =
      (nx s0 s1 s2 h :: (z :: (B ++ [nx s0 s1 s2 (nx s0 s1 s2 h)]) ++ h :: A')) ++ [q] by simp,
      List.getLast?_concat]

theorem Hyp.th2b_sig (H : Hyp adj v s0 s1 s2) {π : List (Fin n)}
    (hπ : π ∈ D2b adj v s0 s1 s2) :
    AllS s0 s1 s2 (th2b adj v s0 s1 s2 π) ∧
      ∃ b, (th2b adj v s0 s1 s2 π)[1]? = some b ∧ ¬ InS s0 s1 s2 b := by
  obtain ⟨h, A, z, B, hh, rfl, -, -, -, hzS, -, hzA, hz, -⟩ := H.shape2b hπ
  rw [th2b_eq adj v s0 s1 s2 h z _ A B hzA hz]
  exact ⟨H.allS_of hh (by simp) (by simp) (by simp), ⟨z, rfl, hzS⟩⟩

theorem Hyp.th2b_injOn (H : Hyp adj v s0 s1 s2) :
    Set.InjOn (th2b adj v s0 s1 s2) (D2b adj v s0 s1 s2) := by
  intro π hπ π' hπ' heq
  obtain ⟨h, A, z, B, hh, rfl, -, hAS, hBS, hzS, -, hzA, hz, -⟩ := H.shape2b hπ
  obtain ⟨h', A', z', B', hh', rfl, -, hAS', hBS', hzS', -, hzA', hz', -⟩ := H.shape2b hπ'
  rw [th2b_eq adj v s0 s1 s2 h z _ A B hzA hz, th2b_eq adj v s0 s1 s2 h' z' _ A' B' hzA' hz']
    at heq
  obtain ⟨e1, e2⟩ := List.cons_eq_cons.1 heq
  have hh'' : h = h' := by
    rw [← H.nx3 hh, ← H.nx3 hh', e1]
  subst hh''
  have hu : ∀ x ∈ z :: B, x ≠ nx s0 s1 s2 (nx s0 s1 s2 h) := by
    intro x hx e
    rcases List.mem_cons.1 hx with hx | hx
    · exact hzS (hx ▸ e ▸ H.nx_mem (H.nx_mem hh))
    · exact hBS x hx (e ▸ H.nx_mem (H.nx_mem hh))
  have hu2 : nx s0 s1 s2 (nx s0 s1 s2 h) ∉ h :: A := by
    intro hm
    rcases List.mem_cons.1 hm with e | e
    · exact H.nx2_ne hh e
    · exact hAS _ e (H.nx_mem (H.nx_mem hh))
  rw [show z :: (B ++ [nx s0 s1 s2 (nx s0 s1 s2 h)]) ++ h :: A =
      (z :: B) ++ nx s0 s1 s2 (nx s0 s1 s2 h) :: (h :: A) by simp,
    show z' :: (B' ++ [nx s0 s1 s2 (nx s0 s1 s2 h)]) ++ h :: A' =
      (z' :: B') ++ nx s0 s1 s2 (nx s0 s1 s2 h) :: (h :: A') by simp] at e2
  obtain ⟨e3, -, e4⟩ := (List.append_cons_inj_of_notMem (fun hm => hu _ hm rfl) hu2).1 e2
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 e3
  obtain ⟨-, rfl⟩ := List.cons_eq_cons.1 e4
  rfl

end OMA.Reid.Cyc

/-!
# Lemma CYC, part D: the free paths

For a pair `(s, Q)` with `Q` an outside path from an out-neighbour of `s` to an out-neighbour of
`t = nx s`, the `Pos` paths `(u, s) Q` and `(t, u, s) Q` are not images of THETA. There are at
least four such pairs.
-/

namespace OMA.Reid.Cyc

open OMA.S_opg_adams_conjecture OMA.AdamBridge

variable {n : ℕ} {adj : Fin n → Fin n → Prop} {v s0 s1 s2 : Fin n}

/-- The pairs `(s, Q)`. -/
def Pr (adj : Fin n → Fin n → Prop) (v s0 s1 s2 : Fin n) : Set (Fin n × List (Fin n)) :=
  {p | InS s0 s1 s2 p.1 ∧ p.2 ≠ [] ∧ p.2.Nodup ∧ p.2.IsChain adj ∧
    (∀ x ∈ p.2, ¬ InS s0 s1 s2 x ∧ x ≠ v) ∧ (∀ q ∈ p.2.head?, adj p.1 q) ∧
    (∀ q ∈ p.2.getLast?, adj (nx s0 s1 s2 p.1) q)}

def F1 (s0 s1 s2 : Fin n) (p : Fin n × List (Fin n)) : List (Fin n) :=
  nx s0 s1 s2 (nx s0 s1 s2 p.1) :: p.1 :: p.2

def F2 (s0 s1 s2 : Fin n) (p : Fin n × List (Fin n)) : List (Fin n) :=
  nx s0 s1 s2 p.1 :: nx s0 s1 s2 (nx s0 s1 s2 p.1) :: p.1 :: p.2

theorem F1_injective : Function.Injective (F1 (n := n) s0 s1 s2) := by
  rintro ⟨s, Q⟩ ⟨s', Q'⟩ h
  simp only [F1, List.cons.injEq] at h
  rw [h.2.1, h.2.2]

theorem F2_injective : Function.Injective (F2 (n := n) s0 s1 s2) := by
  rintro ⟨s, Q⟩ ⟨s', Q'⟩ h
  simp only [F2, List.cons.injEq] at h
  rw [h.2.2.1, h.2.2.2]

theorem Hyp.last_not_adj (H : Hyp adj v s0 s1 s2) {p : Fin n × List (Fin n)}
    (hp : p ∈ Pr adj v s0 s1 s2) {q : Fin n} (hq : p.2.getLast? = some q) :
    ¬ adj q (nx s0 s1 s2 p.1) :=
  H.not_adj (hp.2.2.2.2.2.2 q hq)

theorem Hyp.F1_pos (H : Hyp adj v s0 s1 s2) {p : Fin n × List (Fin n)}
    (hp : p ∈ Pr adj v s0 s1 s2) : F1 s0 s1 s2 p ∈ Pos adj v s0 s1 s2 := by
  obtain ⟨s, Q⟩ := p
  obtain ⟨hs, hQ, hnd, hch, hQS, hhd, hlast⟩ := hp
  obtain ⟨q1, Q', rfl⟩ := List.exists_cons_of_ne_nil hQ
  have hu := H.nx_mem (H.nx_mem hs)
  refine ⟨?_, ?_, ?_, ⟨_, hu, rfl⟩, ?_⟩
  · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, hnd⟩⟩
    · intro hm
      rcases List.mem_cons.1 hm with e | e
      · exact H.nx2_ne hs e
      · exact (hQS _ e).1 hu
    · exact fun hm => (hQS _ hm).1 hs
  · exact List.isChain_cons_cons.2 ⟨H.adj_nx2 hs,
      List.isChain_cons_cons.2 ⟨hhd q1 rfl, hch⟩⟩
  · intro hm
    rcases List.mem_cons.1 hm with e | hm
    · exact H.ne_v hu e.symm
    rcases List.mem_cons.1 hm with e | hm
    · exact H.ne_v hs e.symm
    · exact (hQS _ hm).2 rfl
  · obtain ⟨q, hq, hql⟩ := getLast?_mem_notS hQ _ (fun x hx => (hQS x hx).1)
    refine ⟨q, hq, ?_⟩
    simp only [F1]
    rw [List.getLast?_cons_cons, List.getLast?_cons_cons]
    exact hql

theorem Hyp.F2_pos (H : Hyp adj v s0 s1 s2) {p : Fin n × List (Fin n)}
    (hp : p ∈ Pr adj v s0 s1 s2) : F2 s0 s1 s2 p ∈ Pos adj v s0 s1 s2 := by
  have h1 := H.F1_pos hp
  obtain ⟨s, Q⟩ := p
  have hs := hp.1
  have ht := H.nx_mem hs
  obtain ⟨hnd, hch, hv, -, q, hq, hql⟩ := h1
  have hQS := hp.2.2.2.2.1
  refine ⟨List.nodup_cons.2 ⟨?_, hnd⟩, List.isChain_cons_cons.2 ⟨H.adj_nx ht, hch⟩, ?_,
    ⟨_, ht, rfl⟩, ⟨q, hq, ?_⟩⟩
  · intro hm
    simp only [List.mem_cons] at hm
    rcases hm with e | e | e
    · exact H.nx_ne ht e.symm
    · exact H.nx_ne hs e
    · exact (hQS _ e).1 ht
  · intro hm
    rcases List.mem_cons.1 hm with e | e
    · exact H.ne_v ht e.symm
    · exact hv e
  · simp only [F2]
    rw [List.getLast?_cons_cons]
    exact hql

theorem Hyp.F1_notAllS (H : Hyp adj v s0 s1 s2) {p : Fin n × List (Fin n)}
    (hp : p ∈ Pr adj v s0 s1 s2) : ¬ AllS s0 s1 s2 (F1 s0 s1 s2 p) := by
  obtain ⟨s, Q⟩ := p
  have hs := hp.1
  have ht := H.nx_mem hs
  intro hall
  have hm := hall _ ht
  simp only [F1, List.mem_cons] at hm
  rcases hm with e | e | e
  · exact H.nx_ne ht e.symm
  · exact H.nx_ne hs e
  · exact (hp.2.2.2.2.1 _ e).1 ht

theorem Hyp.F2_allS (H : Hyp adj v s0 s1 s2) {p : Fin n × List (Fin n)}
    (hp : p ∈ Pr adj v s0 s1 s2) : AllS s0 s1 s2 (F2 s0 s1 s2 p) :=
  H.allS_of hp.1 (by simp [F2]) (by simp [F2]) (by simp [F2])

/-! ## The free paths are not images -/

theorem Hyp.F1_not_th0 (H : Hyp adj v s0 s1 s2) {p : Fin n × List (Fin n)}
    (hp : p ∈ Pr adj v s0 s1 s2) {π : List (Fin n)} (hπ : π ∈ D0 adj v s0 s1 s2) :
    π.dropLast ≠ F1 s0 s1 s2 p := by
  obtain ⟨s, Q⟩ := p
  obtain ⟨hs, hQ, -, -, hQS, -, hlast⟩ := hp
  obtain ⟨⟨hN, -⟩, -, -⟩ := hπ
  obtain ⟨a, c, M, ha, hc, hac, rfl⟩ := neg_shape hN
  obtain ⟨hnd, hch, -, -⟩ := hN
  rw [dropLast_cons_concat]
  intro heq
  have hnd1 := nodup_ends hnd
  obtain ⟨q, hq, hql⟩ := getLast?_mem_notS hQ _ (fun x hx => (hQS x hx).1)
  have hlink : adj q c := by
    rw [← List.cons_append] at hch
    refine (List.isChain_append.1 hch).2.2 q ?_ c (by simp)
    rw [heq]
    obtain ⟨m, Q'', rfl⟩ := List.exists_cons_of_ne_nil hQ
    simpa [F1] using hql
  have hcM : c ∉ a :: M := by
    intro hm
    rcases List.mem_cons.1 hm with e | e
    · exact hac e.symm
    · exact hnd1.2.1 e
  rw [heq] at hcM
  simp only [F1, List.mem_cons, not_or] at hcM
  rcases H.S_cases hs hc with e | e | e
  · exact hcM.2.1 e
  · subst e
    exact H.not_adj (hlast q hql) hlink
  · exact hcM.1 e

theorem Hyp.F2_not_th1 (H : Hyp adj v s0 s1 s2) {p : Fin n × List (Fin n)}
    (hp : p ∈ Pr adj v s0 s1 s2) {π : List (Fin n)} (hπ : π ∈ D1 adj v s0 s1 s2) :
    th1 π ≠ F2 s0 s1 s2 p := by
  obtain ⟨s, Q⟩ := p
  obtain ⟨hs, hQ, -, -, hQS, -, hlast⟩ := hp
  have hch := hπ.1.1.2.1
  obtain ⟨s', Q', hs', rfl, hQ', -⟩ := H.shape1 hπ
  rw [th1_eq]
  intro heq
  simp only [F2, List.cons.injEq] at heq
  obtain ⟨-, -, rfl, rfl⟩ := heq
  obtain ⟨q, hq, hql⟩ := getLast?_mem_notS hQ _ (fun x hx => (hQS x hx).1)
  rw [show s' :: (Q' ++ [nx s0 s1 s2 s', nx s0 s1 s2 (nx s0 s1 s2 s')]) =
      (s' :: Q') ++ [nx s0 s1 s2 s', nx s0 s1 s2 (nx s0 s1 s2 s')] by simp] at hch
  have hlink := (List.isChain_append.1 hch).2.2 q (by
    obtain ⟨m, Q'', rfl⟩ := List.exists_cons_of_ne_nil hQ'
    rw [List.getLast?_cons_cons]
    exact hql) (nx s0 s1 s2 s') (by simp)
  exact H.not_adj (hlast q hql) hlink

/-! ## At least four pairs -/

theorem Hyp.nx0 (H : Hyp adj v s0 s1 s2) : nx s0 s1 s2 s0 = s1 := by simp [nx]
theorem Hyp.nx1 (H : Hyp adj v s0 s1 s2) : nx s0 s1 s2 s1 = s2 := by simp [nx, H.ne01.symm]
theorem Hyp.nx2' (H : Hyp adj v s0 s1 s2) : nx s0 s1 s2 s2 = s0 := by
  simp [nx, H.ne20, H.ne12.symm]

theorem Pr_finite (adj : Fin n → Fin n → Prop) (v s0 s1 s2 : Fin n) :
    (Pr adj v s0 s1 s2).Finite := by
  refine (Set.finite_univ.prod nodup_finite).subset ?_
  intro p hp
  exact ⟨Set.mem_univ _, hp.2.2.1⟩

/-- The pair attached to three outside out-neighbours `x0`, `x1`, `x2` of `s0`, `s1`, `s2`. -/
noncomputable def pairOf (adj : Fin n → Fin n → Prop) (s0 s1 s2 x0 x1 x2 : Fin n) :
    Fin n × List (Fin n) := by
  classical
  exact if x0 = x1 then (s0, [x0]) else if x1 = x2 then (s1, [x1]) else
    if x2 = x0 then (s2, [x2]) else if adj x0 x1 then (s0, [x0, x1]) else
    if adj x1 x2 then (s1, [x1, x2]) else if adj x2 x0 then (s2, [x2, x0]) else
    (s0, [x0, x2, x1])

theorem Hyp.pairOf_spec (H : Hyp adj v s0 s1 s2) {x0 x1 x2 : Fin n} (h0 : adj s0 x0)
    (h1 : adj s1 x1) (h2 : adj s2 x2) (n0 : ¬ InS s0 s1 s2 x0) (n1 : ¬ InS s0 s1 s2 x1)
    (n2 : ¬ InS s0 s1 s2 x2) :
    pairOf adj s0 s1 s2 x0 x1 x2 ∈ Pr adj v s0 s1 s2 ∧
      (((pairOf adj s0 s1 s2 x0 x1 x2).1 = s0 ∧
          (pairOf adj s0 s1 s2 x0 x1 x2).2.head? = some x0 ∧
          (pairOf adj s0 s1 s2 x0 x1 x2).2.getLast? = some x1) ∨
        ((pairOf adj s0 s1 s2 x0 x1 x2).1 = s1 ∧
          (pairOf adj s0 s1 s2 x0 x1 x2).2.head? = some x1 ∧
          (pairOf adj s0 s1 s2 x0 x1 x2).2.getLast? = some x2) ∨
        ((pairOf adj s0 s1 s2 x0 x1 x2).1 = s2 ∧
          (pairOf adj s0 s1 s2 x0 x1 x2).2.head? = some x2 ∧
          (pairOf adj s0 s1 s2 x0 x1 x2).2.getLast? = some x0)) := by
  have S0 : InS s0 s1 s2 s0 := Or.inl rfl
  have S1 : InS s0 s1 s2 s1 := Or.inr (Or.inl rfl)
  have S2 : InS s0 s1 s2 s2 := Or.inr (Or.inr rfl)
  have v0 := H.ne_v_of_adj S0 h0
  have v1 := H.ne_v_of_adj S1 h1
  have v2 := H.ne_v_of_adj S2 h2
  have e0 := H.nx0
  have e1 := H.nx1
  have e2 := H.nx2'
  unfold pairOf
  split_ifs with c01 c12 c20 a01 a12 a20
  · subst c01
    refine ⟨⟨S0, by simp, by simp, by simp, by simp [n0, v0], by simpa using h0,
      by simpa [e0] using h1⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · subst c12
    refine ⟨⟨S1, by simp, by simp, by simp, by simp [n1, v1], by simpa using h1,
      by simpa [e1] using h2⟩, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  · subst c20
    refine ⟨⟨S2, by simp, by simp, by simp, by simp [n2, v2], by simpa using h2,
      by simpa [e2] using h0⟩, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
  · refine ⟨⟨S0, by simp, by simp [c01], List.isChain_pair.2 a01, by simp [n0, v0, n1, v1],
      by simpa using h0, by simpa [e0] using h1⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · refine ⟨⟨S1, by simp, by simp [c12], List.isChain_pair.2 a12, by simp [n1, v1, n2, v2],
      by simpa using h1, by simpa [e1] using h2⟩, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  · refine ⟨⟨S2, by simp, by simp [c20], List.isChain_pair.2 a20, by simp [n2, v2, n0, v0],
      by simpa using h2, by simpa [e2] using h0⟩, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
  · have b02 : adj x0 x2 := H.adj_of_not c20 a20
    have b21 : adj x2 x1 := H.adj_of_not c12 a12
    refine ⟨⟨S0, by simp, ?_, ?_, by simp [n0, v0, n1, v1, n2, v2],
      by simpa using h0, by simpa [e0] using h1⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨fun e => c20 e.symm, c01⟩, fun e => c12 e.symm⟩
    · exact List.isChain_cons_cons.2 ⟨b02, List.isChain_pair.2 b21⟩

theorem bit_eq {a b : Fin n} (hab : a ≠ b) {β β' : Bool}
    (h : (if β then a else b) = (if β' then a else b)) : β = β' := by
  cases β <;> cases β' <;> simp_all [hab.symm]

theorem Hyp.four_le_ncard_Pr (H : Hyp adj v s0 s1 s2) : 4 ≤ (Pr adj v s0 s1 s2).ncard := by
  classical
  have S0 : InS s0 s1 s2 s0 := Or.inl rfl
  have S1 : InS s0 s1 s2 s1 := Or.inr (Or.inl rfl)
  have S2 : InS s0 s1 s2 s2 := Or.inr (Or.inr rfl)
  obtain ⟨a0, b0, hab0, ha0, hb0, na0, nb0⟩ := H.exists_two S0
  obtain ⟨a1, b1, hab1, ha1, hb1, na1, nb1⟩ := H.exists_two S1
  obtain ⟨a2, b2, hab2, ha2, hb2, na2, nb2⟩ := H.exists_two S2
  let X0 : Bool × Bool × Bool → Fin n := fun c => if c.1 then a0 else b0
  let X1 : Bool × Bool × Bool → Fin n := fun c => if c.2.1 then a1 else b1
  let X2 : Bool × Bool × Bool → Fin n := fun c => if c.2.2 then a2 else b2
  have hX0 : ∀ c, adj s0 (X0 c) ∧ ¬ InS s0 s1 s2 (X0 c) := by
    intro c
    simp only [X0]
    split_ifs
    · exact ⟨ha0, na0⟩
    · exact ⟨hb0, nb0⟩
  have hX1 : ∀ c, adj s1 (X1 c) ∧ ¬ InS s0 s1 s2 (X1 c) := by
    intro c
    simp only [X1]
    split_ifs
    · exact ⟨ha1, na1⟩
    · exact ⟨hb1, nb1⟩
  have hX2 : ∀ c, adj s2 (X2 c) ∧ ¬ InS s0 s1 s2 (X2 c) := by
    intro c
    simp only [X2]
    split_ifs
    · exact ⟨ha2, na2⟩
    · exact ⟨hb2, nb2⟩
  let T : Bool × Bool × Bool → Fin n × List (Fin n) := fun c =>
    pairOf adj s0 s1 s2 (X0 c) (X1 c) (X2 c)
  have hT : ∀ c, T c ∈ Pr adj v s0 s1 s2 ∧
      (((T c).1 = s0 ∧ (T c).2.head? = some (X0 c) ∧ (T c).2.getLast? = some (X1 c)) ∨
        ((T c).1 = s1 ∧ (T c).2.head? = some (X1 c) ∧ (T c).2.getLast? = some (X2 c)) ∨
        ((T c).1 = s2 ∧ (T c).2.head? = some (X2 c) ∧ (T c).2.getLast? = some (X0 c))) :=
    fun c => H.pairOf_spec (hX0 c).1 (hX1 c).1 (hX2 c).1 (hX0 c).2 (hX1 c).2 (hX2 c).2
  have h01 := H.ne01
  have h12 := H.ne12
  have h20 := H.ne20
  have hfib : ∀ p ∈ Finset.univ.image T,
      (Finset.univ.filter (fun c => T c = p)).card ≤ 2 := by
    intro p hp
    obtain ⟨c0, -, rfl⟩ := Finset.mem_image.1 hp
    have hle : ∀ f : Bool × Bool × Bool → Bool,
        Set.InjOn f ↑(Finset.univ.filter (fun c => T c = T c0)) →
        (Finset.univ.filter (fun c => T c = T c0)).card ≤ 2 := by
      intro f hf
      have := Finset.card_le_card_of_injOn f (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hf
      simpa using this
    rcases (hT c0).2 with ⟨e, -, -⟩ | ⟨e, -, -⟩ | ⟨e, -, -⟩
    · refine hle (fun c => c.2.2) ?_
      intro c hc c' hc' hf
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
      have k : ∀ d, T d = T c0 → X0 d = X0 c0 ∧ X1 d = X1 c0 := by
        intro d hd
        rcases (hT d).2 with ⟨_, f1, f2⟩ | ⟨g, -, -⟩ | ⟨g, -, -⟩
        · rcases (hT c0).2 with ⟨_, g1, g2⟩ | ⟨g, -, -⟩ | ⟨g, -, -⟩
          · rw [hd] at f1 f2
            exact ⟨Option.some.inj (f1.symm.trans g1), Option.some.inj (f2.symm.trans g2)⟩
          · exact absurd (e.symm.trans g) h01
          · exact absurd (e.symm.trans g) h20.symm
        · rw [hd] at g
          exact absurd (e.symm.trans g) h01
        · rw [hd] at g
          exact absurd (e.symm.trans g) h20.symm
      obtain ⟨k1, k2⟩ := k c hc
      obtain ⟨k1', k2'⟩ := k c' hc'
      have u1 := bit_eq hab0 (k1.trans k1'.symm)
      have u2 := bit_eq hab1 (k2.trans k2'.symm)
      exact Prod.ext u1 (Prod.ext u2 hf)
    · refine hle (fun c => c.1) ?_
      intro c hc c' hc' hf
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
      have k : ∀ d, T d = T c0 → X1 d = X1 c0 ∧ X2 d = X2 c0 := by
        intro d hd
        rcases (hT d).2 with ⟨g, -, -⟩ | ⟨_, f1, f2⟩ | ⟨g, -, -⟩
        · rw [hd] at g
          exact absurd (e.symm.trans g) h01.symm
        · rcases (hT c0).2 with ⟨g, -, -⟩ | ⟨_, g1, g2⟩ | ⟨g, -, -⟩
          · exact absurd (e.symm.trans g) h01.symm
          · rw [hd] at f1 f2
            exact ⟨Option.some.inj (f1.symm.trans g1), Option.some.inj (f2.symm.trans g2)⟩
          · exact absurd (e.symm.trans g) h12
        · rw [hd] at g
          exact absurd (e.symm.trans g) h12
      obtain ⟨k1, k2⟩ := k c hc
      obtain ⟨k1', k2'⟩ := k c' hc'
      have u1 := bit_eq hab1 (k1.trans k1'.symm)
      have u2 := bit_eq hab2 (k2.trans k2'.symm)
      exact Prod.ext hf (Prod.ext u1 u2)
    · refine hle (fun c => c.2.1) ?_
      intro c hc c' hc' hf
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
      have k : ∀ d, T d = T c0 → X2 d = X2 c0 ∧ X0 d = X0 c0 := by
        intro d hd
        rcases (hT d).2 with ⟨g, -, -⟩ | ⟨g, -, -⟩ | ⟨_, f1, f2⟩
        · rw [hd] at g
          exact absurd (e.symm.trans g) h20
        · rw [hd] at g
          exact absurd (e.symm.trans g) h12.symm
        · rcases (hT c0).2 with ⟨g, -, -⟩ | ⟨g, -, -⟩ | ⟨_, g1, g2⟩
          · exact absurd (e.symm.trans g) h20
          · exact absurd (e.symm.trans g) h12.symm
          · rw [hd] at f1 f2
            exact ⟨Option.some.inj (f1.symm.trans g1), Option.some.inj (f2.symm.trans g2)⟩
      obtain ⟨k1, k2⟩ := k c hc
      obtain ⟨k1', k2'⟩ := k c' hc'
      have u1 := bit_eq hab2 (k1.trans k1'.symm)
      have u2 := bit_eq hab0 (k2.trans k2'.symm)
      exact Prod.ext u2 (Prod.ext hf u1)
  have h8 := Finset.card_le_mul_card_image (f := T) Finset.univ 2 hfib
  have hcard : (Finset.univ : Finset (Bool × Bool × Bool)).card = 8 := by rfl
  have hsub : (↑(Finset.univ.image T) : Set (Fin n × List (Fin n))) ⊆ Pr adj v s0 s1 s2 := by
    intro p hp
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
    exact (hT c).1
  have := Set.ncard_le_ncard hsub (Pr_finite adj v s0 s1 s2)
  rw [Set.ncard_coe_finset] at this
  omega

end OMA.Reid.Cyc

/-!
# Lemma CYC, part E: the count `|Neg| + 1 ≤ |Pos|`
-/

namespace OMA.Reid.Cyc

open OMA.S_opg_adams_conjecture OMA.AdamBridge

variable {n : ℕ} {adj : Fin n → Fin n → Prop} {v s0 s1 s2 : Fin n}

theorem Pos_finite (adj : Fin n → Fin n → Prop) (v s0 s1 s2 : Fin n) :
    (Pos adj v s0 s1 s2).Finite :=
  nodup_finite.subset fun _ h => h.1

theorem Neg_finite (adj : Fin n → Fin n → Prop) (v s0 s1 s2 : Fin n) :
    (Neg adj v s0 s1 s2).Finite :=
  nodup_finite.subset fun _ h => h.1

/-! ## The six paths inside the triangle -/

theorem Hyp.negS_shape (H : Hyp adj v s0 s1 s2) {π : List (Fin n)}
    (hπ : π ∈ NegS adj v s0 s1 s2) :
    ∃ a, InS s0 s1 s2 a ∧ (π = [a, nx s0 s1 s2 a] ∨
      π = [a, nx s0 s1 s2 a, nx s0 s1 s2 (nx s0 s1 s2 a)]) := by
  obtain ⟨hN, hall⟩ := hπ
  obtain ⟨a, c, M, ha, hc, hac, rfl⟩ := neg_shape hN
  obtain ⟨hnd, hch, -, -⟩ := hN
  refine ⟨a, ha, ?_⟩
  rcases M with _ | ⟨m, M'⟩
  · left
    have := (H.adj_S_iff ha hc).1 (List.isChain_pair.1 hch)
    rw [this]
    rfl
  have hm : InS s0 s1 s2 m := hall m (by simp)
  have hm' : m = nx s0 s1 s2 a :=
    (H.adj_S_iff ha hm).1 (List.isChain_cons_cons.1 hch).1
  subst hm'
  rcases M' with _ | ⟨m', M''⟩
  · right
    have hch2 := (List.isChain_cons_cons.1 hch).2
    have := (H.adj_S_iff hm hc).1 (List.isChain_pair.1 hch2)
    rw [this]
    rfl
  exfalso
  have hm2 : InS s0 s1 s2 m' := hall m' (by simp)
  have hch2 := (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 hch).2).1
  have hm2' : m' = nx s0 s1 s2 (nx s0 s1 s2 a) := (H.adj_S_iff hm hm2).1 hch2
  subst hm2'
  have hnd1 := nodup_ends hnd
  rcases H.S_cases ha hc with e | e | e
  · exact hac e.symm
  · subst e
    exact (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1 (by simp)
  · subst e
    exact (List.nodup_cons.1 (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).2).1 (by simp)

theorem Hyp.ncard_negS (H : Hyp adj v s0 s1 s2) : (NegS adj v s0 s1 s2).ncard ≤ 6 := by
  classical
  let L : Finset (List (Fin n)) :=
    {[s0, s1], [s1, s2], [s2, s0], [s0, s1, s2], [s1, s2, s0], [s2, s0, s1]}
  have hsub : NegS adj v s0 s1 s2 ⊆ ↑L := by
    intro π hπ
    obtain ⟨a, ha, h⟩ := H.negS_shape hπ
    have e0 := H.nx0
    have e1 := H.nx1
    have e2 := H.nx2'
    simp only [L, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rcases ha with rfl | rfl | rfl <;> rcases h with rfl | rfl <;> simp [e0, e1, e2]
  have := Set.ncard_le_ncard hsub (Finset.finite_toSet L)
  rw [Set.ncard_coe_finset] at this
  exact this.trans Finset.card_le_six

/-! ## The cover of `Neg` -/

theorem Hyp.neg_cover (H : Hyp adj v s0 s1 s2) :
    Neg adj v s0 s1 s2 ⊆ NegS adj v s0 s1 s2 ∪ (D0 adj v s0 s1 s2 ∪ D1 adj v s0 s1 s2 ∪
      D2a adj v s0 s1 s2 ∪ D2b adj v s0 s1 s2) := by
  classical
  intro π hπ
  by_cases hall : ∀ x ∈ π, InS s0 s1 s2 x
  · exact Or.inl ⟨hπ, hall⟩
  right
  push Not at hall
  have hO : π ∈ NegO adj v s0 s1 s2 := ⟨hπ, hall⟩
  obtain ⟨a, c, M, -, -, -, e⟩ := neg_shape hπ
  have hpen : π.dropLast.getLast? = some ((a :: M).getLast (List.cons_ne_nil _ _)) := by
    rw [e, dropLast_cons_concat]
    exact List.getLast?_eq_some_getLast _
  by_cases hq : InS s0 s1 s2 ((a :: M).getLast (List.cons_ne_nil _ _))
  · exact Or.inl (Or.inl (Or.inr ⟨hO, _, hpen, hq⟩))
  by_cases hc2 : Cond2 adj s0 s1 s2 π
  · by_cases hz : zz adj v s0 s1 s2 π ∈ π
    · exact Or.inr ⟨hO, hc2, hz⟩
    · exact Or.inl (Or.inr ⟨hO, hc2, hz⟩)
  · exact Or.inl (Or.inl (Or.inl ⟨hO, ⟨_, hpen, hq⟩, hc2⟩))

/-! ## The count -/

theorem disjoint_of_pred {A B : Set (List (Fin n))} (P : List (Fin n) → Prop)
    (hA : ∀ x ∈ A, P x) (hB : ∀ x ∈ B, ¬ P x) : Disjoint A B :=
  Set.disjoint_left.2 fun x hx hx' => hB x hx' (hA x hx)

theorem Hyp.count (H : Hyp adj v s0 s1 s2) :
    (Neg adj v s0 s1 s2).ncard + 1 ≤ (Pos adj v s0 s1 s2).ncard := by
  set I0 := List.dropLast '' D0 adj v s0 s1 s2 with hI0
  set I1 := th1 '' D1 adj v s0 s1 s2 with hI1
  set I2a := th2a adj v s0 s1 s2 '' D2a adj v s0 s1 s2 with hI2a
  set I2b := th2b adj v s0 s1 s2 '' D2b adj v s0 s1 s2 with hI2b
  set J1 := F1 s0 s1 s2 '' Pr adj v s0 s1 s2 with hJ1
  set J2 := F2 s0 s1 s2 '' Pr adj v s0 s1 s2 with hJ2
  have hPf := Pos_finite adj v s0 s1 s2
  have sI0 : I0 ⊆ Pos adj v s0 s1 s2 := by
    rintro _ ⟨π, hπ, rfl⟩
    exact H.th0_pos hπ
  have sI1 : I1 ⊆ Pos adj v s0 s1 s2 := by
    rintro _ ⟨π, hπ, rfl⟩
    exact H.th1_pos hπ
  have sI2a : I2a ⊆ Pos adj v s0 s1 s2 := by
    rintro _ ⟨π, hπ, rfl⟩
    exact H.th2a_pos hπ
  have sI2b : I2b ⊆ Pos adj v s0 s1 s2 := by
    rintro _ ⟨π, hπ, rfl⟩
    exact H.th2b_pos hπ
  have sJ1 : J1 ⊆ Pos adj v s0 s1 s2 := by
    rintro _ ⟨p, hp, rfl⟩
    exact H.F1_pos hp
  have sJ2 : J2 ⊆ Pos adj v s0 s1 s2 := by
    rintro _ ⟨p, hp, rfl⟩
    exact H.F2_pos hp
  -- the two families: not all of the triangle, all of the triangle
  have dU : Disjoint (I0 ∪ J1) ((I1 ∪ J2) ∪ (I2a ∪ I2b)) := by
    refine disjoint_of_pred (fun ρ => ¬ AllS s0 s1 s2 ρ) ?_ ?_
    · rintro _ (⟨π, hπ, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact H.th0_notAllS hπ
      · exact H.F1_notAllS hp
    · rintro _ ((⟨π, hπ, rfl⟩ | ⟨p, hp, rfl⟩) | (⟨π, hπ, rfl⟩ | ⟨π, hπ, rfl⟩)) h <;>
        apply h
      · exact (H.th1_sig hπ).1
      · exact H.F2_allS hp
      · exact (H.th2a_sig hπ).1
      · exact (H.th2b_sig hπ).1
  have d0 : Disjoint I0 J1 := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨π, hπ, rfl⟩ ⟨p, hp, e⟩
    exact H.F1_not_th0 hp hπ e.symm
  have d1 : Disjoint I1 J2 := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨π, hπ, rfl⟩ ⟨p, hp, e⟩
    exact H.F2_not_th1 hp hπ e.symm
  have d2 : Disjoint I2a I2b := by
    refine disjoint_of_pred (fun ρ => ∃ b, ρ[1]? = some b ∧ InS s0 s1 s2 b) ?_ ?_
    · rintro _ ⟨π, hπ, rfl⟩
      exact (H.th2a_sig hπ).2.1
    · rintro _ ⟨π, hπ, rfl⟩ ⟨b, hb, hbS⟩
      obtain ⟨b', hb', hbS'⟩ := (H.th2b_sig hπ).2
      rw [hb] at hb'
      cases hb'
      exact hbS' hbS
  have d3 : Disjoint (I1 ∪ J2) (I2a ∪ I2b) := by
    refine disjoint_of_pred (fun ρ => (∃ b, ρ[1]? = some b ∧ InS s0 s1 s2 b) ∧
      ∃ c, ρ[2]? = some c ∧ InS s0 s1 s2 c) ?_ ?_
    · rintro _ (⟨π, hπ, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact (H.th1_sig hπ).2
      · obtain ⟨s, Q⟩ := p
        exact ⟨⟨_, rfl, H.nx_mem (H.nx_mem hp.1)⟩, ⟨_, rfl, hp.1⟩⟩
    · rintro _ (⟨π, hπ, rfl⟩ | ⟨π, hπ, rfl⟩) ⟨⟨b, hb, hbS⟩, c, hc, hcS⟩
      · obtain ⟨c', hc', hcS'⟩ := (H.th2a_sig hπ).2.2
        rw [hc] at hc'
        cases hc'
        exact hcS' hcS
      · obtain ⟨b', hb', hbS'⟩ := (H.th2b_sig hπ).2
        rw [hb] at hb'
        cases hb'
        exact hbS' hbS
  have fin : ∀ X : Set (List (Fin n)), X ⊆ Pos adj v s0 s1 s2 → X.Finite :=
    fun X hX => hPf.subset hX
  have cU : (I0 ∪ J1).ncard = I0.ncard + J1.ncard :=
    Set.ncard_union_eq d0 (fin _ sI0) (fin _ sJ1)
  have cV1 : (I1 ∪ J2).ncard = I1.ncard + J2.ncard :=
    Set.ncard_union_eq d1 (fin _ sI1) (fin _ sJ2)
  have cV2 : (I2a ∪ I2b).ncard = I2a.ncard + I2b.ncard :=
    Set.ncard_union_eq d2 (fin _ sI2a) (fin _ sI2b)
  have cV : ((I1 ∪ J2) ∪ (I2a ∪ I2b)).ncard = (I1 ∪ J2).ncard + (I2a ∪ I2b).ncard :=
    Set.ncard_union_eq d3 (fin _ (Set.union_subset sI1 sJ2)) (fin _ (Set.union_subset sI2a sI2b))
  have sV : (I1 ∪ J2) ∪ (I2a ∪ I2b) ⊆ Pos adj v s0 s1 s2 :=
    Set.union_subset (Set.union_subset sI1 sJ2) (Set.union_subset sI2a sI2b)
  have cAll : ((I0 ∪ J1) ∪ ((I1 ∪ J2) ∪ (I2a ∪ I2b))).ncard =
      (I0 ∪ J1).ncard + ((I1 ∪ J2) ∪ (I2a ∪ I2b)).ncard :=
    Set.ncard_union_eq dU (fin _ (Set.union_subset sI0 sJ1)) (fin _ sV)
  have hPos : ((I0 ∪ J1) ∪ ((I1 ∪ J2) ∪ (I2a ∪ I2b))).ncard ≤ (Pos adj v s0 s1 s2).ncard :=
    Set.ncard_le_ncard (Set.union_subset (Set.union_subset sI0 sJ1) sV) hPf
  -- the images have the sizes of the pieces
  have e0 : I0.ncard = (D0 adj v s0 s1 s2).ncard := H.th0_injOn.ncard_image
  have e1 : I1.ncard = (D1 adj v s0 s1 s2).ncard := (th1_injOn _).ncard_image
  have e2a : I2a.ncard = (D2a adj v s0 s1 s2).ncard := (th2a_injOn adj v s0 s1 s2 _).ncard_image
  have e2b : I2b.ncard = (D2b adj v s0 s1 s2).ncard := H.th2b_injOn.ncard_image
  have f1 : J1.ncard = (Pr adj v s0 s1 s2).ncard := Set.ncard_image_of_injective _ F1_injective
  have f2 : J2.ncard = (Pr adj v s0 s1 s2).ncard := Set.ncard_image_of_injective _ F2_injective
  have h4 := H.four_le_ncard_Pr
  have h6 := H.ncard_negS
  -- the cover
  have hNf := Neg_finite adj v s0 s1 s2
  have hcov := Set.ncard_le_ncard H.neg_cover (by
    refine Set.Finite.union (hNf.subset fun _ h => h.1) ?_
    refine Set.Finite.union (Set.Finite.union (Set.Finite.union ?_ ?_) ?_) ?_ <;>
      exact hNf.subset fun _ h => h.1.1)
  have u1 := Set.ncard_union_le (NegS adj v s0 s1 s2) (D0 adj v s0 s1 s2 ∪ D1 adj v s0 s1 s2 ∪
    D2a adj v s0 s1 s2 ∪ D2b adj v s0 s1 s2)
  have u2 := Set.ncard_union_le (D0 adj v s0 s1 s2 ∪ D1 adj v s0 s1 s2 ∪ D2a adj v s0 s1 s2)
    (D2b adj v s0 s1 s2)
  have u3 := Set.ncard_union_le (D0 adj v s0 s1 s2 ∪ D1 adj v s0 s1 s2) (D2a adj v s0 s1 s2)
  have u4 := Set.ncard_union_le (D0 adj v s0 s1 s2) (D1 adj v s0 s1 s2)
  omega

end OMA.Reid.Cyc

/-!
# Lemma CYC

A vertex `v` whose out-neighbours are exactly `s0`, `s1`, `s2`, forming a directed triangle in
which each vertex has two out-neighbours outside the triangle, has some `i` with
`pathCount adj v s_i ≤ pathCount adj s_i v`.

The paths from `s` to `v` are the `Pos` paths starting at `s` (append `v`); the paths from `v` to
`s` other than `[v, s]` are the `Neg` paths ending at `s` (prepend `v`). The count
`|Neg| + 1 ≤ |Pos|` (`Hyp.count`) then gives the conclusion by summing over the triangle.
-/

namespace OMA.Reid.Cyc

open OMA.S_opg_adams_conjecture OMA.AdamBridge

variable {n : ℕ} {adj : Fin n → Fin n → Prop} {v s0 s1 s2 : Fin n}

/-- `Pos` paths starting at `s`. -/
def PosAt (adj : Fin n → Fin n → Prop) (v s0 s1 s2 s : Fin n) : Set (List (Fin n)) :=
  {ρ | ρ.Nodup ∧ ρ.IsChain adj ∧ v ∉ ρ ∧ ρ.head? = some s ∧
    ∃ q, ¬ InS s0 s1 s2 q ∧ ρ.getLast? = some q}

/-- `Neg` paths ending at `s`. -/
def NegAt (adj : Fin n → Fin n → Prop) (v s0 s1 s2 s : Fin n) : Set (List (Fin n)) :=
  {π | π.Nodup ∧ π.IsChain adj ∧ v ∉ π ∧ (∃ a, InS s0 s1 s2 a ∧ a ≠ s ∧ π.head? = some a) ∧
    π.getLast? = some s}

theorem Hyp.pathSet_to_v (H : Hyp adj v s0 s1 s2) {s : Fin n} (hs : InS s0 s1 s2 s) :
    pathSet adj s v = (fun ρ => ρ ++ [v]) '' PosAt adj v s0 s1 s2 s := by
  ext l
  constructor
  · rintro ⟨hnd, hch, hh, hl⟩
    obtain ⟨M, rfl⟩ := decomp hh hl (H.ne_v hs)
    have hnd1 := nodup_ends hnd
    rw [← List.cons_append] at hch
    have hq := (List.isChain_append.1 hch).2.2 ((s :: M).getLast (List.cons_ne_nil _ _))
      (List.getLast?_eq_some_getLast _) v (by simp)
    refine ⟨s :: M, ⟨hnd.sublist (by simp), hch.left_of_append, ?_, rfl,
      _, (H.of_adj_to_v hq).2, List.getLast?_eq_some_getLast _⟩, by simp⟩
    intro hm
    rcases List.mem_cons.1 hm with e | e
    · exact hnd1.2.2 e.symm
    · exact hnd1.2.1 e
  · rintro ⟨ρ, ⟨hnd, hch, hv, hh, q, hqS, hq⟩, rfl⟩
    have hqv : q ≠ v := by
      rintro rfl
      exact hv (List.mem_of_getLast? hq)
    refine ⟨?_, List.IsChain.append hch (List.isChain_singleton v) ?_, ?_, by simp⟩
    · rw [List.nodup_append]
      refine ⟨hnd, List.nodup_singleton v, ?_⟩
      intro a ha b hb e
      rw [List.mem_singleton] at hb
      subst hb
      subst e
      exact hv ha
    · intro x hx y hy
      rw [hq] at hx
      cases hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact H.adj_to_v hqv hqS
    · obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hh
      rfl

theorem Hyp.pathCount_to_v (H : Hyp adj v s0 s1 s2) {s : Fin n} (hs : InS s0 s1 s2 s) :
    pathCount adj s v = (PosAt adj v s0 s1 s2 s).ncard := by
  rw [pathCount, H.pathSet_to_v hs,
    Set.ncard_image_of_injective _ (fun a b h => List.append_cancel_right h)]

theorem Hyp.pathSet_from_v (H : Hyp adj v s0 s1 s2) {s : Fin n} (hs : InS s0 s1 s2 s) :
    pathSet adj v s = insert [v, s] (List.cons v '' NegAt adj v s0 s1 s2 s) := by
  ext l
  constructor
  · rintro ⟨hnd, hch, hh, hl⟩
    obtain ⟨M, rfl⟩ := decomp hh hl (H.ne_v hs).symm
    rcases M with _ | ⟨m, M'⟩
    · exact Or.inl rfl
    right
    have hm : InS s0 s1 s2 m := (H.out m).1 (List.isChain_cons_cons.1 hch).1
    have hnd' := (List.nodup_cons.1 hnd)
    refine ⟨m :: M' ++ [s], ⟨hnd'.2, (List.isChain_cons_cons.1 hch).2, hnd'.1,
      ⟨m, hm, ?_, rfl⟩, ?_⟩, rfl⟩
    · exact (nodup_ends hnd'.2).2.2
    · rw [List.getLast?_concat]
  · rintro (rfl | ⟨π, ⟨hnd, hch, hv, ⟨a, ha, has, hh⟩, hl⟩, rfl⟩)
    · exact pair_mem_pathSet adj v s (H.adj_v hs) (H.ne_v hs).symm
    · obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hh
      refine ⟨List.nodup_cons.2 ⟨hv, hnd⟩, List.isChain_cons_cons.2 ⟨H.adj_v ha, hch⟩, rfl, ?_⟩
      rw [List.getLast?_cons_cons]
      exact hl

theorem Hyp.pathCount_from_v (H : Hyp adj v s0 s1 s2) {s : Fin n} (hs : InS s0 s1 s2 s) :
    pathCount adj v s = (NegAt adj v s0 s1 s2 s).ncard + 1 := by
  have hfin : (NegAt adj v s0 s1 s2 s).Finite := nodup_finite.subset fun _ h => h.1
  have hnot : [v, s] ∉ List.cons v '' NegAt adj v s0 s1 s2 s := by
    rintro ⟨π, ⟨-, -, -, ⟨a, -, has, hh⟩, -⟩, e⟩
    simp only [List.cons.injEq, true_and] at e
    subst e
    simp only [List.head?_cons, Option.some.injEq] at hh
    exact has hh.symm
  rw [pathCount, H.pathSet_from_v hs, Set.ncard_insert_of_notMem hnot (hfin.image _),
    Set.ncard_image_of_injective _ List.cons_injective]

theorem Hyp.pos_sub (H : Hyp adj v s0 s1 s2) :
    Pos adj v s0 s1 s2 ⊆ PosAt adj v s0 s1 s2 s0 ∪ PosAt adj v s0 s1 s2 s1 ∪
      PosAt adj v s0 s1 s2 s2 := by
  rintro ρ ⟨hnd, hch, hv, ⟨a, ha, hh⟩, hl⟩
  rcases ha with rfl | rfl | rfl
  · exact Or.inl (Or.inl ⟨hnd, hch, hv, hh, hl⟩)
  · exact Or.inl (Or.inr ⟨hnd, hch, hv, hh, hl⟩)
  · exact Or.inr ⟨hnd, hch, hv, hh, hl⟩

theorem Hyp.negAt_sub (H : Hyp adj v s0 s1 s2) {s : Fin n} (hs : InS s0 s1 s2 s) :
    NegAt adj v s0 s1 s2 s ⊆ Neg adj v s0 s1 s2 := by
  rintro π ⟨hnd, hch, hv, ⟨a, ha, has, hh⟩, hl⟩
  exact ⟨hnd, hch, hv, a, s, ha, hs, has, hh, hl⟩

theorem negAt_disjoint {s s' : Fin n} (hss : s ≠ s') :
    Disjoint (NegAt adj v s0 s1 s2 s) (NegAt adj v s0 s1 s2 s') := by
  refine Set.disjoint_left.2 ?_
  rintro π ⟨-, -, -, -, hl⟩ ⟨-, -, -, -, hl'⟩
  rw [hl] at hl'
  exact hss (Option.some.inj hl')

theorem Hyp.main (H : Hyp adj v s0 s1 s2) :
    pathCount adj v s0 ≤ pathCount adj s0 v ∨ pathCount adj v s1 ≤ pathCount adj s1 v ∨
      pathCount adj v s2 ≤ pathCount adj s2 v := by
  have S0 : InS s0 s1 s2 s0 := Or.inl rfl
  have S1 : InS s0 s1 s2 s1 := Or.inr (Or.inl rfl)
  have S2 : InS s0 s1 s2 s2 := Or.inr (Or.inr rfl)
  rw [H.pathCount_to_v S0, H.pathCount_to_v S1, H.pathCount_to_v S2, H.pathCount_from_v S0,
    H.pathCount_from_v S1, H.pathCount_from_v S2]
  by_contra hcon
  simp only [not_or, not_le] at hcon
  obtain ⟨c0, c1, c2⟩ := hcon
  have hcount := H.count
  have hNf := Neg_finite adj v s0 s1 s2
  have f0 : (NegAt adj v s0 s1 s2 s0).Finite := hNf.subset (H.negAt_sub S0)
  have f1 : (NegAt adj v s0 s1 s2 s1).Finite := hNf.subset (H.negAt_sub S1)
  have f2 : (NegAt adj v s0 s1 s2 s2).Finite := hNf.subset (H.negAt_sub S2)
  have d01 : Disjoint (NegAt adj v s0 s1 s2 s0) (NegAt adj v s0 s1 s2 s1) :=
    negAt_disjoint H.ne01
  have d2 : Disjoint (NegAt adj v s0 s1 s2 s0 ∪ NegAt adj v s0 s1 s2 s1)
      (NegAt adj v s0 s1 s2 s2) :=
    Set.disjoint_union_left.2 ⟨negAt_disjoint H.ne20.symm, negAt_disjoint H.ne12⟩
  have hN : (NegAt adj v s0 s1 s2 s0 ∪ NegAt adj v s0 s1 s2 s1 ∪
      NegAt adj v s0 s1 s2 s2).ncard ≤ (Neg adj v s0 s1 s2).ncard :=
    Set.ncard_le_ncard (Set.union_subset (Set.union_subset (H.negAt_sub S0) (H.negAt_sub S1))
      (H.negAt_sub S2)) hNf
  rw [Set.ncard_union_eq d2 (f0.union f1) f2, Set.ncard_union_eq d01 f0 f1] at hN
  have hP : (Pos adj v s0 s1 s2).ncard ≤ (PosAt adj v s0 s1 s2 s0 ∪ PosAt adj v s0 s1 s2 s1 ∪
      PosAt adj v s0 s1 s2 s2).ncard := by
    refine Set.ncard_le_ncard H.pos_sub ?_
    refine Set.Finite.union (Set.Finite.union ?_ ?_) ?_ <;>
      exact nodup_finite.subset fun _ h => h.1
  have u1 := Set.ncard_union_le (PosAt adj v s0 s1 s2 s0 ∪ PosAt adj v s0 s1 s2 s1)
    (PosAt adj v s0 s1 s2 s2)
  have u2 := Set.ncard_union_le (PosAt adj v s0 s1 s2 s0) (PosAt adj v s0 s1 s2 s1)
  omega

end OMA.Reid.Cyc

theorem OMA.Reid.cycStmt : OMA.Reid.CycStmt := by
  intro n adj hirr htour v s0 s1 s2 hout h01 h12 h20 htwo
  exact (OMA.Reid.Cyc.Hyp.mk hirr htour hout h01 h12 h20 htwo).main

namespace OMA.Reid

/-- Reid's conjecture (1984): a tournament whose arc-connectivity is exactly three has an arc whose reversal
strictly decreases the number of directed cycles. -/
theorem reid_three : ReidThree :=
  reidThree_of_lemmas cutStmt p4Stmt transStmt cycStmt

end OMA.Reid

theorem OMA.solution : OMA.R_opg_adams_conjecture_R3.H1 := by
  intro n adj hirr htour h3 hex
  exact OMA.Reid.reid_three n adj hirr htour h3 hex
