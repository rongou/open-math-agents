import OMAReductions.R_opg_adams_conjecture_R2

/-!
# Proof of `opg-adams-conjecture.R2.H1`

Ádám's conjecture for a tournament with minimum outdegree three in which the three out-neighbours of every
vertex of outdegree three form a directed triangle.

Let `v` have out-neighbours `s0 -> s1 -> s2 -> s0`. Every `s_i` has outdegree at least three, beats exactly one
other `s_j` and loses to `v`, so it has two out-neighbours outside `{v, s0, s1, s2}`. Under these hypotheses one of
the three arcs `v -> s_i` has at most as many simple paths from `v` to `s_i` as from `s_i` to `v`, and reversing such
an arc strictly decreases the number of directed cycles. Strong connectivity is not used.

The file has three parts.

* `OMA.AdamBridge`: cycles through an arc correspond to paths between its ends, so reversing `a -> b` changes the
  number of cycles by `pathCount adj a b - 1 - pathCount adj b a`.
* `OMA.Reid.Cyc`: the counting argument. The paths from `v` to the `s_i` and back are compared through an explicit
  injective map on duplicate-free vertex lists.
* The final theorem: the hypotheses of the step give the hypotheses of the counting lemma.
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

namespace OMA.Reid

open OMA.S_opg_adams_conjecture OMA.AdamBridge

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

/-- A vertex with at least three out-neighbours that loses to `u` has two out-neighbours different from itself,
from `t` and from `u`. -/
theorem two_out_of_three {n : ℕ} {adj : Fin n → Fin n → Prop} [DecidableRel adj]
    (hirr : ∀ i, ¬ adj i i) (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
    (s t u : Fin n) (hus : adj u s) (h3 : 3 ≤ (Finset.univ.filter (adj s)).card) :
    ∃ p q, p ≠ q ∧ adj s p ∧ adj s q ∧ p ≠ s ∧ p ≠ t ∧ p ≠ u ∧ q ≠ s ∧ q ≠ t ∧ q ≠ u := by
  have hc : 1 < ((Finset.univ.filter (adj s)).erase t).card := by
    have h := Finset.pred_card_le_card_erase (s := Finset.univ.filter (adj s)) (a := t)
    omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hc
  rw [Finset.mem_erase, Finset.mem_filter] at hp hq
  have hsu : ¬ adj s u := by
    intro h
    have hne : s ≠ u := by
      intro e
      rw [e] at h
      exact hirr u h
    exact ((htour s u hne).mp h) hus
  refine ⟨p, q, hpq, hp.2.2, hq.2.2, ?_, hp.1, ?_, ?_, hq.1, ?_⟩
  · intro e
    have h := hp.2.2
    rw [e] at h
    exact hirr s h
  · intro e
    have h := hp.2.2
    rw [e] at h
    exact hsu h
  · intro e
    have h := hq.2.2
    rw [e] at h
    exact hirr s h
  · intro e
    have h := hq.2.2
    rw [e] at h
    exact hsu h

end OMA.Reid

theorem OMA.solution : OMA.R_opg_adams_conjecture_R2.H1 := by
  intro n adj inst hirr htour _ hmin hex hcyc
  obtain ⟨a, ha⟩ := hex
  obtain ⟨x, y, z, hax, hay, haz, hxy, hyz, hzx⟩ := hcyc a ha
  have nxy : x ≠ y := by
    intro e
    rw [e] at hxy
    exact hirr y hxy
  have nyz : y ≠ z := by
    intro e
    rw [e] at hyz
    exact hirr z hyz
  have nzx : z ≠ x := by
    intro e
    rw [e] at hzx
    exact hirr x hzx
  have hcard : ({x, y, z} : Finset (Fin n)).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, nxy, nzx.symm, nyz, rfl⟩
  have hsub : ({x, y, z} : Finset (Fin n)) ⊆ Finset.univ.filter (adj a) := by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hw with h | h | h
    · rw [h]
      exact hax
    · rw [h]
      exact hay
    · rw [h]
      exact haz
  have heq : ({x, y, z} : Finset (Fin n)) = Finset.univ.filter (adj a) :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq (ha.trans hcard.symm))
  have hout : ∀ w, adj a w ↔ w = x ∨ w = y ∨ w = z := by
    intro w
    constructor
    · intro hw
      have hmem : w ∈ ({x, y, z} : Finset (Fin n)) := by
        rw [heq, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hw⟩
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem
    · intro hw
      rcases hw with h | h | h
      · rw [h]
        exact hax
      · rw [h]
        exact hay
      · rw [h]
        exact haz
  have htwo : ∀ s, s = x ∨ s = y ∨ s = z → ∃ p q, p ≠ q ∧ adj s p ∧ adj s q ∧
      p ≠ x ∧ p ≠ y ∧ p ≠ z ∧ q ≠ x ∧ q ≠ y ∧ q ≠ z := by
    intro s hs
    rcases hs with h | h | h
    · rw [h]
      obtain ⟨p, q, hpq, hp, hq, p1, p2, p3, q1, q2, q3⟩ :=
        OMA.Reid.two_out_of_three hirr htour x y z hzx (hmin x)
      exact ⟨p, q, hpq, hp, hq, p1, p2, p3, q1, q2, q3⟩
    · rw [h]
      obtain ⟨p, q, hpq, hp, hq, p1, p2, p3, q1, q2, q3⟩ :=
        OMA.Reid.two_out_of_three hirr htour y z x hxy (hmin y)
      exact ⟨p, q, hpq, hp, hq, p3, p1, p2, q3, q1, q2⟩
    · rw [h]
      obtain ⟨p, q, hpq, hp, hq, p1, p2, p3, q1, q2, q3⟩ :=
        OMA.Reid.two_out_of_three hirr htour z x y hyz (hmin z)
      exact ⟨p, q, hpq, hp, hq, p2, p3, p1, q2, q3, q1⟩
  rcases OMA.Reid.cycStmt n adj hirr htour a x y z hout hxy hyz hzx htwo with h | h | h
  · exact ⟨a, x, hax, OMA.AdamBridge.decrease_of_paths adj hirr htour a x hax h⟩
  · exact ⟨a, y, hay, OMA.AdamBridge.decrease_of_paths adj hirr htour a y hay h⟩
  · exact ⟨a, z, haz, OMA.AdamBridge.decrease_of_paths adj hirr htour a z haz h⟩
