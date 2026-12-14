import OMAStatements.S_opg_adams_conjecture
import Mathlib

/-!
Reduction opg-adams-conjecture.R3: Adam's conjecture for tournaments, split by arc-connectivity.

The arc-connectivity of a tournament is the least number of arcs leaving a nonempty proper vertex
set. `main` proves Adam's conjecture for tournaments of arc-connectivity 0, 1 and 2 and reduces
the rest to two cases.

H1 is the case of arc-connectivity exactly three. This is Reid's conjecture (K. B. Reid,
Monochromatic reachability, complementary cycles, and single arc reversals in tournaments,
Graph Theory Singapore 1983, Lecture Notes in Mathematics 1073, Springer 1984).
H2 is the remainder: non-transitive tournaments of arc-connectivity at least four.

What `main` proves itself:
* arc-connectivity 0 (not strongly connected): by induction on the number of vertices, since
  every directed cycle and every simple path between two vertices of one side of a one-way cut
  stays on that side;
* arc-connectivity 1 and 2 (known results; the case 2 is a theorem of Reid, 1984, as cited in
  C. D. Salas, Adam's Conjecture and Arc Reversal Problems, thesis, CSU San Bernardino 2016):
  a cut lemma (an injection between path sets across the cut) together with the cases of a
  vertex of in-degree 1 or 2.
The tool throughout is the identity: reversing the arc a -> b changes the number of directed
cycles by (number of simple paths from a to b) - (number of simple paths from b to a) - 1.
-/

namespace OMA.R_opg_adams_conjecture_R3

open OMA.S_opg_adams_conjecture (cycles reverse)

/-- Reid's conjecture: Adam's conjecture for tournaments of arc-connectivity exactly three.
Every nonempty proper vertex set has at least three outgoing arcs and some such set has exactly
three. -/
def H1 : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) →
    (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      3 ≤ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}.ncard) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧
      {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}.ncard = 3) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

/-- The remainder: Adam's conjecture for non-transitive tournaments of arc-connectivity at least
four (every nonempty proper vertex set has at least four outgoing arcs). -/
def H2 : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) →
    (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    ¬ (∀ x y z, adj x y → adj y z → adj x z) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      4 ≤ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}.ncard) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

namespace AdamBridge

/-! ## Simple directed paths -/

/-- The simple directed paths from `x` to `y` in the digraph `adj`: the duplicate-free vertex
lists that start at `x`, end at `y`, and have every pair of consecutive vertices adjacent
(`List.IsChain` is the current name of `List.Chain'`). -/
private def pathSet {n : ℕ} (adj : Fin n → Fin n → Prop) (x y : Fin n) : Set (List (Fin n)) :=
  {l | l.Nodup ∧ l.IsChain adj ∧ l.head? = some x ∧ l.getLast? = some y}

/-- The number of simple directed paths from `x` to `y`. -/
private noncomputable def pathCount {n : ℕ} (adj : Fin n → Fin n → Prop) (x y : Fin n) : ℕ :=
  (pathSet adj x y).ncard

/-! ## List facts -/

section ListFacts

variable {α : Type*}

private theorem zip_cons_append_singleton (y : α) : ∀ (x : α) (t : List α),
    (x :: t).zip (t ++ [y]) = (x :: t).zip t ++ [((x :: t).getLast (List.cons_ne_nil x t), y)]
  | x, [] => by simp
  | x, z :: t => by
    rw [List.cons_append, List.zip_cons_cons, zip_cons_append_singleton y z t, List.zip_cons_cons]
    simp

private theorem exists_eq_cons_of_head? {l : List α} {x : α} (hx : l.head? = some x) :
    ∃ t, l = x :: t :=
  List.head?_eq_some_iff.1 hx

/-- The arcs of the closed walk along `l` are the arcs of the path `l` and the closing arc. -/
private theorem mem_zip_rotate_one {l : List α} {x y : α} (hx : l.head? = some x)
    (hy : l.getLast? = some y) (p : α × α) :
    p ∈ l.zip (l.rotate 1) ↔ p ∈ l.zip l.tail ∨ p = (y, x) := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hx
  have hy' : (x :: t).getLast (List.cons_ne_nil x t) = y := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x t)] at hy
    exact Option.some.inj hy
  have hrot : (x :: t).rotate 1 = t ++ [x] := by simp
  rw [hrot, zip_cons_append_singleton, List.mem_append, List.mem_singleton, hy', List.tail_cons]

/-- Rotating a list does not change the arcs of its closed walk. -/
private theorem mem_zip_rotate_rotate (l : List α) (k : ℕ) (p : α × α) :
    p ∈ (l.rotate k).zip ((l.rotate k).rotate 1) ↔ p ∈ l.zip (l.rotate 1) := by
  have h1 : (l.rotate k).rotate 1 = (l.rotate 1).rotate k := by
    rw [List.rotate_rotate, List.rotate_rotate, Nat.add_comm]
  rw [h1, List.zip_eq_zipWith, List.zip_eq_zipWith,
    ← List.zipWith_rotate_distrib _ _ _ _ (by simp), List.mem_rotate]

private theorem isChain_iff_forall_zip_tail (R : α → α → Prop) : ∀ l : List α,
    l.IsChain R ↔ ∀ p ∈ l.zip l.tail, R p.1 p.2
  | [] => by simp
  | [x] => by simp
  | x :: y :: t => by
    rw [List.isChain_cons_cons, isChain_iff_forall_zip_tail R (y :: t)]
    simp

/-- In a duplicate-free list, no arc of the path ends at its first vertex. -/
private theorem snd_ne_of_mem_zip_tail {l : List α} {x : α} (hl : l.Nodup) (hx : l.head? = some x)
    {p : α × α} (hp : p ∈ l.zip l.tail) : p.2 ≠ x := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hx
  intro h
  have h2 : p.2 ∈ t := (List.of_mem_zip hp).2
  rw [h] at h2
  exact (List.nodup_cons.1 hl).1 h2

/-- A duplicate-free list is determined by its first vertex and its set of path arcs. -/
private theorem eq_of_head_of_zip_tail : ∀ (l l' : List α), l.Nodup → l'.Nodup → l.head? = l'.head? →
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
private theorem eq_pair_of_mem_zip_tail {l : List α} {a b : α} (hl : l.Nodup) (ha : l.head? = some a)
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

private theorem pathSet_finite (adj : Fin n → Fin n → Prop) (x y : Fin n) : (pathSet adj x y).Finite := by
  apply (List.finite_length_le (Fin n) n).subset
  intro l hl
  have h := hl.1.length_le_card
  simpa using h

private theorem cycles_finite (adj : Fin n → Fin n → Prop) : (cycles adj).Finite :=
  Set.toFinite _

/-! ## Cycles -/

private theorem mem_cycles_iff (R : Fin n → Fin n → Prop) (C : Finset (Fin n × Fin n)) :
    C ∈ cycles R ↔ (∃ l : List (Fin n), l.Nodup ∧ 3 ≤ l.length ∧
      C = (l.zip (l.rotate 1)).toFinset) ∧ ∀ p ∈ C, R p.1 p.2 := by
  constructor
  · rintro ⟨l, hnd, hlen, hR, rfl⟩
    exact ⟨⟨l, hnd, hlen, rfl⟩, fun p hp => hR p (List.mem_toFinset.1 hp)⟩
  · rintro ⟨⟨l, hnd, hlen, rfl⟩, hR⟩
    exact ⟨l, hnd, hlen, fun p hp => hR p (List.mem_toFinset.2 hp), rfl⟩

/-- (i) The cycles avoiding the arc `(a, b)` are the cycles of the reversed digraph avoiding
`(b, a)`. -/
private theorem cycles_sdiff_eq (adj : Fin n → Fin n → Prop) (a b : Fin n) (hne : a ≠ b)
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

private theorem three_le_length (R : Fin n → Fin n → Prop) (u v : Fin n) (hne : u ≠ v) (hvu : ¬ R v u)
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
private theorem injOn_closing (R : Fin n → Fin n → Prop) (u v : Fin n) :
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
private theorem cycles_inter_eq_image (R : Fin n → Fin n → Prop) (u v : Fin n) (huv : R u v)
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

private theorem ncard_cycles_inter (R : Fin n → Fin n → Prop) (u v : Fin n) (huv : R u v)
    (hvu : ¬ R v u) : (cycles R ∩ {C | (u, v) ∈ C}).ncard = pathCount R v u := by
  rw [cycles_inter_eq_image R u v huv hvu, (injOn_closing R u v).ncard_image]
  rfl

/-- (iii) The paths from `a` to `b` after reversing `a -> b` are the paths from `a` to `b` other
than the single arc. -/
private theorem pathSet_reverse (adj : Fin n → Fin n → Prop) (a b : Fin n) (hne : a ≠ b) :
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

private theorem pair_mem_pathSet (adj : Fin n → Fin n → Prop) (a b : Fin n) (hab : adj a b)
    (hne : a ≠ b) : [a, b] ∈ pathSet adj a b := by
  refine ⟨?_, List.isChain_pair.2 hab, rfl, rfl⟩
  simp [hne]

private theorem one_le_pathCount (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i) (a b : Fin n)
    (hab : adj a b) : 1 ≤ pathCount adj a b := by
  have hne : a ≠ b := by
    rintro rfl
    exact hirr a hab
  exact Nat.one_le_iff_ne_zero.2
    ((Set.ncard_pos (pathSet_finite adj a b)).2 ⟨_, pair_mem_pathSet adj a b hab hne⟩).ne'

private theorem pathCount_reverse (adj : Fin n → Fin n → Prop) (a b : Fin n) (hab : adj a b)
    (hne : a ≠ b) : pathCount (reverse adj a b) a b = pathCount adj a b - 1 := by
  rw [pathCount, pathSet_reverse adj a b hne,
    Set.ncard_sdiff_singleton_of_mem (pair_mem_pathSet adj a b hab hne)]
  rfl

/-! ## The gain identity -/

/-- The gain identity for any digraph and any arc `a -> b` whose reverse `b -> a` is not an arc:
the cycles through `a -> b` match the paths from `b` to `a`, and after the reversal the cycles
through `b -> a` match the paths from `a` to `b` other than the single arc. -/
private theorem gain_identity_of_not_adj {n : ℕ} (adj : Fin n → Fin n → Prop) (a b : Fin n)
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
private theorem gain_identity {n : ℕ} (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (a b : Fin n) (hab : adj a b) :
    (cycles adj).ncard + (pathCount adj a b - 1) =
      (cycles (reverse adj a b)).ncard + pathCount adj b a := by
  have hne : a ≠ b := by
    rintro rfl
    exact hirr a hab
  exact gain_identity_of_not_adj adj a b hab ((htour a b hne).1 hab)

/-- If there are at most as many paths from `a` to `b` as from `b` to `a`, reversing `a -> b`
decreases the number of cycles. -/
private theorem decrease_of_paths {n : ℕ} (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (a b : Fin n) (hab : adj a b)
    (hle : pathCount adj a b ≤ pathCount adj b a) :
    (cycles (reverse adj a b)).ncard < (cycles adj).ncard := by
  have h := gain_identity adj hirr htour a b hab
  have h1 := one_le_pathCount adj hirr a b hab
  omega

/-- The reversal of `a -> b` decreases the number of cycles exactly when there are at most as
many paths from `a` to `b` as from `b` to `a`. -/
private theorem decrease_iff {n : ℕ} (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i)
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

/-! ## Further path API -/

/-- Reversing a path gives a path of the converse digraph. -/
private theorem reverse_mem_pathSet_iff (adj : Fin n → Fin n → Prop) (x y : Fin n) (l : List (Fin n)) :
    l.reverse ∈ pathSet (fun u v => adj v u) y x ↔ l ∈ pathSet adj x y := by
  show (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
  rw [List.nodup_reverse, List.isChain_reverse, List.head?_reverse, List.getLast?_reverse]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h4, h3⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h4, h3⟩⟩

private theorem pathCount_flip (adj : Fin n → Fin n → Prop) (x y : Fin n) :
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

end AdamBridge

namespace Reid.Cut

open OMA.R_opg_adams_conjecture_R3.AdamBridge

open OMA.R_opg_adams_conjecture_R3.AdamBridge

variable {n : ℕ}

/-! ## Splitting off the longest suffix inside `X` -/

/-- `spl X l = (A, S)` with `l = A ++ S`, `S` the longest suffix of `l` inside `X`. -/
private def spl (X : Finset (Fin n)) : List (Fin n) → List (Fin n) × List (Fin n)
  | [] => ([], [])
  | a :: l => if (spl X l).1 = [] ∧ a ∈ X then ([], a :: (spl X l).2)
      else (a :: (spl X l).1, (spl X l).2)

private theorem spl_append (X : Finset (Fin n)) : ∀ l : List (Fin n), (spl X l).1 ++ (spl X l).2 = l
  | [] => rfl
  | a :: l => by
    have ih := spl_append X l
    by_cases h : (spl X l).1 = [] ∧ a ∈ X
    · simp only [spl, if_pos h]
      rw [h.1, List.nil_append] at ih
      rw [List.nil_append, ih]
    · simp only [spl, if_neg h]
      rw [List.cons_append, ih]

private theorem spl_snd (X : Finset (Fin n)) : ∀ l : List (Fin n), ∀ v ∈ (spl X l).2, v ∈ X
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

private theorem spl_fst (X : Finset (Fin n)) : ∀ l : List (Fin n), ∀ v ∈ (spl X l).1.getLast?, v ∉ X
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
private theorem head_split_unique (X : Finset (Fin n)) : ∀ (U1 U2 R1 R2 : List (Fin n)),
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
private theorem first_entry (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) :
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
private noncomputable def phi (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (π : List (Fin n)) :
    List (Fin n) :=
  if 2 ≤ (spl X π).2.length then (spl X π).2.dropLast ++ (spl X π).1
  else @dite _ (∃ w, w ∈ X ∧ (∀ v ∈ (spl X π).2, adj v w) ∧ w ∉ π) (Classical.propDecidable _)
    (fun hw => (spl X π).2 ++ Classical.choose hw :: (spl X π).1)
    (fun _ => (spl X π).2 ++ (spl X π).1.tail)

private theorem phi_eq1 (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (π : List (Fin n))
    (h : 2 ≤ (spl X π).2.length) : phi adj X π = (spl X π).2.dropLast ++ (spl X π).1 := by
  unfold phi
  rw [if_pos h]

private theorem phi_eq2 (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (π : List (Fin n))
    (h : ¬ 2 ≤ (spl X π).2.length)
    (hw : ∃ w, w ∈ X ∧ (∀ v ∈ (spl X π).2, adj v w) ∧ w ∉ π) :
    ∃ w, w ∈ X ∧ (∀ v ∈ (spl X π).2, adj v w) ∧ w ∉ π ∧
      phi adj X π = (spl X π).2 ++ w :: (spl X π).1 := by
  refine ⟨Classical.choose hw, (Classical.choose_spec hw).1, (Classical.choose_spec hw).2.1,
    (Classical.choose_spec hw).2.2, ?_⟩
  unfold phi
  rw [if_neg h, dif_pos hw]

private theorem phi_eq3 (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (π : List (Fin n))
    (h : ¬ 2 ≤ (spl X π).2.length)
    (hw : ¬ ∃ w, w ∈ X ∧ (∀ v ∈ (spl X π).2, adj v w) ∧ w ∉ π) :
    phi adj X π = (spl X π).2 ++ (spl X π).1.tail := by
  unfold phi
  rw [if_neg h, dif_neg hw]

end Reid.Cut

namespace Reid.Cut

open OMA.R_opg_adams_conjecture_R3.AdamBridge

open OMA.R_opg_adams_conjecture_R3.AdamBridge

variable {n : ℕ}

/-- The paths from the head of a backward arc back to its tail. -/
private def OldS (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) : Set (List (Fin n)) :=
  {l | ∃ y x, y ∉ X ∧ x ∈ X ∧ adj y x ∧ l ∈ pathSet adj x y}

/-- No three distinct backward arcs into `x`. -/
private def Hc3a (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (x : Fin n) : Prop :=
  ∀ y1 y2 y3, y1 ∉ X → y2 ∉ X → y3 ∉ X → adj y1 x → adj y2 x → adj y3 x →
    y1 = y2 ∨ y1 = y3 ∨ y2 = y3

/-- The three cases (1), (2a), (2b) of `phi`, in explicit form. -/
private def Shape (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (y x : Fin n)
    (π ρ : List (Fin n)) : Prop :=
  (∃ A U u, π = A ++ (u :: U ++ [x]) ∧ A.head? = some y ∧ 2 ≤ A.length ∧
      (∀ v ∈ u :: U, v ∈ X) ∧ ρ = u :: U ++ A) ∨
  (∃ A w, π = A ++ [x] ∧ A.head? = some y ∧ 2 ≤ A.length ∧ w ∈ X ∧ ρ = x :: w :: A) ∨
  (∃ y' A4 yj, π = y :: y' :: (A4 ++ [yj, x]) ∧ ρ = x :: y' :: (A4 ++ [yj]) ∧ y' ∉ X ∧
      yj ∉ X ∧ adj yj x ∧ Hc3a adj X x ∧ (∀ w ∈ X, adj x w → w ∈ π))

private theorem chain_junction {adj : Fin n → Fin n → Prop} {L1 L2 : List (Fin n)} {a b : Fin n}
    (h : (L1 ++ L2).IsChain adj) (ha : L1.getLast? = some a) (hb : L2.head? = some b) :
    adj a b :=
  (List.isChain_append.1 h).2.2 a ha b hb

private theorem glast {L L0 : List (Fin n)} {b : Fin n} (h : L = L0 ++ [b]) : L.getLast? = some b := by
  rw [h, List.getLast?_concat]

private theorem shape_core (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
    (Hc1 : ∀ y x x', y ∉ X → x ∈ X → x' ∈ X → adj y x → adj y x' → x = x')
    (Hc2 : ∀ y x, y ∉ X → x ∈ X → adj y x → ∃ w, w ∈ X ∧ adj x w)
    (Hc3 : (∀ x y1 y2 y3, x ∈ X → y1 ∉ X → y2 ∉ X → y3 ∉ X → adj y1 x → adj y2 x → adj y3 x →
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
      have hzu := Hc1 y x u hy hx (hUX u (by simp)) hyx hau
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
        exact Hc1 y w x hy hwX hx hyw hyx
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
      obtain ⟨w0, hw0X, hxw0⟩ := Hc2 y x hy hx hyx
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
        have := Hc1 y x y' hy hx hy'X hyx hyy'
        exact hxL' (by simp [this])
      have h3a : Hc3a adj X x := by
        rcases Hc3 with Hc3 | Hc3
        · exact fun y1 y2 y3 => Hc3 x y1 y2 y3 hx
        · exfalso
          obtain ⟨a, b, ha, hb, hab, hbL⟩ := first_entry adj X (y :: (y' :: A4 ++ [yj]))
            hch.left_of_append (fun r hr => by cases hr; exact hy) w0
            (List.mem_cons_of_mem _ (List.mem_append_left _ hw0)) hw0X
          have := Hc3 y x a b hy hx ha hb hyx hab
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
      exact Hc1 y z x hy hzX hx hyz hyx

end Reid.Cut

namespace Reid.Cut

open OMA.R_opg_adams_conjecture_R3.AdamBridge

open OMA.R_opg_adams_conjecture_R3.AdamBridge

variable {n : ℕ}

private theorem shape_phi (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
    (Hc1 : ∀ y x x', y ∉ X → x ∈ X → x' ∈ X → adj y x → adj y x' → x = x')
    (Hc2 : ∀ y x, y ∉ X → x ∈ X → adj y x → ∃ w, w ∈ X ∧ adj x w)
    (Hc3 : (∀ x y1 y2 y3, x ∈ X → y1 ∉ X → y2 ∉ X → y3 ∉ X → adj y1 x → adj y2 x → adj y3 x →
        y1 = y2 ∨ y1 = y3 ∨ y2 = y3) ∨
      (∀ y x y' x', y ∉ X → x ∈ X → y' ∉ X → x' ∈ X → adj y x → adj y' x' → x = x'))
    {y x : Fin n} (hy : y ∉ X) (hx : x ∈ X) (hyx : adj y x) {π : List (Fin n)}
    (hπ : π ∈ pathSet adj y x) (hne : π ≠ [y, x]) :
    Shape adj X y x π (phi adj X π) ∧ phi adj X π ∈ OldS adj X := by
  have h := shape_core adj X hirr htour Hc1 Hc2 Hc3 hy hx hyx (spl X π).1 (spl X π).2 (phi adj X π)
    (by rw [spl_append]; exact hπ) (by rw [spl_append]; exact hne) (spl_snd X π) (spl_fst X π)
    (phi_eq1 adj X π) (by rw [spl_append]; exact phi_eq2 adj X π)
    (by rw [spl_append]; exact phi_eq3 adj X π)
  rw [spl_append] at h
  exact h

private theorem head_notin {A : List (Fin n)} {y : Fin n} {X : Finset (Fin n)} (h : A.head? = some y)
    (hy : y ∉ X) : ∀ r ∈ A.head?, r ∉ X := by
  intro r hr
  rw [h] at hr
  cases hr
  exact hy

/-- Two paths with the same image under `phi` are equal (all nine pairs of cases). -/
private theorem shape_inj (adj : Fin n → Fin n → Prop) (X : Finset (Fin n))
    (Hc1 : ∀ y x x', y ∉ X → x ∈ X → x' ∈ X → adj y x → adj y x' → x = x')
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
    have hxx := Hc1 y1 x1 x2 hy1 hx1 hx2 hyx1 hyx2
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
    have hxx := Hc1 y1 x1 x2 hy1 hx1 hx2 hyx1 hyx2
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
    have hxx := Hc1 y2 x2 x1 hy2 hx2 hx1 hyx2 hyx1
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
private theorem shape_sur (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) {y1 x1 x w y : Fin n}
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

end Reid.Cut

namespace Reid.Cut

open OMA.R_opg_adams_conjecture_R3.AdamBridge

open OMA.R_opg_adams_conjecture_R3.AdamBridge

variable {n : ℕ}

/-- A fixed out-neighbour of `x` inside `X` (when there is one). -/
private noncomputable def wsel (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (x : Fin n) : Fin n :=
  @dite _ (∃ w, w ∈ X ∧ adj x w) (Classical.propDecidable _) (fun h => Classical.choose h)
    (fun _ => x)

private theorem wsel_spec (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (x : Fin n)
    (h : ∃ w, w ∈ X ∧ adj x w) : wsel adj X x ∈ X ∧ adj x (wsel adj X x) := by
  unfold wsel
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- The backward arcs. -/
private def BA (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) : Set (Fin n × Fin n) :=
  {p | p.1 ∉ X ∧ p.2 ∈ X ∧ adj p.1 p.2}

/-- The paths from the tail to the head of the backward arc `p`, other than the arc. -/
private def NewP (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (p : Fin n × Fin n) :
    Set (List (Fin n)) :=
  {l | p ∈ BA adj X ∧ l ∈ pathSet adj p.1 p.2 ∧ l ≠ [p.1, p.2]}

/-- The paths from the head back to the tail of the backward arc `p`. -/
private def OldP (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (p : Fin n × Fin n) :
    Set (List (Fin n)) :=
  {l | p ∈ BA adj X ∧ l ∈ pathSet adj p.2 p.1}

private theorem newP_finite (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (p : Fin n × Fin n) :
    (NewP adj X p).Finite :=
  (pathSet_finite adj p.1 p.2).subset fun _ hl => hl.2.1

private theorem oldP_finite (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (p : Fin n × Fin n) :
    (OldP adj X p).Finite :=
  (pathSet_finite adj p.2 p.1).subset fun _ hl => hl.2

private theorem newP_disj (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) :
    Pairwise (Function.onFun Disjoint (NewP adj X)) := by
  intro p q hpq
  refine Set.disjoint_left.2 ?_
  rintro l ⟨-, ⟨-, -, hh, hl⟩, -⟩ ⟨-, ⟨-, -, hh', hl'⟩, -⟩
  exact hpq (Prod.ext (Option.some.inj (hh.symm.trans hh')) (Option.some.inj (hl.symm.trans hl')))

private theorem oldP_disj (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) :
    Pairwise (Function.onFun Disjoint (OldP adj X)) := by
  intro p q hpq
  refine Set.disjoint_left.2 ?_
  rintro l ⟨-, -, -, hh, hl⟩ ⟨-, -, -, hh', hl'⟩
  exact hpq (Prod.ext (Option.some.inj (hl.symm.trans hl')) (Option.some.inj (hh.symm.trans hh')))

private theorem ncard_new (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) :
    (⋃ p, NewP adj X p).ncard = ∑ p, (NewP adj X p).ncard := by
  rw [Set.ncard_iUnion_of_finite (fun p => newP_finite adj X p) (newP_disj adj X),
    finsum_eq_sum_of_fintype]

private theorem ncard_old (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) :
    (⋃ p, OldP adj X p).ncard = ∑ p, (OldP adj X p).ncard := by
  rw [Set.ncard_iUnion_of_finite (fun p => oldP_finite adj X p) (oldP_disj adj X),
    finsum_eq_sum_of_fintype]

private theorem newP_ncard (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (p : Fin n × Fin n)
    (hp : p ∈ BA adj X) : (NewP adj X p).ncard + 1 = pathCount adj p.1 p.2 := by
  have hne : p.1 ≠ p.2 := fun h => hp.1 (h ▸ hp.2.1)
  have heq : NewP adj X p = pathSet adj p.1 p.2 \ {[p.1, p.2]} := by
    ext l
    exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hp, h.1, h.2⟩⟩
  rw [heq, Set.ncard_sdiff_singleton_add_one (pair_mem_pathSet adj p.1 p.2 hp.2.2 hne)
    (pathSet_finite adj p.1 p.2)]
  rfl

private theorem oldP_ncard (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (p : Fin n × Fin n)
    (hp : p ∈ BA adj X) : (OldP adj X p).ncard = pathCount adj p.2 p.1 := by
  have heq : OldP adj X p = pathSet adj p.2 p.1 := by
    ext l
    exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
  rw [heq]
  rfl

/-- The surplus path `[x, w, y]` of the backward arc `y -> x`. -/
private theorem sur_mem (adj : Fin n → Fin n → Prop) (X : Finset (Fin n)) (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
    (Hc1 : ∀ y x x', y ∉ X → x ∈ X → x' ∈ X → adj y x → adj y x' → x = x')
    {y x w : Fin n} (hy : y ∉ X) (hx : x ∈ X) (hyx : adj y x) (hw : w ∈ X) (hxw : adj x w) :
    [x, w, y] ∈ pathSet adj x y := by
  have hwx : w ≠ x := fun h => hirr x (h ▸ hxw)
  have hwy : adj w y :=
    (htour w y (fun h => hy (h ▸ hw))).2 (fun hyw => hwx (Hc1 y w x hy hw hx hyw hyx))
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  have hwy' : w ≠ y := fun h => hy (h ▸ hw)
  refine ⟨?_, List.isChain_cons_cons.2 ⟨hxw, List.isChain_pair.2 hwy⟩, rfl, rfl⟩
  simp [hwx.symm, hxy, hwy']

end Reid.Cut

namespace Reid

open OMA.R_opg_adams_conjecture_R3.AdamBridge OMA.R_opg_adams_conjecture_R3.Reid.Cut in
private theorem cutStmt : (∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) → ∀ X : Finset (Fin n), (∃ y x, y ∉ X ∧ x ∈ X ∧ adj y x) → (∀ y x x', y ∉ X → x ∈ X → x' ∈ X → adj y x → adj y x' → x = x') → (∀ y x, y ∉ X → x ∈ X → adj y x → ∃ w, w ∈ X ∧ adj x w) → ((∀ x y1 y2 y3, x ∈ X → y1 ∉ X → y2 ∉ X → y3 ∉ X → adj y1 x → adj y2 x → adj y3 x → y1 = y2 ∨ y1 = y3 ∨ y2 = y3) ∨ (∀ y x y' x', y ∉ X → x ∈ X → y' ∉ X → x' ∈ X → adj y x → adj y' x' → x = x')) → ∃ y x, y ∉ X ∧ x ∈ X ∧ adj y x ∧ pathCount adj y x ≤ pathCount adj x y) := by
  intro n adj hirr htour X Hc0 Hc1 Hc2 Hc3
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
    obtain ⟨y, x, hy, hx, hyx⟩ := Hc0
    have hm : (y, x) ∈ BA adj X := ⟨hy, hx, hyx⟩
    exact Nat.one_le_iff_ne_zero.2 ((Set.ncard_pos (Set.toFinite _)).2 ⟨_, hm⟩).ne'
  have hinj : Set.InjOn (phi adj X) New := by
    intro π1 h1 π2 h2 heq
    obtain ⟨p1, hp1, hπ1, hne1⟩ := Set.mem_iUnion.1 h1
    obtain ⟨p2, hp2, hπ2, hne2⟩ := Set.mem_iUnion.1 h2
    have s1 := (shape_phi adj X hirr htour Hc1 Hc2 Hc3 hp1.1 hp1.2.1 hp1.2.2 hπ1 hne1).1
    have s2 := (shape_phi adj X hirr htour Hc1 Hc2 Hc3 hp2.1 hp2.2.1 hp2.2.2 hπ2 hne2).1
    rw [heq] at s1
    exact shape_inj adj X Hc1 hp1.1 hp1.2.1 hp1.2.2 hp2.1 hp2.2.1 hp2.2.2 hπ1 hπ2 s1 s2
  have hdisj : Disjoint (phi adj X '' New) (f '' BA adj X) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨π, hπ, rfl⟩ ⟨p, hp, heq⟩
    obtain ⟨p1, hp1, hπ1, hne1⟩ := Set.mem_iUnion.1 hπ
    have s1 := (shape_phi adj X hirr htour Hc1 Hc2 Hc3 hp1.1 hp1.2.1 hp1.2.2 hπ1 hne1).1
    rw [← heq] at s1
    have hw := wsel_spec adj X p.2 (Hc2 p.1 p.2 hp.1 hp.2.1 hp.2.2)
    exact shape_sur adj X hp1.1 hp.2.1 hw.1 hp.1 s1
  have hsub : phi adj X '' New ∪ f '' BA adj X ⊆ Old := by
    rintro _ (⟨π, hπ, rfl⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨p1, hp1, hπ1, hne1⟩ := Set.mem_iUnion.1 hπ
      obtain ⟨y, x, hy, hx, hyx, hl⟩ :=
        (shape_phi adj X hirr htour Hc1 Hc2 Hc3 hp1.1 hp1.2.1 hp1.2.2 hπ1 hne1).2
      have hm : (y, x) ∈ BA adj X := ⟨hy, hx, hyx⟩
      have hm2 : _ ∈ OldP adj X (y, x) := ⟨hm, hl⟩
      exact Set.mem_iUnion.2 ⟨(y, x), hm2⟩
    · have hw := wsel_spec adj X p.2 (Hc2 p.1 p.2 hp.1 hp.2.1 hp.2.2)
      show _ ∈ ⋃ p, OldP adj X p
      exact Set.mem_iUnion.2 ⟨p, hp, sur_mem adj X hirr htour Hc1 hp.1 hp.2.1 hp.2.2 hw.1 hw.2⟩
  have h1 : (phi adj X '' New ∪ f '' BA adj X).ncard = New.ncard + (BA adj X).ncard := by
    rw [Set.ncard_union_eq hdisj (hNewfin.image _) (Set.toFinite _), hinj.ncard_image, hSur]
  have h2 := Set.ncard_le_ncard hsub hOldfin
  omega

end Reid

namespace Reid

open OMA.R_opg_adams_conjecture_R3.AdamBridge

open OMA.R_opg_adams_conjecture_R3.AdamBridge

/-- Along a chain, a property closed under arcs spreads from the head to every vertex. -/
private theorem chain_closed {n : ℕ} (adj : Fin n → Fin n → Prop) (P : Fin n → Prop)
    (hP : ∀ x y, P x → adj x y → P y) :
    ∀ (l : List (Fin n)) (a : Fin n), l.IsChain adj → l.head? = some a → P a → ∀ x ∈ l, P x
  | [], _, _, _, _ => by simp
  | [b], a, _, h, ha => by
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      simpa using ha
  | b :: c :: t, a, hch, h, ha => by
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      rw [List.isChain_cons_cons] at hch
      have hc : P c := hP _ _ ha hch.1
      have hrest := chain_closed adj P hP (c :: t) c hch.2 rfl hc
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      · exact hrest x hx

/-- The out-neighbour-closed case of `(∀ (n m : ℕ) (adj : Fin n → Fin n → Prop) (e : Fin m ↪ Fin n), ((∀ (i : Fin m) (y : Fin n), adj (e i) y → y ∈ Set.range e) ∨ (∀ (i : Fin m) (y : Fin n), adj y (e i) → y ∈ Set.range e)) → ∀ a b : Fin m, pathCount (fun i j => adj (e i) (e j)) a b = pathCount adj (e a) (e b))`. -/
private theorem embed_out {n m : ℕ} (adj : Fin n → Fin n → Prop) (e : Fin m ↪ Fin n)
    (hcl : ∀ (i : Fin m) (y : Fin n), adj (e i) y → y ∈ Set.range e) (a b : Fin m) :
    pathCount (fun i j => adj (e i) (e j)) a b = pathCount adj (e a) (e b) := by
  have : Nonempty (Fin m) := ⟨a⟩
  set g : Fin n → Fin m := Function.invFun e with hg
  have hge : ∀ i, g (e i) = i := Function.leftInverse_invFun e.injective
  have hset : pathSet adj (e a) (e b) =
      List.map e '' pathSet (fun i j => adj (e i) (e j)) a b := by
    ext l
    constructor
    · rintro ⟨hnd, hch, hh, hlast⟩
      have hmem : ∀ x ∈ l, x ∈ Set.range e := by
        refine chain_closed adj (fun x => x ∈ Set.range e) ?_ l (e a) hch hh ⟨a, rfl⟩
        rintro x y ⟨i, rfl⟩ hxy
        exact hcl i y hxy
      have hl : (l.map g).map e = l := by
        rw [List.map_map]
        conv_rhs => rw [← List.map_id l]
        refine List.map_congr_left fun x hx => ?_
        obtain ⟨i, rfl⟩ := hmem x hx
        simp [hge]
      refine ⟨l.map g, ⟨?_, ?_, ?_, ?_⟩, hl⟩
      · rw [← hl] at hnd
        exact hnd.of_map _
      · rw [← hl, List.isChain_map] at hch
        exact hch
      · rw [List.head?_map, hh]
        simp [hge]
      · rw [List.getLast?_map, hlast]
        simp [hge]
    · rintro ⟨l, ⟨hnd, hch, hh, hlast⟩, rfl⟩
      refine ⟨hnd.map e.injective, ?_, ?_, ?_⟩
      · rw [List.isChain_map]
        exact hch
      · rw [List.head?_map, hh]
        rfl
      · rw [List.getLast?_map, hlast]
        rfl
  rw [pathCount, pathCount, hset,
    Set.ncard_image_of_injective _ (List.map_injective_iff.2 e.injective)]

private theorem embedStmt : (∀ (n m : ℕ) (adj : Fin n → Fin n → Prop) (e : Fin m ↪ Fin n), ((∀ (i : Fin m) (y : Fin n), adj (e i) y → y ∈ Set.range e) ∨ (∀ (i : Fin m) (y : Fin n), adj y (e i) → y ∈ Set.range e)) → ∀ a b : Fin m, pathCount (fun i j => adj (e i) (e j)) a b = pathCount adj (e a) (e b)) := by
  intro n m adj e hcl a b
  rcases hcl with hcl | hcl
  · exact embed_out adj e hcl a b
  · have h := embed_out (fun u v => adj v u) e hcl b a
    rw [pathCount_flip adj (e a) (e b)] at h
    rw [← h]
    exact (pathCount_flip (fun i j => adj (e i) (e j)) a b).symm

/-- The reduction to a side `W` that carries a directed triangle and is closed under
out-neighbours or under in-neighbours. -/
private theorem side_case {n : ℕ} (ih : ∀ m, m < n → (∀ (adj : Fin m → Fin m → Prop), (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) → ¬ (∀ x y z, adj x y → adj y z → adj x z) → ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard)) (adj : Fin n → Fin n → Prop)
    (hirr : ∀ i, ¬ adj i i) (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
    (W : Finset (Fin n)) (hW : W.card < n) (x y z : Fin n) (hx : x ∈ W) (hy : y ∈ W)
    (hz : z ∈ W) (hxy : adj x y) (hyz : adj y z) (hzx : adj z x)
    (hcl : (∀ u v, u ∈ W → adj u v → v ∈ W) ∨ (∀ u v, u ∈ W → adj v u → v ∈ W)) :
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard := by
  set e : Fin W.card ↪ Fin n := (W.orderEmbOfFin rfl).toEmbedding with he
  have hr : Set.range e = (W : Set (Fin n)) := by
    rw [he]
    exact Finset.range_orderEmbOfFin W rfl
  have hmemW : ∀ i, e i ∈ W := by
    intro i
    have h : e i ∈ Set.range e := ⟨i, rfl⟩
    rw [hr] at h
    exact_mod_cast h
  have hpre : ∀ v, v ∈ W → ∃ i, e i = v := by
    intro v hv
    have h : v ∈ (W : Set (Fin n)) := by exact_mod_cast hv
    rw [← hr] at h
    exact h
  have hrange : ∀ v, v ∈ W → v ∈ Set.range e := fun v hv => hpre v hv
  obtain ⟨ix, rfl⟩ := hpre x hx
  obtain ⟨iy, rfl⟩ := hpre y hy
  obtain ⟨iz, rfl⟩ := hpre z hz
  have hirr2 : ∀ i, ¬ adj (e i) (e i) := fun i => hirr (e i)
  have htour2 : ∀ i j, i ≠ j → (adj (e i) (e j) ↔ ¬ adj (e j) (e i)) :=
    fun i j hij => htour (e i) (e j) (fun h => hij (e.injective h))
  have hnt2 : ¬ (∀ p q r, adj (e p) (e q) → adj (e q) (e r) → adj (e p) (e r)) := by
    intro h
    have hxz := h ix iy iz hxy hyz
    have hne : e ix ≠ e iz := by
      intro hq
      rw [hq] at hxz
      exact hirr _ hxz
    exact (htour _ _ hne).1 hxz hzx
  obtain ⟨a2, b2, hab, hdec⟩ := ih W.card hW (fun i j => adj (e i) (e j)) hirr2 htour2 hnt2
  rw [decrease_iff (fun i j => adj (e i) (e j)) hirr2 htour2 a2 b2 hab] at hdec
  have hcl' : (∀ (i : Fin W.card) (v : Fin n), adj (e i) v → v ∈ Set.range e) ∨
      (∀ (i : Fin W.card) (v : Fin n), adj v (e i) → v ∈ Set.range e) := by
    rcases hcl with hcl | hcl
    · exact Or.inl fun i v h => hrange v (hcl _ _ (hmemW i) h)
    · exact Or.inr fun i v h => hrange v (hcl _ _ (hmemW i) h)
  rw [embedStmt n W.card adj e hcl' a2 b2, embedStmt n W.card adj e hcl' b2 a2] at hdec
  exact ⟨e a2, e b2, hab, decrease_of_paths adj hirr htour (e a2) (e b2) hab hdec⟩

private theorem lowZeroStmt : (∀ (n : ℕ), (∀ m, m < n → (∀ (adj : Fin m → Fin m → Prop), (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) → ¬ (∀ x y z, adj x y → adj y z → adj x z) → ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard)) → ∀ (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) → ¬ (∀ x y z, adj x y → adj y z → adj x z) → (∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧ ∀ x y, x ∈ S → y ∉ S → ¬ adj x y) → ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard) := by
  intro n ih adj hirr htour hnt hS
  obtain ⟨S, hSne, hSu, hcut⟩ := hS
  push Not at hnt
  obtain ⟨x, y, z, hxy, hyz, hnxz⟩ := hnt
  have hxz : x ≠ z := by
    rintro rfl
    have hne : x ≠ y := by
      rintro rfl
      exact hirr x hxy
    exact (htour x y hne).1 hxy hyz
  have hzx : adj z x := (htour z x hxz.symm).2 hnxz
  have hcard : S.card < n := by
    have h1 : S ⊂ Finset.univ := Finset.ssubset_univ_iff.2 hSu
    have h2 := Finset.card_lt_card h1
    simpa using h2
  by_cases hx : x ∈ S
  · have hy : y ∈ S := by
      by_contra hy
      exact hcut x y hx hy hxy
    have hz : z ∈ S := by
      by_contra hz
      exact hcut y z hy hz hyz
    refine side_case ih adj hirr htour S hcard x y z hx hy hz hxy hyz hzx (Or.inl ?_)
    intro u v hu huv
    by_contra hv
    exact hcut u v hu hv huv
  · have hz : z ∉ S := by
      intro hz
      exact hcut z x hz hx hzx
    have hy : y ∉ S := by
      intro hy
      exact hcut y z hy hz hyz
    have hccard : Sᶜ.card < n := by
      rw [Finset.card_compl, Fintype.card_fin]
      have := hSne.card_pos
      have h3 : S.card ≤ n := by
        have := Finset.card_le_univ S
        simpa using this
      omega
    refine side_case ih adj hirr htour Sᶜ hccard x y z (Finset.mem_compl.2 hx)
      (Finset.mem_compl.2 hy) (Finset.mem_compl.2 hz) hxy hyz hzx (Or.inr ?_)
    intro u v hu hvu
    rw [Finset.mem_compl] at hu ⊢
    intro hv
    exact hcut v u hv hu hvu

end Reid

namespace Reid.LowDeg

open OMA.R_opg_adams_conjecture_R3.AdamBridge

open OMA.R_opg_adams_conjecture_R3.AdamBridge

variable {n : ℕ}

/-- A path from `v` to `s` with `v ≠ s` is the arc `[v, s]` or has an inner part `m :: K`. -/
private theorem decomp {adj : Fin n → Fin n → Prop} {v s : Fin n} (hvs : v ≠ s) {l : List (Fin n)}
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
private noncomputable def img (v s z : Fin n) (l : List (Fin n)) : List (Fin n) := by
  classical
  exact if l = [v, s] then [s, z, v] else s :: (l.tail.dropLast ++ [v])

private theorem img_pair (v s z : Fin n) : img v s z [v, s] = [s, z, v] := by
  simp [img]

private theorem img_long (v s z m : Fin n) (K : List (Fin n)) :
    img v s z (v :: m :: (K ++ [s])) = s :: m :: (K ++ [v]) := by
  have h : (v :: m :: (K ++ [s])) ≠ [v, s] := by
    intro h
    simp at h
  simp only [img, h, if_false, List.tail_cons]
  rw [show m :: (K ++ [s]) = (m :: K) ++ [s] from rfl, List.dropLast_concat]
  rfl

/-- In a long path from `v` to `s`, the last inner vertex beats `s` and lies in `m :: K`, which
avoids `v` and `s`. -/
private theorem long_facts {adj : Fin n → Fin n → Prop} {v s m : Fin n} {K : List (Fin n)}
    (hl : v :: m :: (K ++ [s]) ∈ pathSet adj v s) :
    adj v m ∧ (m :: K).IsChain adj ∧ v ∉ m :: K ∧ s ∉ m :: K ∧ v ≠ s ∧
      (∀ x, x ∈ (m :: K).getLast? → adj x s) := by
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
  have hvs : v ≠ s := by
    intro h
    apply (List.nodup_cons.1 hnd).1
    rw [h]
    simp
  exact ⟨hvm, hchK, hv, hs, hvs, fun x hx => hlastK x hx s rfl⟩

section Tour

variable {adj : Fin n → Fin n → Prop}
  (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
  {v s t : Fin n} (hst : s ≠ t) (hout : ∀ x, adj v x ↔ x = s ∨ x = t) (hsT : adj s t)

include htour in
private theorem not_adj_of_adj {x y : Fin n} (hxy : x ≠ y) (h : adj x y) : ¬ adj y x :=
  (htour x y hxy).1 h

include htour in
private theorem adj_of_not_adj {x y : Fin n} (hxy : x ≠ y) (h : ¬ adj x y) : adj y x :=
  (htour y x hxy.symm).2 h

include htour hst hout hsT in
/-- An in-neighbour of `s` other than `v` beats `v`. -/
private theorem adj_v_of_adj_s {w : Fin n} (hwv : w ≠ v) (hws : w ≠ s) (hw : adj w s) : adj w v := by
  apply adj_of_not_adj htour hwv.symm
  intro hvw
  rcases (hout w).1 hvw with h | h
  · exact hws h
  · subst h
    exact not_adj_of_adj htour hst hsT hw

include htour hst hout hsT in
/-- The image of a long path from `v` to `s` is a path from `s` to `v`, with second vertex `t`. -/
private theorem long_mem {m : Fin n} {K : List (Fin n)}
    (hl : v :: m :: (K ++ [s]) ∈ pathSet adj v s) :
    s :: m :: (K ++ [v]) ∈ pathSet adj s v ∧ m = t := by
  have hnd := hl.1
  obtain ⟨hvm, hchK, hv, hs, hvs, hlastK⟩ := long_facts hl
  have hms : m ≠ s := fun h => hs (h ▸ List.mem_cons_self)
  have hm : m = t := by
    rcases (hout m).1 hvm with h | h
    · exact absurd h hms
    · exact h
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
    · rw [hm]
      exact hsT
    · rw [← List.cons_append, List.isChain_append]
      refine ⟨hchK, List.isChain_singleton v, ?_⟩
      intro x hx y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      have hxK : x ∈ m :: K := List.mem_of_getLast? hx
      exact adj_v_of_adj_s htour hst hout hsT (fun h => hv (h ▸ hxK)) (fun h => hs (h ▸ hxK))
        (hlastK x hx)
  · rw [← List.cons_append, ← List.cons_append, List.getLast?_concat]

end Tour

end Reid.LowDeg

namespace Reid

open OMA.R_opg_adams_conjecture_R3.AdamBridge

open OMA.R_opg_adams_conjecture_R3.AdamBridge OMA.R_opg_adams_conjecture_R3.Reid.LowDeg

private theorem inOneStmt : (∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) → ∀ (a b : Fin n), (∀ x, adj x b ↔ x = a) → (∃ z, adj z a) → pathCount adj a b ≤ pathCount adj b a) := by
  intro n adj hirr htour a b hin hz
  obtain ⟨z, hza⟩ := hz
  have hab : adj a b := (hin a).2 rfl
  have hne : a ≠ b := by
    rintro rfl
    exact hirr a hab
  have hsub : pathSet adj a b ⊆ {[a, b]} := by
    intro l hl
    rcases decomp hne hl with h | ⟨m, K, h⟩
    · exact h
    · exfalso
      subst h
      obtain ⟨-, -, hv, -, -, hlastK⟩ := long_facts hl
      obtain ⟨x, hx⟩ : ∃ x, (m :: K).getLast? = some x :=
        ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil m K)⟩
      have hxK : x ∈ m :: K := List.mem_of_getLast? hx
      have hxa : x = a := (hin x).1 (hlastK x hx)
      exact hv (hxa ▸ hxK)
  have h1 : pathCount adj a b ≤ 1 := by
    unfold pathCount
    calc (pathSet adj a b).ncard ≤ ({[a, b]} : Set (List (Fin n))).ncard :=
          Set.ncard_le_ncard hsub (Set.finite_singleton _)
      _ = 1 := Set.ncard_singleton _
  have hzne_a : z ≠ a := by
    rintro rfl
    exact hirr z hza
  have hzne_b : z ≠ b := by
    rintro rfl
    exact not_adj_of_adj htour hne hab hza
  have hbz : adj b z := by
    apply adj_of_not_adj htour hzne_b
    intro h
    exact hzne_a ((hin z).1 h)
  have hpath : [b, z, a] ∈ pathSet adj b a := by
    refine ⟨?_, ?_, rfl, rfl⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨fun h => h.elim (fun h => hzne_b h.symm) (fun h => hne h.symm), hzne_a⟩
    · rw [List.isChain_cons_cons, List.isChain_pair]
      exact ⟨hbz, hza⟩
  have h2 : 1 ≤ pathCount adj b a :=
    Nat.one_le_iff_ne_zero.2 ((Set.ncard_pos (pathSet_finite adj b a)).2 ⟨_, hpath⟩).ne'
  exact h1.trans h2

private theorem outTwoStmt : (∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) → ∀ (v s t : Fin n), s ≠ t → (∀ x, adj v x ↔ x = s ∨ x = t) → adj s t → (∃ z, z ≠ v ∧ z ≠ s ∧ z ≠ t ∧ adj s z) → pathCount adj v s ≤ pathCount adj s v) := by
  intro n adj hirr htour v s t hst hout hsT hz
  obtain ⟨z, hzv, hzs, hzt, hsz⟩ := hz
  have hvs : v ≠ s := by
    intro h
    have : adj v s := (hout s).2 (Or.inl rfl)
    rw [h] at this
    exact hirr s this
  have hzpath : [s, z, v] ∈ pathSet adj s v := by
    refine ⟨?_, ?_, rfl, rfl⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨fun h => h.elim (fun h => hzs h.symm) (fun h => hvs h.symm), hzv⟩
    · rw [List.isChain_cons_cons, List.isChain_pair]
      refine ⟨hsz, ?_⟩
      apply adj_of_not_adj htour hzv.symm
      intro hvz
      rcases (hout z).1 hvz with h | h
      · exact hzs h
      · exact hzt h
  unfold pathCount
  apply Set.ncard_le_ncard_of_injOn (img v s z) _ _ (pathSet_finite adj s v)
  · intro l hl
    rcases decomp hvs hl with h | ⟨m, K, h⟩
    · subst h
      rw [img_pair]
      exact hzpath
    · subst h
      rw [img_long]
      exact (long_mem htour hst hout hsT hl).1
  · intro l hl l' hl' heq
    rcases decomp hvs hl with h | ⟨m, K, h⟩ <;> rcases decomp hvs hl' with h' | ⟨m', K', h'⟩
    · rw [h, h']
    · exfalso
      subst h h'
      rw [img_pair, img_long] at heq
      have hm : z = m' := (List.cons.inj (List.cons.inj heq).2).1
      subst hm
      exact hzt (long_mem htour hst hout hsT hl').2
    · exfalso
      subst h h'
      rw [img_pair, img_long] at heq
      have hm : m = z := (List.cons.inj (List.cons.inj heq).2).1
      subst hm
      exact hzt (long_mem htour hst hout hsT hl).2
    · subst h h'
      rw [img_long, img_long] at heq
      have h1 := (List.cons.inj heq).2
      have h2 := (List.cons.inj h1)
      rw [h2.1, List.append_cancel_right h2.2]

private theorem inTwoStmt : (∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) → ∀ (v s t : Fin n), s ≠ t → (∀ x, adj x v ↔ x = s ∨ x = t) → adj t s → (∃ z, z ≠ v ∧ z ≠ s ∧ z ≠ t ∧ adj z s) → pathCount adj s v ≤ pathCount adj v s) := by
  intro n adj hirr htour v s t hst hin hts hz
  obtain ⟨z, hzv, hzs, hzt, hzS⟩ := hz
  have h := outTwoStmt n (fun u w => adj w u) (fun i => hirr i)
    (fun i j hij => htour j i hij.symm) v s t hst hin hts ⟨z, hzv, hzs, hzt, hzS⟩
  rw [pathCount_flip adj s v, pathCount_flip adj v s] at h
  exact h

end Reid

namespace Reid.LowCut

open OMA.R_opg_adams_conjecture_R3.AdamBridge

open OMA.R_opg_adams_conjecture_R3.AdamBridge OMA.R_opg_adams_conjecture_R3.Reid

variable {n : ℕ}

private theorem ne_of_adj {adj : Fin n → Fin n → Prop} (hirr : ∀ i, ¬ adj i i) {a b : Fin n}
    (h : adj a b) : a ≠ b := by
  rintro rfl
  exact hirr a h

private theorem not_adj_of_adj {adj : Fin n → Fin n → Prop} (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) {a b : Fin n} (h : adj a b) : ¬ adj b a :=
  (htour a b (ne_of_adj hirr h)).1 h

private theorem adj_or_adj {adj : Fin n → Fin n → Prop}
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) {a b : Fin n} (h : a ≠ b) :
    adj a b ∨ adj b a := by
  by_cases hab : adj a b
  · exact Or.inl hab
  · exact Or.inr ((htour b a h.symm).2 hab)

/-! ## The converse tournament -/

private theorem good_flip {adj : Fin n → Fin n → Prop} (h : (∃ a b, adj b a ∧ pathCount (fun u v => adj v u) a b ≤ pathCount (fun u v => adj v u) b a)) : (∃ a b, adj a b ∧ pathCount adj a b ≤ pathCount adj b a) := by
  obtain ⟨a, b, hab, hle⟩ := h
  refine ⟨b, a, hab, ?_⟩
  rw [pathCount_flip adj b a, pathCount_flip adj a b] at hle
  exact hle

private theorem mem_outArcs_flip (adj : Fin n → Fin n → Prop) (T : Finset (Fin n)) (e : Fin n × Fin n) :
    e ∈ {p : Fin n × Fin n | p.1 ∈ T ∧ p.2 ∉ T ∧ adj p.2 p.1} ↔ e.swap ∈ {p : Fin n × Fin n | p.1 ∈ Tᶜ ∧ p.2 ∉ Tᶜ ∧ adj p.1 p.2} := by
  obtain ⟨a, b⟩ := e
  show (a ∈ T ∧ b ∉ T ∧ adj b a) ↔ (b ∈ Tᶜ ∧ a ∉ Tᶜ ∧ adj b a)
  rw [Finset.mem_compl, Finset.mem_compl, not_not]
  tauto

private theorem ncard_outArcs_flip (adj : Fin n → Fin n → Prop) (T : Finset (Fin n)) :
    ({p : Fin n × Fin n | p.1 ∈ T ∧ p.2 ∉ T ∧ adj p.2 p.1}).ncard = ({p : Fin n × Fin n | p.1 ∈ Tᶜ ∧ p.2 ∉ Tᶜ ∧ adj p.1 p.2}).ncard := by
  have h : {p : Fin n × Fin n | p.1 ∈ T ∧ p.2 ∉ T ∧ adj p.2 p.1} = Prod.swap '' {p : Fin n × Fin n | p.1 ∈ Tᶜ ∧ p.2 ∉ Tᶜ ∧ adj p.1 p.2} := by
    ext e
    rw [mem_outArcs_flip, Set.mem_image]
    constructor
    · intro h
      exact ⟨e.swap, h, Prod.swap_swap e⟩
    · rintro ⟨f, hf, rfl⟩
      rw [Prod.swap_swap]
      exact hf
  rw [h, Set.ncard_image_of_injective _ Prod.swap_injective]

private theorem cutK_flip {k : ℕ} {adj : Fin n → Fin n → Prop} (hcut : (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → k ≤ ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}).ncard)) :
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → k ≤ ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.2 p.1}).ncard) := by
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

/-! ## A head without out-neighbours outside `S` -/

/-- If `S` has at most `k` out-arcs, one of them `y -> x`, and `x` has no out-neighbour outside
`S`, then `insert x S` is everything. -/
private theorem insert_univ {k : ℕ} {adj : Fin n → Fin n → Prop} (hcut : (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → k ≤ ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}).ncard))
    {S : Finset (Fin n)} (hk : ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}).ncard ≤ k) {x y : Fin n} (hx : x ∉ S)
    (hy : y ∈ S) (hyx : adj y x) (hno : ∀ w, w ∉ S → ¬ adj x w) :
    insert x S = Finset.univ := by
  by_contra hne
  have h4 := hcut _ (Finset.insert_nonempty x S) hne
  have hsub : {p : Fin n × Fin n | p.1 ∈ (insert x S) ∧ p.2 ∉ (insert x S) ∧ adj p.1 p.2} ⊆ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2} \ {(y, x)} := by
    rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
    rw [Finset.mem_insert, not_or] at hb
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact absurd hab (hno b hb.2)
    · refine ⟨⟨ha, hb.2, hab⟩, ?_⟩
      intro h
      rw [Set.mem_singleton_iff, Prod.mk.injEq] at h
      exact hb.1 h.2
  have hmem : (y, x) ∈ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2} := ⟨hy, hx, hyx⟩
  have h5 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h6 := Set.ncard_sdiff_singleton_add_one hmem (Set.toFinite _)
  omega

private theorem mem_of_insert_univ {S : Finset (Fin n)} {x : Fin n} (h : insert x S = Finset.univ)
    {z : Fin n} (hz : z ≠ x) : z ∈ S := by
  have hm : z ∈ insert x S := h ▸ Finset.mem_univ z
  rcases Finset.mem_insert.1 hm with h1 | h1
  · exact absurd h1 hz
  · exact h1

private theorem erase_ne_univ (s : Fin n) : Finset.univ.erase s ≠ Finset.univ := by
  intro h
  have hm : s ∈ Finset.univ.erase s := by
    rw [h]
    exact Finset.mem_univ s
  exact (Finset.mem_erase.1 hm).1 rfl

/-! ## Arc-connectivity one -/

section One

variable {adj : Fin n → Fin n → Prop} (hirr : ∀ i, ¬ adj i i)
  (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (hcut : (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 1 ≤ ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}).ncard))
include hirr htour hcut

private theorem one_main (hin : (∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) → ∀ (a b : Fin n), (∀ x, adj x b ↔ x = a) → (∃ z, adj z a) → pathCount adj a b ≤ pathCount adj b a)) (S : Finset (Fin n)) (a b : Fin n)
    (hS : {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2} = {(a, b)}) : (∃ a b, adj a b ∧ pathCount adj a b ≤ pathCount adj b a) := by
  have hab : (a, b) ∈ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2} := by rw [hS]; rfl
  obtain ⟨ha, hb, hadj⟩ := hab
  have hback : ∀ y x, y ∈ S → x ∉ S → adj y x → y = a ∧ x = b := by
    intro y x hy hx hyx
    have hm : (y, x) ∈ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2} := ⟨hy, hx, hyx⟩
    rw [hS, Set.mem_singleton_iff, Prod.mk.injEq] at hm
    exact hm
  have h1 : ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}).ncard ≤ 1 := by rw [hS, Set.ncard_singleton]
  by_cases hw : ∃ w, w ∉ S ∧ adj b w
  · obtain ⟨y, x, hy, hx, hyx, hle⟩ := cutStmt n adj hirr htour Sᶜ
      ⟨a, b, by simpa using ha, by simpa using hb, hadj⟩
      (by
        intro y x x' hy hx hx' hyx hyx'
        simp only [Finset.mem_compl, not_not] at hy hx hx'
        rw [(hback y x hy hx hyx).2, (hback y x' hy hx' hyx').2])
      (by
        intro y x hy hx hyx
        simp only [Finset.mem_compl, not_not] at hy hx
        rw [(hback y x hy hx hyx).2]
        obtain ⟨w, hwS, hbw⟩ := hw
        exact ⟨w, Finset.mem_compl.2 hwS, hbw⟩)
      (by
        left
        intro x y1 y2 y3 hx hy1 hy2 hy3 h1 h2 _
        simp only [Finset.mem_compl, not_not] at hx hy1 hy2 hy3
        left
        rw [(hback y1 x hy1 hx h1).1, (hback y2 x hy2 hx h2).1])
    exact ⟨y, x, hyx, hle⟩
  · push Not at hw
    have hins := insert_univ hcut h1 hb ha hadj hw
    have hinb : ∀ x, adj x b ↔ x = a := by
      intro x
      constructor
      · intro hxb
        exact (hback x b (mem_of_insert_univ hins (ne_of_adj hirr hxb)) hb hxb).1
      · rintro rfl
        exact hadj
    have hza : ∃ z, adj z a := by
      have hne : (Finset.univ.erase a).Nonempty :=
        ⟨b, Finset.mem_erase.2 ⟨(ne_of_adj hirr hadj).symm, Finset.mem_univ b⟩⟩
      have h1' := hcut _ hne (erase_ne_univ a)
      obtain ⟨⟨z, c⟩, hz, hc, hzc⟩ :=
        (Set.ncard_pos (Set.toFinite _)).1 (show 0 < ({p : Fin n × Fin n | p.1 ∈ (Finset.univ.erase a) ∧ p.2 ∉ (Finset.univ.erase a) ∧ adj p.1 p.2}).ncard
          by omega)
      have hca : c = a := by
        by_contra hca
        exact hc (Finset.mem_erase.2 ⟨hca, Finset.mem_univ c⟩)
      subst hca
      exact ⟨z, hzc⟩
    exact ⟨a, b, hadj, hin n adj hirr htour a b hinb hza⟩

end One

/-! ## Arc-connectivity two -/

section Two

variable {adj : Fin n → Fin n → Prop} (hirr : ∀ i, ¬ adj i i)
  (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (hcut : (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 2 ≤ ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}).ncard))
include hirr htour hcut

/-- The in-neighbours of `b` are exactly `s` and `t`, and `t` beats `s`. -/
private theorem in_two (hin2 : (∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) → ∀ (v s t : Fin n), s ≠ t → (∀ x, adj x v ↔ x = s ∨ x = t) → adj t s → (∃ z, z ≠ v ∧ z ≠ s ∧ z ≠ t ∧ adj z s) → pathCount adj s v ≤ pathCount adj v s)) (b s t : Fin n) (hst : s ≠ t)
    (hin : ∀ z, adj z b ↔ z = s ∨ z = t) (hts : adj t s) : (∃ a b, adj a b ∧ pathCount adj a b ≤ pathCount adj b a) := by
  have hsb : adj s b := (hin s).2 (Or.inl rfl)
  have hne : (Finset.univ.erase s).Nonempty :=
    ⟨b, Finset.mem_erase.2 ⟨(ne_of_adj hirr hsb).symm, Finset.mem_univ b⟩⟩
  have h2 := hcut _ hne (erase_ne_univ s)
  obtain ⟨⟨z1, c1⟩, ⟨z2, c2⟩, ⟨_, hc1, hzc1⟩, ⟨_, hc2, hzc2⟩, hne12⟩ :=
    (Set.one_lt_ncard_iff (Set.toFinite _)).1 (show 1 < ({p : Fin n × Fin n | p.1 ∈ (Finset.univ.erase s) ∧ p.2 ∉ (Finset.univ.erase s) ∧ adj p.1 p.2}).ncard
      by omega)
  have hc1s : c1 = s := by
    by_contra h
    exact hc1 (Finset.mem_erase.2 ⟨h, Finset.mem_univ c1⟩)
  have hc2s : c2 = s := by
    by_contra h
    exact hc2 (Finset.mem_erase.2 ⟨h, Finset.mem_univ c2⟩)
  dsimp only at hzc1 hzc2
  rw [hc1s] at hzc1
  rw [hc2s] at hzc2
  have hz12 : z1 ≠ z2 := by
    rintro rfl
    exact hne12 (by rw [hc1s, hc2s])
  have hz : ∃ z, z ≠ t ∧ adj z s := by
    by_cases h1 : z1 = t
    · exact ⟨z2, fun h => hz12 (h1.trans h.symm), hzc2⟩
    · exact ⟨z1, h1, hzc1⟩
  obtain ⟨z, hzt, hzs⟩ := hz
  refine ⟨s, b, hsb, hin2 n adj hirr htour b s t hst hin hts ⟨z, ?_, ne_of_adj hirr hzs, hzt, hzs⟩⟩
  rintro rfl
  exact not_adj_of_adj hirr htour hsb hzs

/-- Sub-lemma A: the out-arcs of `S` are `p1 -> p2` and `q1 -> q2` with `p1 ≠ q1`. -/
private theorem two_tails (hin2 : (∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) → ∀ (v s t : Fin n), s ≠ t → (∀ x, adj x v ↔ x = s ∨ x = t) → adj t s → (∃ z, z ≠ v ∧ z ≠ s ∧ z ≠ t ∧ adj z s) → pathCount adj s v ≤ pathCount adj v s)) (S : Finset (Fin n)) (p1 p2 q1 q2 : Fin n)
    (hS : ∀ y x, (y, x) ∈ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2} ↔ (y = p1 ∧ x = p2) ∨ (y = q1 ∧ x = q2))
    (h2 : ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}).ncard = 2) (ht : p1 ≠ q1) : (∃ a b, adj a b ∧ pathCount adj a b ≤ pathCount adj b a) := by
  obtain ⟨hp1, hp2, hp⟩ := (hS p1 p2).2 (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨hq1, hq2, hq⟩ := (hS q1 q2).2 (Or.inr ⟨rfl, rfl⟩)
  have hback : ∀ y x, y ∈ S → x ∉ S → adj y x → (y = p1 ∧ x = p2) ∨ (y = q1 ∧ x = q2) :=
    fun y x hy hx hyx => (hS y x).1 ⟨hy, hx, hyx⟩
  by_cases hgood : ∀ y x, y ∈ S → x ∉ S → adj y x → ∃ w, w ∉ S ∧ adj x w
  · obtain ⟨y, x, hy, hx, hyx, hle⟩ := cutStmt n adj hirr htour Sᶜ
      ⟨p1, p2, by simpa using hp1, by simpa using hp2, hp⟩
      (by
        intro y x x' hy hx hx' hyx hyx'
        simp only [Finset.mem_compl, not_not] at hy hx hx'
        rcases hback y x hy hx hyx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hback _ x' hy hx' hyx' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
        · rfl
        · exact absurd h1 ht
        · exact absurd h1.symm ht
        · rfl)
      (by
        intro y x hy hx hyx
        simp only [Finset.mem_compl, not_not] at hy hx
        obtain ⟨w, hwS, hxw⟩ := hgood y x hy hx hyx
        exact ⟨w, Finset.mem_compl.2 hwS, hxw⟩)
      (by
        left
        intro x y1 y2 y3 hx hy1 hy2 hy3 h1 h2 h3
        simp only [Finset.mem_compl, not_not] at hx hy1 hy2 hy3
        rcases hback y1 x hy1 hx h1 with ⟨e1, -⟩ | ⟨e1, -⟩ <;>
          rcases hback y2 x hy2 hx h2 with ⟨e2, -⟩ | ⟨e2, -⟩ <;>
          rcases hback y3 x hy3 hx h3 with ⟨e3, -⟩ | ⟨e3, -⟩ <;>
          subst e1 e2 e3 <;> simp)
    exact ⟨y, x, hyx, hle⟩
  · push Not at hgood
    obtain ⟨y, b, hy, hb, hyb, hno⟩ := hgood
    have hins := insert_univ hcut (le_of_eq h2) hb hy hyb hno
    have hpb : p2 = b := by
      by_contra h
      exact hp2 (mem_of_insert_univ hins h)
    have hqb : q2 = b := by
      by_contra h
      exact hq2 (mem_of_insert_univ hins h)
    rw [hpb] at hp hp2
    rw [hqb] at hq hq2
    have hin : ∀ z, adj z b ↔ z = p1 ∨ z = q1 := by
      intro z
      constructor
      · intro hz
        rcases hback z b (mem_of_insert_univ hins (ne_of_adj hirr hz)) hb hz with h | h
        · exact Or.inl h.1
        · exact Or.inr h.1
      · rintro (rfl | rfl)
        · exact hp
        · exact hq
    rcases adj_or_adj htour ht with h | h
    · exact in_two hirr htour hcut hin2 b q1 p1 ht.symm (fun z => (hin z).trans or_comm) h
    · exact in_two hirr htour hcut hin2 b p1 q1 ht hin h

end Two

private theorem two_main (hin2 : (∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) → ∀ (v s t : Fin n), s ≠ t → (∀ x, adj x v ↔ x = s ∨ x = t) → adj t s → (∃ z, z ≠ v ∧ z ≠ s ∧ z ≠ t ∧ adj z s) → pathCount adj s v ≤ pathCount adj v s)) {adj : Fin n → Fin n → Prop} (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (hcut : (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 2 ≤ ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}).ncard)) (S : Finset (Fin n))
    (h2 : ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}).ncard = 2) : (∃ a b, adj a b ∧ pathCount adj a b ≤ pathCount adj b a) := by
  obtain ⟨⟨p1, p2⟩, ⟨q1, q2⟩, hpq, hset⟩ := Set.ncard_eq_two.1 h2
  have hS : ∀ y x, (y, x) ∈ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2} ↔ (y = p1 ∧ x = p2) ∨ (y = q1 ∧ x = q2) := by
    intro y x
    rw [hset]
    simp
  by_cases ht : p1 = q1
  · subst ht
    have hh : p2 ≠ q2 := by
      rintro rfl
      exact hpq rfl
    apply good_flip
    refine two_tails (fun i => hirr i) (fun i j h => htour j i h.symm) (cutK_flip hcut) hin2
      Sᶜ p2 p1 q2 p1 ?_ ?_ hh
    · intro y x
      rw [mem_outArcs_flip, compl_compl]
      show (x, y) ∈ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2} ↔ _
      rw [hS]
      tauto
    · rw [ncard_outArcs_flip, compl_compl, h2]
  · exact two_tails hirr htour hcut hin2 S p1 p2 q1 q2 hS h2 ht

end Reid.LowCut

namespace Reid

open OMA.R_opg_adams_conjecture_R3.AdamBridge

open OMA.R_opg_adams_conjecture_R3.Reid.LowCut

private theorem lowOne_of (hin : (∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) → ∀ (a b : Fin n), (∀ x, adj x b ↔ x = a) → (∃ z, adj z a) → pathCount adj a b ≤ pathCount adj b a)) : (∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) → (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 1 ≤ ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}).ncard) → (∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧ ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}).ncard = 1) → ∃ a b, adj a b ∧ pathCount adj a b ≤ pathCount adj b a) := by
  intro n adj hirr htour hcut hex
  obtain ⟨S, -, -, h1⟩ := hex
  obtain ⟨⟨a, b⟩, hS⟩ := Set.ncard_eq_one.1 h1
  exact one_main hirr htour hcut hin S a b hS

private theorem lowTwo_of (hin2 : (∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) → ∀ (v s t : Fin n), s ≠ t → (∀ x, adj x v ↔ x = s ∨ x = t) → adj t s → (∃ z, z ≠ v ∧ z ≠ s ∧ z ≠ t ∧ adj z s) → pathCount adj s v ≤ pathCount adj v s)) : (∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) → (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 2 ≤ ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}).ncard) → (∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧ ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}).ncard = 2) → ∃ a b, adj a b ∧ pathCount adj a b ≤ pathCount adj b a) := by
  intro n adj hirr htour hcut hex
  obtain ⟨S, -, -, h2⟩ := hex
  exact two_main hin2 hirr htour hcut S h2

end Reid

namespace Reid

open OMA.R_opg_adams_conjecture_R3.AdamBridge

open OMA.R_opg_adams_conjecture_R3.AdamBridge

private theorem lowMainStmt : ((∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) → (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 3 ≤ ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}).ncard) → (∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧ ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}).ncard = 3) → ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard) → (∀ (n : ℕ) (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) → ¬ (∀ x y z, adj x y → adj y z → adj x z) → (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 4 ≤ ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}).ncard) → ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard) → ∀ n, (∀ (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) → ¬ (∀ x y z, adj x y → adj y z → adj x z) → ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard)) := by
  intro h3 h4 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro adj hirr htour hntr
  by_cases h0 : ∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧ ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}).ncard = 0
  · obtain ⟨S, hS, hSu, hc⟩ := h0
    refine lowZeroStmt n ih adj hirr htour hntr ⟨S, hS, hSu, fun x y hx hy hxy => ?_⟩
    have he : {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2} = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 hc
    have hm : (x, y) ∈ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2} := ⟨hx, hy, hxy⟩
    rw [he] at hm
    exact hm
  push Not at h0
  have g1 : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 1 ≤ ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}).ncard :=
    fun S hS hSu => Nat.one_le_iff_ne_zero.2 (h0 S hS hSu)
  by_cases e1 : ∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧ ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}).ncard = 1
  · obtain ⟨a, b, hab, hle⟩ := lowOne_of inOneStmt n adj hirr htour g1 e1
    exact ⟨a, b, hab, decrease_of_paths adj hirr htour a b hab hle⟩
  push Not at e1
  have g2 : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 2 ≤ ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}).ncard := by
    intro S hS hSu
    have := g1 S hS hSu
    have := e1 S hS hSu
    omega
  by_cases e2 : ∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧ ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}).ncard = 2
  · obtain ⟨a, b, hab, hle⟩ := lowTwo_of inTwoStmt n adj hirr htour g2 e2
    exact ⟨a, b, hab, decrease_of_paths adj hirr htour a b hab hle⟩
  push Not at e2
  have g3 : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 3 ≤ ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}).ncard := by
    intro S hS hSu
    have := g2 S hS hSu
    have := e2 S hS hSu
    omega
  by_cases e3 : ∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧ ({p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}).ncard = 3
  · exact h3 n adj hirr htour g3 e3
  push Not at e3
  refine h4 n adj hirr htour hntr fun S hS hSu => ?_
  have := g3 S hS hSu
  have := e3 S hS hSu
  omega

end Reid


theorem main : H1 → H2 → type_of% @OMA.S_opg_adams_conjecture.main := by
  intro h1 h2
  exact Reid.lowMainStmt h1 h2

end OMA.R_opg_adams_conjecture_R3
