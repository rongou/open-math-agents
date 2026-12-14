import OMAReductions.R_opg_seymours_self_minor_conjecture_R2_H2_R1

/-!
# A ray with no induced subray yields a countable clique minor

Author: Ethan
Credit: @Ethant35

If all forward neighbourhoods on a tail are bounded, jumping to the
last neighbour at each step gives an induced ray. Otherwise arbitrarily
late vertices see arbitrarily far along the ray. We group consecutive
vertices into disjoint finite intervals. Every new interval sees a chosen
vertex in each earlier interval and contains a new such vertex itself.

The first chord on each ray suffices. We do not need the condition on
strict vicinal domination, the separation of the chords or connectivity.
-/

namespace SeymourChordIntervals

open Set SimpleGraph OMA.S_opg_seymours_self_minor_conjecture
open OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/opg-seymours-self-minor-conjecture.R3.lean#L394-L409 (via LTS Wiki)
theorem clique_model {V : Type} [Countable V] (G : SimpleGraph V) (C : ℕ → Set V)
    (conn : ∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty)
    (disj : Pairwise fun i j => Disjoint (C i) (C j))
    (cross : ∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat V
  let k (v : V) := g v+1
  have inj : Function.Injective k := fun x y h => hg (Nat.add_right_cancel h)
  obtain ⟨w,hw⟩ := (conn 0).2
  refine ⟨fun v => C (k v),⟨fun v => (conn _).1,?_,?_⟩,Or.inl ⟨w,?_⟩⟩
  · intro u v ne
    exact disj (inj.ne ne)
  · intro u v e
    exact cross _ _ (inj.ne e.ne)
  · intro v h
    exact Set.disjoint_left.mp (disj (show 0≠k v from Nat.zero_ne_add_one _)) hw h

/-- The least upper bound of the neighbour indices is an actual
neighbour. Iterating this choice avoids all chords at once. -/
lemma unbounded_neighbours {V : Type} (G : SimpleGraph V) (r : ℕ ↪ V)
    (edge : ∀ n, G.Adj (r n) (r (n+1)))
    (chord : ∀ s : ℕ ↪ V, (∀ n, G.Adj (s n) (s (n+1))) →
      ∃ i j, i+1 < j ∧ G.Adj (s i) (s j)) :
    ∀ N : ℕ, ∃ i ≥ N, ∀ n : ℕ, ∃ j ≥ n, G.Adj (r i) (r j) := by
  classical
  intro N
  by_contra no
  let T := {i : ℕ // N ≤ i}
  have last (i : T) : ∃ m : T, i.val < m.val ∧ G.Adj (r i.val) (r m.val) ∧
      ∀ j, G.Adj (r i.val) (r j) → j ≤ m.val := by
    have bounded : ∃ b : ℕ, ∀ j, G.Adj (r i.val) (r j) → j ≤ b := by
      by_contra! h
      apply no
      refine ⟨i.val,i.property,fun n => ?_⟩
      obtain ⟨j,e,lt⟩ := h n
      exact ⟨j,lt.le,e⟩
    let m := Nat.find bounded
    have top : ∀ j, G.Adj (r i.val) (r j) → j ≤ m := Nat.find_spec bounded
    have gt : i.val < m := top _ (edge i.val)
    refine ⟨⟨m,i.property.trans gt.le⟩,gt,?_,top⟩
    change G.Adj (r i.val) (r m)
    by_contra ne
    apply Nat.find_min bounded (show m-1 < m by omega)
    intro j e
    have h := top j e
    have diff : j ≠ m := fun eq => ne (eq ▸ e)
    omega
  choose jump up link bound using last
  let t (n : ℕ) := jump^[n] ⟨N,le_rfl⟩
  let f (n : ℕ) := (t n).val
  have next (n) : f (n+1) = (jump (t n)).val := by
    simp only [f,t,Function.iterate_succ_apply']
  have mono : StrictMono f := strictMono_nat_of_lt_succ fun n => by
    rw [next]
    exact up (t n)
  let s : ℕ ↪ V := ⟨r ∘ f,r.injective.comp mono.injective⟩
  have path (n) : G.Adj (s n) (s (n+1)) := by
    change G.Adj (r (f n)) (r (f (n+1)))
    rw [next]
    exact link (t n)
  obtain ⟨i,j,lt,e⟩ := chord s path
  have h := mono lt
  rw [next] at h
  exact (not_le_of_gt h) (bound (t i) (f j) e)

/-- Build the entire clique minor inside the range of the original ray.
At each stage only finitely many earlier intervals must be reached. -/
theorem interval_clique {V : Type} (G : SimpleGraph V) (r : ℕ ↪ V)
    (edge : ∀ n, G.Adj (r n) (r (n+1)))
    (high : ∀ N : ℕ, ∃ i ≥ N, ∀ n : ℕ, ∃ j ≥ n, G.Adj (r i) (r j)) :
    ∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i ≠ j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y) := by
  classical
  let I (p : ℕ × ℕ) := Set.Ico p.1 p.2
  let P (p : ℕ × ℕ) := ∃ a ∈ I p, ∀ n : ℕ, ∃ b ≥ n, G.Adj (r a) (r b)
  let R (p q : ℕ × ℕ) := p.2 ≤ q.1 ∧ ∃ a ∈ I p, ∃ b ∈ I q, G.Adj (r a) (r b)
  have extend (s : Finset (ℕ × ℕ)) (hs : ∀ p ∈ s, P p) :
      ∃ q, P q ∧ ∀ p ∈ s, R p q := by
    let l := s.sup Prod.snd
    obtain ⟨x,hx,h⟩ := high l
    have hit : ∀ p ∈ s, ∃ b ≥ l, ∃ a ∈ I p, G.Adj (r a) (r b) := by
      intro p hp
      obtain ⟨a,ha,far⟩ := hs p hp
      obtain ⟨b,hb,e⟩ := far l
      exact ⟨b,hb,a,ha,e⟩
    choose! b hb reach using hit
    refine ⟨(l,max x (s.sup b)+1),⟨x,⟨hx,Nat.lt_succ_of_le (le_max_left _ _)⟩,h⟩,?_⟩
    intro p hp
    obtain ⟨a,ha,e⟩ := reach p hp
    exact ⟨Finset.le_sup hp,a,ha,b p,⟨hb p hp,Nat.lt_succ_of_le
      ((Finset.le_sup hp).trans (le_max_right _ _))⟩,e⟩
  obtain ⟨p,hp,rel⟩ := exists_seq_of_forall_finset_exists P R extend
  let C (n : ℕ) := r '' I (p n)
  have sep {i j : ℕ} (lt : i < j) : Disjoint (C i) (C j) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,e⟩
    have ba : b = a := r.injective e
    exact (not_le_of_gt ha.2) (((rel i j lt).1.trans hb.1).trans ba.le)
  have across {i j : ℕ} (lt : i < j) :
      ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y := by
    obtain ⟨a,ha,b,hb,e⟩ := (rel i j lt).2
    exact ⟨r a,⟨a,ha,rfl⟩,r b,⟨b,hb,rfl⟩,e⟩
  refine ⟨C,?_,?_,?_⟩
  · intro i
    obtain ⟨a,ha,_⟩ := hp i
    exact ⟨connected_interval G r edge _ _ (ha.1.trans_lt ha.2),r a,⟨a,ha,rfl⟩⟩
  · intro i j ne
    exact ne.lt_or_gt.elim sep (fun h => (sep h).symm)
  · intro i j ne
    rcases ne.lt_or_gt with h|h
    · exact across h
    obtain ⟨x,hx,y,hy,e⟩ := across h
    exact ⟨y,hy,x,hx,e.symm⟩

end SeymourChordIntervals

theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R1.H2 := by
  rintro V _ _ G _ _ ⟨r,edge⟩ chords
  have high := SeymourChordIntervals.unbounded_neighbours G r edge (by
    intro s path
    obtain ⟨a,b,lt,_,e⟩ := chords s path
    exact ⟨a 0,b 0,lt 0,e 0⟩)
  obtain ⟨C,hc,hd,he⟩ := SeymourChordIntervals.interval_clique G r edge high
  exact SeymourChordIntervals.clique_model G C hc hd he
