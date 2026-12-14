import OMAReductions.R_opg_seymours_self_minor_conjecture_R3_H2_R1

/-!
# Tight finite boundaries in the locally finite self-minor problem

Author: Ethan
Credit: @Ethant35

H1 is a finite labelled minor comparison. H2 restricts the parent to
graphs in which every infinite vertex set with finite inside boundary
contains arbitrarily large finite families of pairwise disjoint rays.

Suppose a region has maximum packing number k. If every finite enlargement
of some seed had at least k+1 external neighbours in the region, Hall's
theorem would give k+1 disjoint rays by iterating an injection. Thus there
are cofinally many cuts of size at most k. All k rays cross these cuts.
Their first arrivals exhaust each cut and prevent later backtracking.

For the resulting sequence of finite layers, each incoming edge has its upper endpoint
among k distinguished vertices. Suppose that k disjoint connected sets link
these marks to the next layer. Lower endpoints of crossing edges are arbitrary.
Encode each vertex by its incoming mark and its outgoing adjacency set.
Compare labelled layers, then absorb each skipped connector into the NEXT
distinguished branch. The rest of the graph stays fixed.
For bounded layer orders, tight_model is unconditional via its second
input alternative. The glued model contracts at least one branch.

The shift lemma and the finite coding method are due to @i-qedaudit in the
parent reduction. The finite input is the vertex-labelled minor theorem of
Robertson and Seymour, Graph Minors XXIII, specialized to finite labels.
https://web.math.princeton.edu/~pds/papers/GM23/GM23.pdf
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1_H2_R1

open Set SimpleGraph OMA.S_opg_seymours_self_minor_conjecture
open OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1 (shift_indices unbounded_sizes)

/-- A finite-labelled graph minor comparison. Only strictly increasing
orders are needed. A label need only occur once inside its branch set. -/
def H1 : Prop :=
  ∀ (V A : Type) [Finite A] (G : SimpleGraph V) (s : ℕ → Set V) (c : ℕ → V → A),
    (∀ i, (s i).Finite) → StrictMono (fun i => (s i).ncard) →
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      ∀ x ∈ s i, ∃ y ∈ M x, c i x = c j y

/-- In the remaining case every infinite vertex set with finite inside
boundary admits arbitrarily many pairwise vertex-disjoint rays. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∀ v, (G.neighborSet v).Finite) →
    (¬∃ F : Finset V, ∀ u v : V, G.Adj u v → u ∈ F ∨ v ∈ F) →
    (¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)) →
    (∀ o : V, ∃ r : ℕ ↪ V, r 0=o ∧ (∀ n, G.Adj (r n) (r (n+1))) ∧
      (∀ n, G.dist o (r n)=n) ∧
      ∃ k : ℕ → ℕ, ∃ t : ℕ ↪ V, (∀ i, k i+6≤k (i+1)) ∧
        (∀ i, t i ∉ Set.range r ∧ ¬G.Adj (t i) (r (k i+2))) ∧
        (Pairwise fun i j => ¬G.Adj (t i) (t j)) ∧
        (∀ i j, G.Adj (t i) (r (k j+1)) ↔ i=j)) →
    (¬ ∃ (level : V → ℕ) (l r : ℕ → V),
      (∀ i, level (l i) = i ∧ level (r i) = i) ∧
      (∀ i, {x | level x = i}.Finite ∧ (G.induce {x | level x = i}).Connected) ∧
      (∀ i, G.Adj (r i) (l (i+1))) ∧
      ∀ x y, G.Adj x y → level x = level y ∨
        (x = r (level x) ∧ y = l (level y) ∧ level x+1 = level y) ∨
        (y = r (level y) ∧ x = l (level x) ∧ level y+1 = level x)) →
    (∀ (X : Set V) (F : Finset V), X.Infinite →
      (∀ x ∈ X, ∀ y, G.Adj x y → y ∉ X → x ∈ F) →
      ∀ m : ℕ, ∃ r : Fin m × ℕ ↪ V, ∀ a n, r (a,n) ∈ X ∧ G.Adj (r (a,n)) (r (a,n+1))) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/opg-seymours-self-minor-conjecture.R3.H2.R1.lean#L263-L319 (via LTS Wiki)
/-- Finite tables compare two layers of bounded order without any input
from the graph minor theorem. Adapted from the parent bounded_marked_pair. -/
lemma bounded_pair {V A : Type} [Finite A] (G : SimpleGraph V) (s : ℕ → Set V)
    (c : ℕ → V → A) (fin : ∀ i, (s i).Finite) (K : ℕ)
    (bound : ∀ i, (s i).ncard ≤ K) :
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      ∀ x ∈ s i, ∃ y ∈ M x, c i x = c j y := by
  classical
  let inst (i : ℕ) : Fintype (s i) := (fin i).fintype
  have card (i : ℕ) : Fintype.card (s i) ≤ K := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact bound i
  let lab (i : ℕ) : s i ↪ Fin K :=
    (Fintype.equivFin (s i)).toEmbedding.trans (Fin.castLEEmb (card i))
  let col (i : ℕ) : Set (Fin K × A) := {p | ∃ x : s i, lab i x = p.1 ∧ c i x = p.2}
  let adj (i : ℕ) : Set (Fin K × Fin K) := {p | ∃ x y : s i,
    lab i x = p.1 ∧ lab i y = p.2 ∧ G.Adj x y}
  obtain ⟨i,j,lt,eq⟩ := Finite.wellQuasiOrdered Eq (fun i => (col i, adj i))
  have colours : col i = col j := congrArg Prod.fst eq
  have edges : adj i = adj j := congrArg Prod.snd eq
  have match' (x : s i) : ∃ y : s j, lab j y = lab i x ∧ c j y = c i x := by
    have hx : (lab i x, c i x) ∈ col i := ⟨x,rfl,rfl⟩
    rwa [colours] at hx
  choose f code_f cf using match'
  have hf : Function.Injective f := by
    intro x y h
    apply (lab i).injective
    rw [← code_f,← code_f,h]
  have fe (x y : s i) (e : G.Adj x y) : G.Adj (f x) (f y) := by
    have pair : (lab i x,lab i y) ∈ adj i := ⟨x,y,rfl,rfl,e⟩
    rw [edges] at pair
    obtain ⟨x',y',hx,hy,hxy⟩ := pair
    have ex : x' = f x := (lab j).injective (hx.trans (code_f x).symm)
    have ey : y' = f y := (lab j).injective (hy.trans (code_f y).symm)
    rwa [← ex,← ey]
  let M (x : V) : Set V := if hx : x ∈ s i then {((f ⟨x,hx⟩ : s j):V)} else ∅
  have single (x : V) (hx : x ∈ s i) : M x = {((f ⟨x,hx⟩ : s j):V)} := dif_pos hx
  refine ⟨i,j,lt,M,?_,?_,?_,?_⟩
  · intro x hx
    rw [single x hx]
    exact ⟨Connected.of_subsingleton,Set.singleton_subset_iff.mpr (f _).property⟩
  · intro x hx y hy ne
    rw [single x hx,single y hy]
    exact Set.disjoint_singleton.mpr (fun same => ne (congrArg Subtype.val (hf (Subtype.ext same))))
  · intro x hx y hy e
    rw [single x hx,single y hy]
    exact ⟨_,rfl,_,rfl,fe ⟨x,hx⟩ ⟨y,hy⟩ e⟩
  · intro x hx
    rw [single x hx]
    exact ⟨_,rfl,(cf ⟨x,hx⟩).symm⟩

/-- Select a strictly increasing sequence of comparisons leaving a gap.
The disjunction keeps the bounded case unconditional. -/
lemma match_layers {V A : Type} [Finite A] (G : SimpleGraph V) (s : ℕ → Set V)
    (c : ℕ → V → A) (fin : ∀ i, (s i).Finite)
    (input : H1 ∨ ∃ K, ∀ i, (s i).ncard ≤ K) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∃ n, f n + 2 ≤ f (n+1)) ∧
      ∃ M : ℕ → V → Set V,
        (∀ i, ∀ x ∈ s i, (G.induce (M i x)).Connected ∧ M i x ⊆ s (f i)) ∧
        (∀ i, ∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M i x) (M i y)) ∧
        (∀ i, ∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M i x, ∃ w ∈ M i y, G.Adj z w) ∧
        ∀ i, ∀ x ∈ s i, ∃ y ∈ M i x, c i x = c (f i) y := by
  classical
  let R (i j : ℕ) := ∃ M : V → Set V,
    (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
    (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
    (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
    ∀ x ∈ s i, ∃ y ∈ M x, c i x = c j y
  have self (i : ℕ) : R i i :=
    ⟨fun x => {x},fun _ hx => ⟨Connected.of_subsingleton,Set.singleton_subset_iff.mpr hx⟩,
      fun _ _ _ _ h => Set.disjoint_singleton.mpr h,
      fun _ _ _ _ h => ⟨_,rfl,_,rfl,h⟩,fun _ _ => ⟨_,rfl,rfl⟩⟩
  have good (u : ℕ → ℕ) (hu : StrictMono u) : ∃ i j, i < j ∧ R (u i) (u j) := by
    by_cases b : ∃ K, ∀ i, (s (u i)).ncard ≤ K
    · obtain ⟨K,h⟩ := b
      exact bounded_pair G (s ∘ u) (c ∘ u) (fun i => fin (u i)) K h
    obtain ⟨v,hv,sm⟩ := unbounded_sizes (fun i => (s (u i)).ncard) b
    have minor : H1 := input.resolve_right fun ⟨K,h⟩ => b ⟨K,fun i => h (u i)⟩
    obtain ⟨i,j,hij,M,hM⟩ := minor V A G (s ∘ u ∘ v) (c ∘ u ∘ v)
      (fun i => fin (u (v i))) sm
    exact ⟨v i,v j,hv hij,M,hM⟩
  obtain ⟨f,hf,rel,gap⟩ := shift_indices R self good
  unfold R at rel
  choose M hs hd he hc using rel
  exact ⟨f,hf,gap,M,hs,hd,he,hc⟩

/-- Absorb an interval of skipped connectors backwards from its last mark. -/
lemma absorb {V : Type} (G : SimpleGraph V) (p : ℕ → V) (C : ℕ → Set V)
    (conn : ∀ i, (G.induce (C i)).Connected) (mem : ∀ i, p i ∈ C i)
    (link : ∀ i, ∃ z ∈ C i, G.Adj z (p (i+1))) (lo hi : ℕ) (le : lo ≤ hi)
    (B : Set V) (hb : (G.induce B).Connected) (hp : p hi ∈ B) :
    (G.induce (B ∪ {z | ∃ m, lo ≤ m ∧ m < hi ∧ z ∈ C m})).Connected := by
  induction hi, le using Nat.le_induction generalizing B with
  | base =>
    have empty : {z : V | ∃ m, lo ≤ m ∧ m < lo ∧ z ∈ C m} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨m,h,h',_⟩
      omega
    rw [empty,Set.union_empty]
    exact hb
  | succ i h ih =>
    obtain ⟨z,hz,he⟩ := link i
    have hbc := G.connected_induce_union hb.preconnected (conn i).preconnected hp hz he.symm
    have eq : B ∪ {z | ∃ m, lo ≤ m ∧ m < i+1 ∧ z ∈ C m} =
        (B ∪ C i) ∪ {z | ∃ m, lo ≤ m ∧ m < i ∧ z ∈ C m} := by
      ext z
      constructor
      · rintro (hb'|⟨m,hm,hi,hz'⟩)
        · exact Or.inl (Or.inl hb')
        by_cases hmi : m = i
        · exact Or.inl (Or.inr (hmi ▸ hz'))
        · exact Or.inr ⟨m,hm,by omega,hz'⟩
      · rintro ((hb'|hc)|⟨m,hm,hi,hz'⟩)
        · exact Or.inl hb'
        · exact Or.inr ⟨i,h,by omega,hc⟩
        · exact Or.inr ⟨m,hm,by omega,hz'⟩
    rw [eq]
    exact ih _ hbc (Or.inr (mem i))

/-- Each positive layer has a disjoint linkage from its incoming marks to
the next marks. A local model records arbitrary outgoing incidences.
No finiteness is needed for gluing, even in the positive layers. -/
theorem assemble {V : Type} (G : SimpleGraph V) {k : ℕ} (L : V → ℕ)
    (p : ℕ → Fin (k+1) → V) (C : ℕ → Fin (k+1) → Set V)
    (cross : ∀ x y, G.Adj x y → L x < L y → ∃ a, y = p (L x) a)
    (layer : ∀ i a, ∀ z ∈ C i a, L z = i+1)
    (mem : ∀ i a, p i a ∈ C i a) (conn : ∀ i a, (G.induce (C i a)).Connected)
    (sep : ∀ i, Pairwise fun a b => Disjoint (C i a) (C i b))
    (link : ∀ i a, ∃ z ∈ C i a, G.Adj z (p (i+1) a))
    (f : ℕ → ℕ) (mono : StrictMono f) (gap : ∃ n, f n + 2 ≤ f (n+1))
    (M : ℕ → V → Set V)
    (sets : ∀ i x, L x = i+1 → (G.induce (M i x)).Connected ∧ ∀ z ∈ M i x, L z = f i+1)
    (disj : ∀ i x, L x = i+1 → ∀ y, L y = i+1 → x ≠ y → Disjoint (M i x) (M i y))
    (edge : ∀ i x, L x = i+1 → ∀ y, L y = i+1 → G.Adj x y →
      ∃ z ∈ M i x, ∃ w ∈ M i y, G.Adj z w)
    (mark : ∀ i a, p (f i) a ∈ M i (p i a))
    (out : ∀ i x, L x = i+1 → ∀ a, G.Adj x (p (i+1) a) →
      ∃ z ∈ M i x, G.Adj z (p (f i+1) a)) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  have lp (i a) := layer i a _ (mem i a)
  have inj (i) : Function.Injective (p i) := by
    intro a b h
    by_contra hn
    exact Set.disjoint_left.mp (sep i hn) (mem i a) (h.symm ▸ mem i b)
  let start : ℕ → ℕ
    | 0 => 0
    | i+1 => f i+1
  have low (i) : start i ≤ f i := by
    cases i with
    | zero => exact Nat.zero_le _
    | succ i => exact mono (Nat.lt_succ_self i)
  have inc : StrictMono start := strictMono_nat_of_lt_succ fun i =>
    show start i < f i+1 from Nat.lt_succ_of_le (low i)
  let D : ℕ → V → Set V
    | 0, x => {x}
    | i+1, x => M i x ∪ {z | ∃ a, x = p i a ∧
        ∃ m, start i ≤ m ∧ m < f i ∧ z ∈ C m a}
  let B (x : V) := D (L x) x
  have atLevel (x : V) {i} (hx : L x = i) : B x = D i x := congrArg (fun n => D n x) hx
  have fixed (x : V) (hx : L x = 0) : B x = {x} := atLevel x hx
  have add (i x) (hx : L x = i+1) : M i x ⊆ B x := by
    rw [atLevel x hx]
    exact Set.subset_union_left
  have first (i a) : p (start i) a ∈ B (p i a) := by
    rcases (low i).eq_or_lt with h|h
    · rw [h]
      exact add i _ (lp i a) (mark i a)
    · rw [atLevel _ (lp i a)]
      exact Or.inr ⟨a,rfl,start i,le_rfl,h,mem _ _⟩
  have bounds (x z : V) (hz : z ∈ B x) :
      L z ≤ start (L x) ∧ (L x = 0 ∨ start (L x - 1) < L z) := by
    cases hx : L x with
    | zero =>
      rw [fixed _ hx,Set.mem_singleton_iff] at hz
      subst z
      exact ⟨hx.le,Or.inl rfl⟩
    | succ i =>
      rw [atLevel x hx] at hz
      change L z ≤ f i+1 ∧ (i+1 = 0 ∨ start i < L z)
      rcases hz with hz|⟨a,_,m,hm,hm',hz⟩
      · rw [(sets i x hx).2 _ hz]
        exact ⟨le_rfl,Or.inr (inc (Nat.lt_succ_self i))⟩
      · rw [layer m a _ hz]
        omega
  have common (x y z : V) (hx : z ∈ B x) (hy : z ∈ B y) : L x ≤ L y := by
    by_contra! h
    have hu := (bounds y z hy).1
    rcases (bounds x z hx).2 with he|hl
    · omega
    · exact (not_le_of_gt hl) (hu.trans (inc.monotone (by omega)))
  have across (x y : V) (he : G.Adj x y) (h : L x < L y) :
      ∃ z ∈ B x, ∃ w ∈ B y, G.Adj z w := by
    obtain ⟨a,rfl⟩ := cross x y he h
    cases hx : L x with
    | zero =>
      rw [hx] at he
      rw [fixed _ hx]
      exact ⟨x,rfl,_,first 0 a,he⟩
    | succ i =>
      rw [hx] at he
      obtain ⟨z,hz,hze⟩ := out i x hx a he
      exact ⟨z,add _ _ hx hz,_,first (i+1) a,hze⟩
  refine ⟨B,⟨?_,?_,?_⟩,?_⟩
  · intro x
    cases hx : L x with
    | zero =>
      rw [fixed x hx]
      exact Connected.of_subsingleton
    | succ i =>
      by_cases h : ∃ a, x = p i a
      · obtain ⟨a,rfl⟩ := h
        have eq : B (p i a) = M i (p i a) ∪
            {z | ∃ m, start i ≤ m ∧ m < f i ∧ z ∈ C m a} := by
          rw [atLevel _ hx]
          ext z
          change (z ∈ M i (p i a) ∨ ∃ b, p i a = p i b ∧
            ∃ m, start i ≤ m ∧ m < f i ∧ z ∈ C m b) ↔ _
          simp only [(inj i).eq_iff,exists_eq_left',Set.mem_union,Set.mem_ofPred_eq]
        rw [eq]
        exact absorb G (fun m => p m a) (fun m => C m a) (fun m => conn m a)
          (fun m => mem m a) (fun m => link m a) _ _ (low i) _ (sets i _ hx).1 (mark i a)
      · have eq : B x = M i x := by
          refine Set.Subset.antisymm ?_ (add i x hx)
          rw [atLevel _ hx]
          rintro z (hz|⟨a,ha,_⟩)
          · exact hz
          · exact (h ⟨a,ha⟩).elim
        rw [eq]
        exact (sets i x hx).1
  · intro x y hxy
    apply Set.disjoint_left.mpr
    intro z hx hy
    have eq := le_antisymm (common x y z hx hy) (common y x z hy hx)
    cases ex : L x with
    | zero =>
      rw [fixed x ex,Set.mem_singleton_iff] at hx
      rw [fixed y (eq.symm.trans ex),Set.mem_singleton_iff] at hy
      exact hxy (hx.symm.trans hy)
    | succ i =>
      have ey := eq.symm.trans ex
      rw [atLevel x ex] at hx
      rw [atLevel y ey] at hy
      rcases hx with hx|⟨a,ha,m,_,hm,hz⟩ <;> rcases hy with hy|⟨b,hb,n,_,hn,hw⟩
      · exact Set.disjoint_left.mp (disj i x ex y ey hxy) hx hy
      · have := (sets i x ex).2 z hx
        have := layer n b z hw
        omega
      · have := (sets i y ey).2 z hy
        have := layer m a z hz
        omega
      · have emn := Nat.succ.inj ((layer m a z hz).symm.trans (layer n b z hw))
        subst n
        have hab : a ≠ b := fun e => hxy (ha.trans ((congrArg (p i) e).trans hb.symm))
        exact Set.disjoint_left.mp (sep m hab) hz hw
  · intro x y he
    rcases lt_trichotomy (L x) (L y) with h|h|h
    · exact across x y he h
    · cases hx : L x with
      | zero =>
        rw [fixed x hx,fixed y (h.symm.trans hx)]
        exact ⟨x,rfl,y,rfl,he⟩
      | succ i =>
        have hy := h.symm.trans hx
        obtain ⟨z,hz,w,hw,he'⟩ := edge i x hx y hy he
        exact ⟨z,add _ _ hx hz,w,add _ _ hy hw,he'⟩
    · obtain ⟨w,hw,z,hz,e⟩ := across y x he.symm h
      exact ⟨z,hz,w,hw,e.symm⟩
  · obtain ⟨n,hn⟩ := gap
    refine Or.inr (Or.inl ⟨p (n+1) 0,_,first (n+1) 0,_,
      add _ _ (lp (n+1) 0) (mark (n+1) 0),?_⟩)
    intro e
    have h := congrArg L e
    rw [lp,lp] at h
    change f n+1+1 = f (n+1)+1 at h
    omega

/-- The colour of x records whether it is a given incoming mark and
which of the next layer's marks are adjacent to x. -/
theorem linked_layers {V : Type} (G : SimpleGraph V) {k : ℕ} (L : V → ℕ)
    (p : ℕ → Fin (k+1) → V) (C : ℕ → Fin (k+1) → Set V)
    (fin : ∀ i, {x | L x = i+1}.Finite)
    (cross : ∀ x y, G.Adj x y → L x < L y → ∃ a, y = p (L x) a)
    (layer : ∀ i a, ∀ z ∈ C i a, L z = i+1)
    (mem : ∀ i a, p i a ∈ C i a) (conn : ∀ i a, (G.induce (C i a)).Connected)
    (sep : ∀ i, Pairwise fun a b => Disjoint (C i a) (C i b))
    (link : ∀ i a, ∃ z ∈ C i a, G.Adj z (p (i+1) a))
    (input : H1 ∨ ∃ K, ∀ i, {x | L x = i+1}.ncard ≤ K) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  let s (i : ℕ) := {x | L x = i+1}
  let c (i : ℕ) (x : V) : Set (Fin (k+1)) × Set (Fin (k+1)) :=
    ({a | x = p i a},{a | G.Adj x (p (i+1) a)})
  obtain ⟨f,hf,gap,M,hs,hd,he,hc⟩ := match_layers G s c fin input
  refine assemble G L p C cross layer mem conn sep link f hf gap M hs hd he ?_ ?_
  · intro i a
    obtain ⟨y,hy,eq⟩ := hc i (p i a) (layer i a _ (mem i a))
    have mark : a ∈ (c (f i) y).1 := by rw [← eq]; exact rfl
    have same : y = p (f i) a := mark
    rwa [← same]
  · intro i x hx a hadj
    obtain ⟨z,hz,eq⟩ := hc i x hx
    refine ⟨z,hz,?_⟩
    change a ∈ (c (f i) z).2
    rw [← eq]
    exact hadj

-- Related finite argument: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/opg-edge-disjoint-hamilton-cycles.lean#L1399-L1463 (via LTS Wiki)
/-- If every finite enlargement of S has external vertex boundary at
least k, infinite Hall gives k disjoint rays. Each vertex can stay put or
move to a neighbour. Add k extra demands for the closed neighbourhood of S.
Iteration from the extra demands then cannot collide or stay put.

The idea of adding extra demands also occurs in the finite directed Menger
proof in Thomassen.DirectedMenger (LTS Wiki 818104). Here the injection has
different domain and range and gives rays directly. -/
lemma rays_of_boundary {V : Type} (G : SimpleGraph V)
    (fin : ∀ v, (G.neighborSet v).Finite) (k : ℕ) (S : Finset V)
    (lower : ∀ T F : Finset V, S ⊆ T →
      (∀ x ∈ T, ∀ y, G.Adj x y → y ∉ T → y ∈ F) → k ≤ F.card) :
    ∃ r : Fin k × ℕ ↪ V, ∀ a n, G.Adj (r (a,n)) (r (a,n+1)) := by
  classical
  let N (v : V) := insert v (fin v).toFinset
  let D : V ⊕ Fin k → Finset V := Sum.elim N (fun _ => S.biUnion N)
  have hall (s : Finset (V ⊕ Fin k)) : s.card ≤ (s.biUnion D).card := by
    let U := s.biUnion D
    have split := s.card_toLeft_add_card_toRight
    have mono (x : V) (hx : x ∈ s.toLeft) : N x ⊆ U :=
      fun _ h => Finset.mem_biUnion.mpr ⟨.inl x,Finset.mem_toLeft.mp hx,h⟩
    have base : s.toLeft ⊆ U := fun x hx => mono x hx (Finset.mem_insert_self _ _)
    change s.card ≤ U.card
    rcases s.toRight.eq_empty_or_nonempty with e|⟨a,ha⟩
    · rw [e,Finset.card_empty,add_zero] at split
      exact split ▸ Finset.card_le_card base
    let T := S ∪ s.toLeft
    have cover (x : V) (hx : x ∈ T) : N x ⊆ U := by
      rcases Finset.mem_union.mp hx with h|h
      · exact fun _ hm => Finset.mem_biUnion.mpr ⟨.inr a,Finset.mem_toRight.mp ha,
          show _ ∈ S.biUnion N from Finset.mem_biUnion.mpr ⟨x,h,hm⟩⟩
      · exact mono x h
    have sub : T ⊆ U := fun x hx => cover x hx (Finset.mem_insert_self _ _)
    have big : k ≤ (U \ T).card := by
      apply lower T _ Finset.subset_union_left
      intro x hx y e hy
      exact Finset.mem_sdiff.mpr ⟨cover x hx (Finset.mem_insert_of_mem
        ((fin x).mem_toFinset.mpr e)),hy⟩
    have ht : s.toLeft.card ≤ T.card := Finset.card_le_card Finset.subset_union_right
    have hk : s.toRight.card ≤ k := by simpa using s.toRight.card_le_univ
    have hc := Finset.card_sdiff_add_card_eq_card sub
    omega
  obtain ⟨f,hf,step⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective D).mp hall
  let r (a : Fin k) : ℕ → V := Nat.rec (f (.inr a)) (fun _ x => f (.inl x))
  have distinct (a b : Fin k) (m n : ℕ) (h : r a m = r b n) : a = b ∧ m = n := by
    induction m generalizing n with
    | zero =>
      cases n with
      | zero => exact ⟨Sum.inr.inj (hf (show f (.inr a) = f (.inr b) from h)),rfl⟩
      | succ n => cases hf (show f (.inr a) = f (.inl (r b n)) from h)
    | succ m ih =>
      cases n with
      | zero => cases hf (show f (.inl (r a m)) = f (.inr b) from h)
      | succ n =>
        have e := hf (show f (.inl (r a m)) = f (.inl (r b n)) from h)
        obtain ⟨h₁,h₂⟩ := ih n (Sum.inl.inj e)
        exact ⟨h₁,congrArg Nat.succ h₂⟩
  refine ⟨⟨fun q => r q.1 q.2,?_⟩,?_⟩
  · rintro ⟨a,m⟩ ⟨b,n⟩ h
    exact Prod.ext (distinct a b m n h).1 (distinct a b m n h).2
  · intro a n
    have h : r a (n+1) ∈ N (r a n) := step (.inl (r a n))
    rcases Finset.mem_insert.mp h with he|he
    · exact (Nat.succ_ne_self n (distinct a a _ _ he).2).elim
    · exact (fin _).mem_toFinset.mp he

/-- In an infinite region with finite inside boundary and bounded ray
packing number, match a maximum packing by arbitrarily late small cuts.
Outside vertices are isolated in the auxiliary graph. -/
lemma tight_cuts {V : Type} (G : SimpleGraph V) (connected : G.Connected)
    (fin : ∀ v, (G.neighborSet v).Finite) (X : Set V) (infinite : X.Infinite)
    (F : Finset V) (rim : ∀ x ∈ X, ∀ y, G.Adj x y → y ∉ X → x ∈ F)
    (bounded : ¬ ∀ m : ℕ, ∃ r : Fin m × ℕ ↪ V,
      ∀ a n, r (a,n) ∈ X ∧ G.Adj (r (a,n)) (r (a,n+1))) :
    ∃ (k : ℕ) (r : Fin (k+1) × ℕ ↪ V),
      (∀ a n, r (a,n) ∈ X ∧ G.Adj (r (a,n)) (r (a,n+1))) ∧
      ∀ S : Finset V, ∃ T U : Finset V, S ⊆ T ∧ U.card ≤ k+1 ∧
        ∀ x ∈ T, x ∈ X → ∀ y ∈ X, G.Adj x y → y ∉ T → y ∈ U := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ x ∈ X ∧ y ∈ X
      symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
      loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hf (v : V) : (H.neighborSet v).Finite := (fin v).subset fun _ he => he.1
  let rays (m : ℕ) := ∃ r : Fin m × ℕ ↪ V, ∀ a n, H.Adj (r (a,n)) (r (a,n+1))
  have bad : ∃ m, ¬ rays m := by
    by_contra! h
    apply bounded
    intro m
    obtain ⟨r,hr⟩ := h m
    exact ⟨r,fun a n => ⟨(hr a n).2.1,(hr a n).1⟩⟩
  have empty : rays 0 :=
    ⟨⟨fun q => Fin.elim0 q.1,fun q => Fin.elim0 q.1⟩,fun a => Fin.elim0 a⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find bad ≠ 0 from fun h => (Nat.find_spec bad) (h.symm ▸ empty))
  have yes : rays m := not_not.mp (Nat.find_min bad (show m < Nat.find bad by omega))
  have no : ¬ rays (m+1) := by
    rw [← Nat.succ_eq_add_one,← hm]
    exact Nat.find_spec bad
  have cuts (S : Finset V) : ∃ T U : Finset V, S ⊆ T ∧ U.card ≤ m ∧
      ∀ x ∈ T, x ∈ X → ∀ y ∈ X, G.Adj x y → y ∉ T → y ∈ U := by
    by_contra hn
    apply no
    apply rays_of_boundary H hf _ S
    intro T U sub hcut
    by_contra! hs
    exact hn ⟨T,U,sub,Nat.le_of_lt_succ hs,fun x hx xX y yX e hy =>
      hcut x hx y ⟨e,xX,yX⟩ hy⟩
  cases m with
  | succ k =>
    obtain ⟨r,hr⟩ := yes
    exact ⟨k,r,fun a n => ⟨(hr a n).2.1,(hr a n).1⟩,cuts⟩
  | zero =>
    obtain ⟨o,_⟩ := infinite.nonempty
    obtain ⟨T,U,hT,hU,cut⟩ := cuts (insert o F)
    have closed {x y : V} (e : G.Adj x y) (hx : x ∈ T ∨ x ∉ X) : y ∈ T ∨ y ∉ X := by
      by_cases hy : y ∈ X
      · left
        by_cases nx : x ∈ X
        · by_contra ht
          have hu := cut x (hx.resolve_right (not_not.mpr nx)) nx y hy e ht
          exact (Nat.not_lt_of_ge hU) (Finset.card_pos.mpr ⟨y,hu⟩)
        · exact hT (Finset.mem_insert_of_mem (rim y hy x e.symm nx))
      · exact Or.inr hy
    have travel {x y : V} (p : G.Walk x y) : (x ∈ T ∨ x ∉ X) → (y ∈ T ∨ y ∉ X) := by
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun hx => ih (closed h hx)
    apply False.elim
    apply infinite
    apply T.finite_toSet.subset
    intro y hy
    obtain ⟨p⟩ := connected.preconnected o y
    exact (travel p (Or.inl (hT (Finset.mem_insert_self _ _)))).resolve_right (not_not.mpr hy)

/-- Successive finite enlargements give finite positive levels, with a
possibly infinite fixed exterior at level zero. We need only follow the
components reached from the initial seeds, without enumerating V. -/
lemma levels_of_cuts {V : Type} (G : SimpleGraph V) (X : Set V)
    (F : Finset V) (rim : ∀ x ∈ X, ∀ y, G.Adj x y → y ∉ X → x ∈ F)
    {k : ℕ} (r : Fin (k+1) × ℕ ↪ V)
    (ray : ∀ a n, r (a,n) ∈ X ∧ G.Adj (r (a,n)) (r (a,n+1)))
    (cuts : ∀ S : Finset V, ∃ T U : Finset V, S ⊆ T ∧ U.card ≤ k+1 ∧
      ∀ x ∈ T, x ∈ X → ∀ y ∈ X, G.Adj x y → y ∉ T → y ∈ U) :
    ∃ (L : V → ℕ) (U : ℕ → Finset V),
      (∀ i, {x | L x = i+1}.Finite) ∧ (∀ i, (U i).card ≤ k+1) ∧
      (∀ x y, G.Adj x y → L x < L y → L y = L x+1 ∧ y ∈ U (L x)) ∧
      (∀ a, L (r (a,0)) = 0) ∧ ∀ a n, ∃ t, n < L (r (a,t)) := by
  classical
  choose grow bd big size cut using cuts
  let D : ℕ → Finset V := Nat.rec (F ∪ Finset.univ.image (fun a => r (a,0)))
    (fun _ s => grow s ∪ bd s)
  let T (n : ℕ) := grow (D n)
  let U (n : ℕ) := bd (D n)
  have inc : Monotone T := monotone_nat_of_le_succ fun n =>
    Finset.subset_union_left.trans (big (D (n+1)))
  have next (n : ℕ) (x y : V) (hx : x ∈ T n) (xx : x ∈ X) (yy : y ∈ X)
      (e : G.Adj x y) : y ∈ T (n+1) := by
    by_cases hy : y ∈ T n
    · exact inc (Nat.le_succ n) hy
    exact big (D (n+1)) (Finset.mem_union_right _ (cut _ x hx xx y yy e hy))
  let seen (x : V) := x ∈ X ∧ ∃ n, x ∈ T n
  let L (x : V) := if h : seen x then Nat.find h.2 else 0
  have atL (x : V) (hx : seen x) : x ∈ T (L x) := by
    rw [show L x = Nat.find hx.2 from dif_pos hx]
    exact Nat.find_spec hx.2
  have least (x : V) (hx : seen x) {n : ℕ} (h : x ∈ T n) : L x ≤ n := by
    rw [show L x = Nat.find hx.2 from dif_pos hx]
    exact Nat.find_min' hx.2 h
  have pos (x : V) (hx : 0 < L x) : seen x := by
    by_contra hn
    exact (Nat.ne_of_gt hx) (dif_neg hn)
  have start (a) : r (a,0) ∈ T 0 :=
    big (D 0) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩))
  have live (a n) : seen (r (a,n)) := by
    induction n with
    | zero => exact ⟨(ray a 0).1,0,start a⟩
    | succ n ih =>
      exact ⟨(ray a (n+1)).1,L (r (a,n))+1,next _ _ _ (atL _ ih) ih.1 (ray a (n+1)).1 (ray a n).2⟩
  refine ⟨L,U,?_,fun i => size (D i),?_,fun a => Nat.eq_zero_of_le_zero
    (least _ (live a 0) (start a)),?_⟩
  · intro i
    apply (T (i+1)).finite_toSet.subset
    intro x hx
    change L x = i+1 at hx
    rw [← hx]
    exact atL _ (pos x (by omega))
  · intro x y e h
    have sy := pos y (by omega)
    have out : y ∉ T (L x) := fun hy => (Nat.not_le_of_gt h) (least y sy hy)
    have xx : x ∈ X := by
      by_contra hx
      apply out
      apply inc (Nat.zero_le (L x))
      exact big (D 0) (Finset.mem_union_left _ (rim y sy.1 x e.symm hx))
    have sx : seen x := ⟨xx,L y+1,next _ _ _ (atL _ sy) sy.1 xx e.symm⟩
    have step := least y sy (n := L x+1) (next _ _ _ (atL _ sx) xx sy.1 e)
    exact ⟨by omega,cut _ x (atL _ sx) xx y sy.1 e out⟩
  · intro a n
    by_contra! bound
    have inj : Function.Injective (fun t => r (a,t)) :=
      fun _ _ h => congrArg Prod.snd (r.injective h)
    apply Set.infinite_range_of_injective inj
    apply (T n).finite_toSet.subset
    rintro _ ⟨t,rfl⟩
    exact inc (bound t) (atL _ (live a t))

/-- A cut of at most k vertices crossed by k disjoint rays is exhausted
by their first arrivals. No ray can fall behind the cut before it reaches
the next cut, since it would have to enter the same one twice. -/
lemma arrivals {V : Type} (G : SimpleGraph V) {k : ℕ}
    (r : Fin (k+1) × ℕ ↪ V) (rail : ∀ a n, G.Adj (r (a,n)) (r (a,n+1)))
    (L : V → ℕ) (U : ℕ → Finset V) (size : ∀ i, (U i).card ≤ k+1)
    (cross : ∀ x y, G.Adj x y → L x < L y → L y = L x+1 ∧ y ∈ U (L x))
    (zero : ∀ a, L (r (a,0)) = 0) (far : ∀ a n, ∃ t, n < L (r (a,t))) :
    ∃ t : Fin (k+1) → ℕ → ℕ,
      (∀ a i, t a i < t a (i+1)) ∧
      (∀ i a m, t a i ≤ m → m < t a (i+1) → L (r (a,m)) = i+1) ∧
      ∀ i, ∀ y ∈ U i, ∃ a, y = r (a,t a i) := by
  classical
  let t (a i) := Nat.find (far a i)
  have high (a i) : i < L (r (a,t a i)) := Nat.find_spec (far a i)
  have early (a i m) (hm : m < t a i) : L (r (a,m)) ≤ i :=
    le_of_not_gt (Nat.find_min (far a i) hm)
  have enter (a i m) (below : L (r (a,m)) ≤ i) (above : i < L (r (a,m+1))) :
      L (r (a,m+1)) = i+1 ∧ r (a,m+1) ∈ U i := by
    obtain ⟨e,h⟩ := cross _ _ (rail a m) (below.trans_lt above)
    have hi : L (r (a,m)) = i := by omega
    rw [hi] at e h
    exact ⟨e,h⟩
  have hit (a i) : L (r (a,t a i)) = i+1 ∧ r (a,t a i) ∈ U i := by
    have h := high a i
    cases he : t a i with
    | zero => rw [he,zero] at h; omega
    | succ m =>
      rw [he] at h
      exact enter a i m (early a i m (by omega)) h
  have full (i) : ∀ y ∈ U i, ∃ a, y = r (a,t a i) := by
    let p (a) := r (a,t a i)
    have inj : Function.Injective p := fun _ _ h => congrArg Prod.fst (r.injective h)
    have sub : Finset.univ.image p ⊆ U i := by
      intro y hy
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
      exact (hit a i).2
    have eq : Finset.univ.image p = U i :=
      Finset.eq_of_subset_of_card_le sub (by
        rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
        exact size i)
    intro y hy
    rw [← eq] at hy
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hy
    exact ⟨a,ha.symm⟩
  have mono (a i) : t a i < t a (i+1) := by
    have he := (hit a i).1
    by_contra! h
    rcases h.eq_or_lt with h|h
    · have hh := high a (i+1)
      rw [h] at hh
      omega
    · have := early a i _ h
      have := high a (i+1)
      omega
  refine ⟨t,mono,?_,full⟩
  intro i a m lo hi
  have upper := early a (i+1) m hi
  by_contra! h
  have later : ∃ n, m < n ∧ i < L (r (a,n)) :=
    ⟨t a (i+1),hi,(Nat.lt_succ_self i).trans (high a (i+1))⟩
  have spec := Nat.find_spec later
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find later ≠ 0 from (Nat.zero_le m).trans_lt spec.1 |>.ne')
  rw [hn] at spec
  have below : L (r (a,n)) ≤ i := by
    by_cases e : m = n
    · subst n; omega
    exact le_of_not_gt fun gt => Nat.find_min later (show n < Nat.find later by omega)
      ⟨by omega,gt⟩
  obtain ⟨b,hb⟩ := full i _ (enter a i n below spec.2).2
  obtain ⟨rfl,hb'⟩ := Prod.mk.inj (r.injective hb)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/opg-seymours-self-minor-conjecture.R2.H2.R2.lean#L64-L79 (via LTS Wiki)
theorem railInterval {V : Type*} (G : SimpleGraph V) (r : ℕ → V)
    (rail : ∀ n, G.Adj (r n) (r (n+1))) {l h : ℕ} (nonempty : l < h) :
    (G.induce (r '' Set.Ico l h)).Connected := by
  let S := r '' Set.Ico l h
  let x (i : ℕ) (lo : l ≤ i) (hi : i < h) : S := ⟨r i,i,⟨lo,hi⟩,rfl⟩
  have path (i : ℕ) (lo : l ≤ i) (hi : i < h) :
      (G.induce S).Reachable (x l le_rfl nonempty) (x i lo hi) := by
    induction i, lo using Nat.le_induction with
    | base => exact .rfl
    | succ i hlo ih =>
      have step : (G.induce S).Adj (x i hlo (by omega)) (x (i+1) (by omega) hi) := rail i
      exact (ih (by omega)).trans step.reachable
  apply (G.induce S).connected_iff_exists_forall_reachable.mpr
  refine ⟨x l le_rfl nonempty, ?_⟩
  rintro ⟨_, i, hi, rfl⟩
  exact path i hi.1 hi.2

/-- Any tight family of boundaries produces a linked decomposition. -/
theorem tight_model {V : Type} (G : SimpleGraph V) {k : ℕ}
    (r : Fin (k+1) × ℕ ↪ V) (rail : ∀ a n, G.Adj (r (a,n)) (r (a,n+1)))
    (L : V → ℕ) (U : ℕ → Finset V) (fin : ∀ i, {x | L x = i+1}.Finite)
    (size : ∀ i, (U i).card ≤ k+1)
    (cross : ∀ x y, G.Adj x y → L x < L y → L y = L x+1 ∧ y ∈ U (L x))
    (zero : ∀ a, L (r (a,0)) = 0) (far : ∀ a n, ∃ t, n < L (r (a,t)))
    (input : H1 ∨ ∃ K, ∀ i, {x | L x = i+1}.ncard ≤ K) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  obtain ⟨t,mono,within,full⟩ := arrivals G r rail L U size cross zero far
  let p (i a) := r (a,t a i)
  let C (i a) := (fun m => r (a,m)) '' Set.Ico (t a i) (t a (i+1))
  refine linked_layers G L p C fin (fun x y e h => full _ y (cross x y e h).2) ?_ ?_ ?_ ?_ ?_ input
  · rintro i a _ ⟨m,⟨h,h'⟩,rfl⟩
    exact within i a m h h'
  · intro i a
    exact ⟨t a i,⟨le_rfl,mono a i⟩,rfl⟩
  · intro i a
    exact railInterval G (fun m => r (a,m)) (rail a) (mono a i)
  · intro i a b h
    apply Set.disjoint_left.mpr
    rintro z ⟨m,_,hm⟩ ⟨n,_,hn⟩
    exact h (congrArg Prod.fst (r.injective (hm.trans hn.symm)))
  · intro i a
    have gt := mono a i
    let n := t a (i+1)-1
    have hn : n+1 = t a (i+1) := Nat.sub_add_cancel (by omega)
    refine ⟨r (a,n),⟨n,⟨by omega,by omega⟩,rfl⟩,?_⟩
    change G.Adj (r (a,n)) (r (a,t a (i+1)))
    rw [← hn]
    exact rail a n

/-- Conditional on finite labelled minor comparison, a single infinite
finite-boundary region with bounded ray packing number suffices. -/
theorem finite_ray_packing (minor : H1) {V : Type} (G : SimpleGraph V) (connected : G.Connected)
    (fin : ∀ v, (G.neighborSet v).Finite) (X : Set V) (infinite : X.Infinite)
    (F : Finset V) (rim : ∀ x ∈ X, ∀ y, G.Adj x y → y ∉ X → x ∈ F)
    (bounded : ¬ ∀ m : ℕ, ∃ r : Fin m × ℕ ↪ V,
      ∀ a n, r (a,n) ∈ X ∧ G.Adj (r (a,n)) (r (a,n+1))) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  obtain ⟨k,r,ray,cuts⟩ := tight_cuts G connected fin X infinite F rim bounded
  obtain ⟨L,U,hf,hu,he,hz,ha⟩ := levels_of_cuts G X F rim r ray cuts
  exact tight_model G r (fun a n => (ray a n).2) L U hf hu he hz ha (.inl minor)

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1.H2 := by
  classical
  intro minor residual V _ _ G connected fin cover clique teeth chain
  by_cases h : ∀ (X : Set V) (F : Finset V), X.Infinite →
      (∀ x ∈ X, ∀ y, G.Adj x y → y ∉ X → x ∈ F) →
      ∀ m : ℕ, ∃ r : Fin m × ℕ ↪ V, ∀ a n, r (a,n) ∈ X ∧ G.Adj (r (a,n)) (r (a,n+1))
  · exact residual V G connected fin cover clique teeth chain h
  obtain ⟨X,hX⟩ := not_forall.mp h
  obtain ⟨F,hF⟩ := not_forall.mp hX
  obtain ⟨inf,hF⟩ := Classical.not_imp.mp hF
  obtain ⟨rim,bound⟩ := Classical.not_imp.mp hF
  exact finite_ray_packing minor G connected fin X inf F rim bound

end OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1_H2_R1
