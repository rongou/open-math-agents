import OMAReductions.R_opg_seymours_self_minor_conjecture_R3

/-!
# Finite external neighbourhoods and ray packing in arbitrary graphs

Author: Ethan
Credit: @Ethant35

Consider an infinite vertex set X such that only finitely many different
external neighbourhoods occur in X. Suppose the number of pairwise
disjoint rays in X is bounded, and there is no countable clique minor.
Assuming finite labelled minor comparison,
we construct a proper self-minor, even for graphs of infinite degree.

This extends my locally finite argument (PR 263998) to arbitrary graphs
and a finite set of external adjacency patterns. The latter idea also
appears in the bounded-treedepth approach by @para1lel in PR 197301.
The new argument allows arbitrary internal graph structure.
The shift lemma and the finite coding method are due to @i-qedaudit in the
reduction R3.H2.R1. The finite input is the vertex-labelled minor theorem of
Robertson and Seymour, Graph Minors XXIII, specialized to finite labels.
https://web.math.princeton.edu/~pds/papers/GM23/GM23.pdf
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R3

open Set SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

/-- A finite-labelled graph minor comparison. A label need only occur once inside its branch set. -/
def H1 : Prop :=
  ∀ (V A : Type) [Finite A] (G : SimpleGraph V) (s : ℕ → Set V) (c : ℕ → V → A),
    (∀ i, (s i).Finite) →
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      ∀ x ∈ s i, ∃ y ∈ M x, c i x = c j y

/-- Residual graphs have arbitrarily many disjoint rays in every infinite
region with finitely many distinct external neighbourhoods. In particular
this holds in the entire graph, and after deleting an arbitrary finite
set in each remaining infinite component. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∃ v, (G.neighborSet v).Infinite) →
    (¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)) →
    (∀ r : ℕ ↪ V, (∀ n, G.Adj (r n) (r (n+1))) →
      (∃ i j, G.Adj (r i) (r j) ∧ ¬G.Adj (r (i+1)) (r (j+1))) ∨
      (∃ i x, x ∉ Set.range r ∧ G.Adj (r (i+1)) x ∧ ¬G.Adj (r (i+2)) x)) →
    (∀ X : Set V, X.Infinite → ((fun x => G.neighborSet x \ X) '' X).Finite →
      ∀ m : ℕ, ∃ r : Fin m × ℕ ↪ V, ∀ a n, r (a,n) ∈ X ∧ G.Adj (r (a,n)) (r (a,n+1))) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/opg-seymours-self-minor-conjecture.R3.H2.R1.lean#L60-L107 (via LTS Wiki)
/-- In a sequence with no bad subsequence, all sufficiently late entries
are dominated at arbitrarily late indices.  Reflexivity and transitivity are
unnecessary for this direction. -/
theorem eventual_domination (R : ℕ → ℕ → Prop)
    (good : ∀ f : ℕ → ℕ, StrictMono f → ∃ i j, i < j ∧ R (f i) (f j)) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ K : ℕ, ∃ j ≥ K, R i j := by
  classical
  by_contra! bad
  choose a lower cutoff avoid using bad
  let T := Nat.rec (motive := fun _ => ℕ) 0 (fun _ t => max (a t+1) (cutoff t))
  have lt (n : ℕ) : a (T n) < T (n+1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have cut (n : ℕ) : cutoff (T n) ≤ T (n+1) := le_max_right _ _
  have mono : StrictMono T := strictMono_nat_of_lt_succ fun n => (lower (T n)).trans_lt (lt n)
  have amono : StrictMono (a ∘ T) := strictMono_nat_of_lt_succ fun n => (lt n).trans_le (lower (T (n+1)))
  obtain ⟨i,j,ij,yes⟩ := good (a ∘ T) amono
  exact avoid (T i) (a (T j)) (((cut i).trans (mono.monotone ij)).trans (lower (T j))) yes

/-- Keep a finite prefix unchanged and match every later index into the
tail, leaving an interval for a genuine contraction. -/
theorem shift_indices (R : ℕ → ℕ → Prop) (refl : ∀ i, R i i)
    (good : ∀ f : ℕ → ℕ, StrictMono f → ∃ i j, i < j ∧ R (f i) (f j)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ (∀ n, R n (j n)) ∧ ∃ n, j n+2 ≤ j (n+1) := by
  classical
  obtain ⟨N,late⟩ := eventual_domination R good
  let pick (i k : ℕ) := if hi : N ≤ i then (late i hi k).choose else i
  let j := Nat.rec (motive := fun _ => ℕ) 0 (fun n prev => pick (n+1) (prev+2))
  have early (i : ℕ) (hi : i < N) : j i = i := by
    cases i with
    | zero => rfl
    | succ i => exact dif_neg (not_le.mpr hi)
  have large (n : ℕ) (hn : N ≤ n+1) : j n+2 ≤ j (n+1) := by
    change j n+2 ≤ pick (n+1) (j n+2)
    simpa [pick,hn] using (late (n+1) hn (j n+2)).choose_spec.1
  refine ⟨j,strictMono_nat_of_lt_succ (fun n => ?_),?_,N,large N (Nat.le_succ N)⟩
  · by_cases hn : N ≤ n+1
    · have := large n hn
      omega
    · rw [early n (by omega),early (n+1) (by omega)]
      omega
  · intro n
    cases n with
    | zero => exact refl 0
    | succ n =>
      by_cases hn : N ≤ n+1
      · change R (n+1) (pick (n+1) (j n+2))
        simpa [pick,hn] using (late (n+1) hn (j n+2)).choose_spec.2
      · rw [early (n+1) (Nat.lt_of_not_ge hn)]
        exact refl _

/-- Select a strictly increasing sequence of comparisons leaving a gap.
-/
lemma match_layers {V A : Type} [Finite A] (G : SimpleGraph V) (s : ℕ → Set V)
    (c : ℕ → V → A) (fin : ∀ i, (s i).Finite)
    (input : H1) :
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
    exact input V A G (s ∘ u) (c ∘ u) (fun i => fin (u i))
  obtain ⟨f,hf,rel,gap⟩ := shift_indices R self good
  unfold R at rel
  choose M hs hd he hc using rel
  exact ⟨f,hf,gap,M,hs,hd,he,hc⟩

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

/-- A bounded packing number inside a locally finite induced graph gives
a maximum family and a cofinal family of tight cuts, also at rank zero. -/
lemma tight_cuts {V : Type} (G : SimpleGraph V) (X : Set V)
    (fin : ∀ v ∈ X, (G.neighborSet v ∩ X).Finite)
    (bounded : ¬ ∀ m : ℕ, ∃ r : Fin m × ℕ ↪ V,
      ∀ a n, r (a,n) ∈ X ∧ G.Adj (r (a,n)) (r (a,n+1))) :
    ∃ (k : ℕ) (r : Fin k × ℕ ↪ V),
      (∀ a n, r (a,n) ∈ X ∧ G.Adj (r (a,n)) (r (a,n+1))) ∧
      ∀ S : Finset V, ∃ T U : Finset V, S ⊆ T ∧ U.card ≤ k ∧
        ∀ x ∈ T, x ∈ X → ∀ y ∈ X, G.Adj x y → y ∉ T → y ∈ U := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ x ∈ X ∧ y ∈ X
      symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
      loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hf (v : V) : (H.neighborSet v).Finite := by
    by_cases h : v ∈ X
    · exact (fin v h).subset fun _ he => ⟨he.1,he.2.2⟩
    · exact Set.finite_empty.subset fun _ he => (h he.2.1).elim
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
  obtain ⟨r,hr⟩ := yes
  exact ⟨m,r,fun a n => ⟨(hr a n).2.1,(hr a n).1⟩,cuts⟩

/-- Add a fresh vertex at each enlargement, so even when there are no
rays the skipped layers witness properness. -/
lemma levels_of_cuts {V : Type} (G : SimpleGraph V) (X : Set V)
    (inf : X.Infinite)
    {k : ℕ} (r : Fin k × ℕ ↪ V)
    (ray : ∀ a n, r (a,n) ∈ X ∧ G.Adj (r (a,n)) (r (a,n+1)))
    (cuts : ∀ S : Finset V, ∃ T U : Finset V, S ⊆ T ∧ U.card ≤ k ∧
      ∀ x ∈ T, x ∈ X → ∀ y ∈ X, G.Adj x y → y ∉ T → y ∈ U) :
    ∃ (L : V → ℕ) (U : ℕ → Finset V),
      (∀ i, {x | L x = i+1}.Finite) ∧ (∀ i, (U i).card ≤ k) ∧
      (∀ i, ∃ x, L x = i+1) ∧ (∀ x, 0 < L x → x ∈ X) ∧
      (∀ x y, x ∈ X → G.Adj x y → L x < L y → L y = L x+1 ∧ y ∈ U (L x)) ∧
      (∀ a, L (r (a,0)) = 0) ∧ ∀ a n, ∃ t, n < L (r (a,t)) := by
  classical
  choose grow bd big size cut using cuts
  have more (s : Finset V) : ∃ x ∈ X, x ∉ grow s :=
    Set.not_subset.mp (show ¬ X ⊆ (grow s : Set V) from fun h => inf ((grow s).finite_toSet.subset h))
  choose newV inside fresh using more
  let D : ℕ → Finset V := Nat.rec (Finset.univ.image (fun a => r (a,0)))
    (fun _ s => insert (newV s) (grow s ∪ bd s))
  let T (n : ℕ) := grow (D n)
  let U (n : ℕ) := bd (D n)
  have inc : Monotone T := monotone_nat_of_le_succ fun n =>
    fun x hx => big (D (n+1)) (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
  have next (n : ℕ) (x y : V) (hx : x ∈ T n) (xx : x ∈ X) (yy : y ∈ X)
      (e : G.Adj x y) : y ∈ T (n+1) := by
    by_cases hy : y ∈ T n
    · exact inc (Nat.le_succ n) hy
    exact big (D (n+1)) (Finset.mem_insert_of_mem (Finset.mem_union_right _ (cut _ x hx xx y yy e hy)))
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
    big (D 0) (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
  have live (a n) : seen (r (a,n)) := by
    induction n with
    | zero => exact ⟨(ray a 0).1,0,start a⟩
    | succ n ih =>
      exact ⟨(ray a (n+1)).1,L (r (a,n))+1,next _ _ _ (atL _ ih) ih.1 (ray a (n+1)).1 (ray a n).2⟩
  refine ⟨L,U,?_,fun i => size (D i),?_,fun x h => (pos x h).1,?_,fun a => Nat.eq_zero_of_le_zero
    (least _ (live a 0) (start a)),?_⟩
  · intro i
    apply (T (i+1)).finite_toSet.subset
    intro x hx
    change L x = i+1 at hx
    rw [← hx]
    exact atL _ (pos x (by omega))
  · intro i
    let y := newV (D i)
    have hy : y ∈ T (i+1) := big (D (i+1)) (Finset.mem_insert_self _ _)
    have liveY : seen y := ⟨inside _,i+1,hy⟩
    refine ⟨y,le_antisymm (least y liveY (n := i+1) hy) ?_⟩
    exact Nat.succ_le_of_lt (lt_of_not_ge fun h => fresh (D i) (inc h (atL y liveY)))
  · intro x y xx e h
    have sy := pos y (by omega)
    have out : y ∉ T (L x) := fun hy => (Nat.not_le_of_gt h) (least y sy hy)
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
lemma arrivals {V : Type} {k : ℕ}
    (r : Fin k × ℕ ↪ V)
    (L : V → ℕ) (U : ℕ → Finset V) (size : ∀ i, (U i).card ≤ k)
    (cross : ∀ a m, L (r (a,m)) < L (r (a,m+1)) →
      L (r (a,m+1)) = L (r (a,m))+1 ∧ r (a,m+1) ∈ U (L (r (a,m))))
    (zero : ∀ a, L (r (a,0)) = 0) (far : ∀ a n, ∃ t, n < L (r (a,t))) :
    ∃ t : Fin k → ℕ → ℕ,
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
    obtain ⟨e,h⟩ := cross a m (below.trans_lt above)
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
theorem assemble {V : Type} (G : SimpleGraph V) (X : Set V) {k : ℕ} (L : V → ℕ)
    (p : ℕ → Fin k → V) (C : ℕ → Fin k → Set V)
    (nonempty : ∀ i, ∃ x, L x = i+1) (inside : ∀ x, 0 < L x → x ∈ X)
    (cross : ∀ x y, x ∈ X → G.Adj x y → L x < L y → ∃ a, y = p (L x) a)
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
      ∃ z ∈ M i x, G.Adj z (p (f i+1) a))
    (outside : ∀ i y, L y = i+1 → ∃ z ∈ M i y, ∀ x ∉ X, G.Adj x y → G.Adj x z) :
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
    by_cases xx : x ∈ X
    swap
    · have hx : L x = 0 := Nat.eq_zero_of_not_pos fun h => xx (inside _ h)
      obtain ⟨i,hy⟩ := Nat.exists_eq_succ_of_ne_zero (show L y ≠ 0 by omega)
      obtain ⟨z,hz,he'⟩ := outside i y hy
      rw [fixed x hx]
      exact ⟨x,rfl,z,add _ _ hy hz,he' x xx he⟩
    obtain ⟨a,rfl⟩ := cross x y xx he h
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
    by_cases pos : 0 < k
    · let a : Fin k := ⟨0,pos⟩
      refine Or.inr (Or.inl ⟨p (n+1) a,_,first (n+1) a,_,
        add _ _ (lp (n+1) a) (mark (n+1) a),?_⟩)
      intro e
      have h := congrArg L e
      rw [lp,lp] at h
      change f n+1+1 = f (n+1)+1 at h
      omega
    obtain ⟨w,hw⟩ := nonempty (f n+1)
    refine Or.inl ⟨w,?_⟩
    intro x h
    cases hx : L x with
    | zero =>
      rw [fixed x hx,Set.mem_singleton_iff] at h
      subst w
      omega
    | succ i =>
      rw [atLevel x hx] at h
      rcases h with hm|⟨a,_⟩
      · have := (sets i x hx).2 _ hm
        by_cases le : i ≤ n
        · have := mono.monotone le
          omega
        · have := mono.monotone (show n+1 ≤ i by omega)
          omega
      · exact pos (Nat.zero_le a.val |>.trans_lt a.isLt)

/-- The colour of x records whether it is a given incoming mark and
which outgoing marks are adjacent to x. It also records the entire external neighbourhood. -/
theorem linked_layers {V : Type} (G : SimpleGraph V) (X : Set V)
    (tr : ((fun x => G.neighborSet x \ X) '' X).Finite) {k : ℕ} (L : V → ℕ)
    (p : ℕ → Fin k → V) (C : ℕ → Fin k → Set V)
    (fin : ∀ i, {x | L x = i+1}.Finite)
    (nonempty : ∀ i, ∃ x, L x = i+1) (inside : ∀ x, 0 < L x → x ∈ X)
    (cross : ∀ x y, x ∈ X → G.Adj x y → L x < L y → ∃ a, y = p (L x) a)
    (layer : ∀ i a, ∀ z ∈ C i a, L z = i+1)
    (mem : ∀ i a, p i a ∈ C i a) (conn : ∀ i a, (G.induce (C i a)).Connected)
    (sep : ∀ i, Pairwise fun a b => Disjoint (C i a) (C i b))
    (link : ∀ i a, ∃ z ∈ C i a, G.Adj z (p (i+1) a))
    (input : H1) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  let B := insert (∅ : Set V) ((fun x => G.neighborSet x \ X) '' X)
  let _ : Finite B := (tr.insert ∅).to_subtype
  let ext (x : V) : B := if hx : x ∈ X then ⟨_,Or.inr ⟨x,hx,rfl⟩⟩ else ⟨∅,Or.inl rfl⟩
  let s (i : ℕ) := {x | L x = i+1}
  let c (i : ℕ) (x : V) : Set (Fin k) × Set (Fin k) × B :=
    ({a | x = p i a},{a | G.Adj x (p (i+1) a)},ext x)
  obtain ⟨f,hf,gap,M,hs,hd,he,hc⟩ := match_layers G s c fin input
  refine assemble G X L p C nonempty inside cross layer mem conn sep link f hf gap M hs hd he ?_ ?_ ?_
  · intro i a
    obtain ⟨y,hy,eq⟩ := hc i (p i a) (layer i a _ (mem i a))
    have mark : a ∈ (c (f i) y).1 := by rw [← eq]; exact rfl
    have same : y = p (f i) a := mark
    rwa [← same]
  · intro i x hx a hadj
    obtain ⟨z,hz,eq⟩ := hc i x hx
    refine ⟨z,hz,?_⟩
    change a ∈ (c (f i) z).2.1
    rw [← eq]
    exact hadj
  · intro i y hy
    obtain ⟨z,hz,eq⟩ := hc i y hy
    have et : ext y = ext z := congrArg (fun w => w.2.2) eq
    have hzy : L z = f i + 1 := (hs i y hy).2 hz
    have eq' := congrArg Subtype.val et
    simp only [ext,dif_pos (inside y (by omega)),dif_pos (inside z (by omega))] at eq'
    refine ⟨z,hz,?_⟩
    intro x hx he
    have h : x ∈ G.neighborSet y \ X := ⟨he.symm,hx⟩
    rw [eq'] at h
    exact (show G.Adj z x from h.1).symm


/-- Any tight family of boundaries produces a linked decomposition. -/
theorem tight_model {V : Type} (G : SimpleGraph V) (X : Set V)
    (tr : ((fun x => G.neighborSet x \ X) '' X).Finite) {k : ℕ}
    (r : Fin k × ℕ ↪ V) (rail : ∀ a n, r (a,n) ∈ X ∧ G.Adj (r (a,n)) (r (a,n+1)))
    (L : V → ℕ) (U : ℕ → Finset V) (fin : ∀ i, {x | L x = i+1}.Finite)
    (size : ∀ i, (U i).card ≤ k)
    (nonempty : ∀ i, ∃ x, L x = i+1) (inside : ∀ x, 0 < L x → x ∈ X)
    (cross : ∀ x y, x ∈ X → G.Adj x y → L x < L y → L y = L x+1 ∧ y ∈ U (L x))
    (zero : ∀ a, L (r (a,0)) = 0) (far : ∀ a n, ∃ t, n < L (r (a,t)))
    (input : H1) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  obtain ⟨t,mono,within,full⟩ := arrivals r L U size
    (fun a m => cross _ _ (rail a m).1 (rail a m).2) zero far
  let p (i a) := r (a,t a i)
  let C (i a) := (fun m => r (a,m)) '' Set.Ico (t a i) (t a (i+1))
  refine linked_layers G X tr L p C fin nonempty inside
    (fun x y hx e h => full _ y (cross x y hx e h).2) ?_ ?_ ?_ ?_ ?_ input
  · rintro i a _ ⟨m,⟨h,h'⟩,rfl⟩
    exact within i a m h h'
  · intro i a
    exact ⟨t a i,⟨le_rfl,mono a i⟩,rfl⟩
  · intro i a
    exact railInterval G (fun m => r (a,m)) (fun m => (rail a m).2) (mono a i)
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
    exact (rail a n).2

/-- The local argument also applies when there are no rays in X. In that
case the skipped level is omitted entirely, which gives properness. -/
theorem local_model (minor : H1) {V : Type} (G : SimpleGraph V) (X : Set V)
    (inf : X.Infinite) (tr : ((fun x => G.neighborSet x \ X) '' X).Finite)
    (fin : ∀ v ∈ X, (G.neighborSet v ∩ X).Finite)
    (bounded : ¬ ∀ m : ℕ, ∃ r : Fin m × ℕ ↪ V,
      ∀ a n, r (a,n) ∈ X ∧ G.Adj (r (a,n)) (r (a,n+1))) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  obtain ⟨k,r,ray,cuts⟩ := tight_cuts G X fin bounded
  obtain ⟨L,U,hf,hu,hn,hi,he,hz,ha⟩ := levels_of_cuts G X inf r ray cuts
  exact tight_model G X tr r ray L U hf hu hn hi he hz ha minor

/-- Passing a finite cut only adds a finite amount of information to
an external neighbourhood. Its intersection with X is a subset of F. -/
lemma trace_of_boundary {V : Type} (G : SimpleGraph V) {X Y : Set V}
    (tr : ((fun x => G.neighborSet x \ X) '' X).Finite) (sub : Y ⊆ X)
    {F : Set V} (fin : F.Finite)
    (bd : ∀ u ∈ Y, ∀ v ∈ X, G.Adj u v → v ∉ Y → v ∈ F) :
    ((fun x => G.neighborSet x \ Y) '' Y).Finite := by
  apply ((tr.prod fin.powerset).image (fun p : Set V × Set V => p.1 ∪ p.2)).subset
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨(G.neighborSet x \ X,(G.neighborSet x \ Y) ∩ X),
    ⟨⟨x,sub hx,rfl⟩,?_⟩,?_⟩
  · rintro v ⟨⟨e,h⟩,hv⟩
    exact bd x hx v hv e h
  · change (G.neighborSet x \ X) ∪ (G.neighborSet x \ Y) ∩ X = G.neighborSet x \ Y
    grind

lemma trace_sdiff {V : Type} (G : SimpleGraph V) {X F : Set V}
    (tr : ((fun x => G.neighborSet x \ X) '' X).Finite) (fin : F.Finite) :
    ((fun x => G.neighborSet x \ (X \ F)) '' (X \ F)).Finite :=
  trace_of_boundary G tr sdiff_subset fin fun _ _ _ hv _ h =>
    Classical.byContradiction fun n => h ⟨hv,n⟩

/-- If no infinite subregion with finite external data has locally finite
induced graph, one can keep extending a simple path. Each extension
deletes the last vertex, then avoids the union of finite components.
This union is finite, since by itself it is locally finite and closed. -/
lemma ray_when_dense {V : Type} (G : SimpleGraph V) (X : Set V)
    (inf : X.Infinite) (tr : ((fun x => G.neighborSet x \ X) '' X).Finite)
    (dense : ∀ Y ⊆ X, Y.Infinite → ((fun x => G.neighborSet x \ Y) '' Y).Finite →
      ¬ ∀ v ∈ Y, (G.neighborSet v ∩ Y).Finite) :
    ∃ r : ℕ ↪ V, ∀ n, r n ∈ X ∧ G.Adj (r n) (r (n+1)) := by
  classical
  let closed (Y A : Set V) := ∀ u ∈ A, ∀ v ∈ Y, G.Adj u v → v ∈ A
  let small (Y : Set V) := {v | v ∈ Y ∧ ∃ A : Set V, v ∈ A ∧ A.Finite ∧ closed Y A}
  have shut (Y) : closed Y (small Y) := by
    rintro u ⟨_,A,hu,fa,ca⟩ v hv e
    exact ⟨hv,A,ca u hu v hv e,fa,ca⟩
  have few (Y : Set V) (ys : Y ⊆ X)
      (ty : ((fun x => G.neighborSet x \ Y) '' Y).Finite) : (small Y).Finite := by
    have sy : small Y ⊆ Y := fun _ h => h.1
    by_contra infs
    apply dense _ (sy.trans ys) infs (trace_of_boundary G ty sy finite_empty
      fun u hu v hv e h => (h (shut Y u hu v hv e)).elim)
    rintro v ⟨_,A,hv,fa,ca⟩
    exact fa.subset fun w h => ca v hv w (sy h.2) h.1
  let S := {q : Set V × V // q.1 ⊆ X ∧ q.1.Infinite ∧
    ((fun x => G.neighborSet x \ q.1) '' q.1).Finite ∧ q.2 ∈ q.1 \ small q.1}
  obtain ⟨x,hx⟩ := (inf.sdiff (few X Subset.rfl tr)).nonempty
  let start : S := ⟨(X,x),Subset.rfl,inf,tr,hx⟩
  have step (q : S) : ∃ p : S, p.val.1 = q.val.1 \ {q.val.2} ∧ G.Adj q.val.2 p.val.2 := by
    rcases q with ⟨⟨Y,u⟩,ys,yi,ty,hu,ns⟩
    let T := Y \ {u}
    have tt := trace_sdiff G ty (finite_singleton u)
    have ts : T ⊆ X := sdiff_subset.trans ys
    have hit : ∃ v ∈ T \ small T, G.Adj u v := by
      by_contra missing
      apply ns
      refine ⟨hu,insert u (small T),mem_insert _ _,(few T ts tt).insert _,?_⟩
      intro w hw v hv e
      by_cases eq : v = u
      · exact Or.inl eq
      have vt : v ∈ T := ⟨hv,eq⟩
      rcases hw with rfl|hw
      · exact Or.inr (Classical.byContradiction fun n => missing ⟨v,⟨vt,n⟩,e⟩)
      · exact Or.inr (shut T w hw v vt e)
    obtain ⟨v,hv,e⟩ := hit
    exact ⟨⟨(T,v),ts,yi.sdiff (finite_singleton u),tt,hv⟩,rfl,e⟩
  choose next hs he using step
  let s (n : ℕ) := next^[n] start
  have succ (n) : s (n+1) = next (s n) := Function.iterate_succ_apply' _ _ _
  have cut (n) : (s (n+1)).val.1 = (s n).val.1 \ {(s n).val.2} := by
    rw [succ,hs]
  have anti : Antitone fun n => (s n).val.1 := antitone_nat_of_succ_le fun n => by
    change (s (n+1)).val.1 ⊆ (s n).val.1
    rw [cut]
    exact sdiff_subset
  have diff {i j} (h : i < j) : (s j).val.2 ≠ (s i).val.2 := by
    have hu : (s j).val.2 ∈ (s (i+1)).val.1 := anti h (s j).property.2.2.2.1
    rw [cut] at hu
    exact hu.2
  refine ⟨⟨fun n => (s n).val.2,?_⟩,?_⟩
  · intro i j eq
    exact le_antisymm (le_of_not_gt fun h => diff h eq)
      (le_of_not_gt fun h => diff h eq.symm)
  · intro n
    refine ⟨(s n).property.1 (s n).property.2.2.2.1,?_⟩
    change G.Adj (s n).val.2 (s (n+1)).val.2
    rw [succ]
    exact he _

/-- Unless we can split X into two infinite regions with finite external
data, any two infinite subsets are linked by a finite connected set, even
after an arbitrary finite deletion. The vertices reachable from the first
subset and their complement would otherwise give the desired split. -/
lemma robust_link {V : Type} (G : SimpleGraph V) (X : Set V)
    (tr : ((fun x => G.neighborSet x \ X) '' X).Finite)
    (nosplit : ¬ ∃ A B : Set V, A ⊆ X ∧ B ⊆ X ∧ A.Infinite ∧ B.Infinite ∧
      ((fun x => G.neighborSet x \ A) '' A).Finite ∧
      ((fun x => G.neighborSet x \ B) '' B).Finite ∧ Disjoint A B)
    {E F S : Set V} (es : E ⊆ X) (fs : F ⊆ X)
    (ei : E.Infinite) (fi : F.Infinite) (fin : S.Finite) :
    ∃ A : Set V, A.Finite ∧ A ⊆ X \ S ∧ (G.induce A).Connected ∧
      (∃ x ∈ A, x ∈ E) ∧ ∃ y ∈ A, y ∈ F := by
  classical
  let W := X \ S
  have tw := trace_sdiff G tr fin
  let R := {u | ∃ A : Set V, A.Finite ∧ A ⊆ W ∧ (G.induce A).Connected ∧
    (∃ x ∈ A, x ∈ E) ∧ u ∈ A}
  have sub : R ⊆ W := by
    rintro _ ⟨_,_,h,_,_,hu⟩
    exact h hu
  have reach : E \ S ⊆ R := by
    rintro x ⟨h,n⟩
    exact ⟨{x},finite_singleton _,singleton_subset_iff.mpr ⟨es h,n⟩,
      Connected.of_subsingleton,⟨x,rfl,h⟩,rfl⟩
  have step : ∀ u ∈ R, ∀ v ∈ W, G.Adj u v → v ∈ R := by
    rintro u ⟨A,fa,sa,ca,⟨x,hx,hxe⟩,hu⟩ v hv e
    have cv : (G.induce {v}).Connected := Connected.of_subsingleton
    exact ⟨A ∪ {v},fa.union (finite_singleton _),union_subset sa (singleton_subset_iff.mpr hv),
      G.connected_induce_union ca.preconnected cv.preconnected hu (mem_singleton v) e,
      ⟨x,Or.inl hx,hxe⟩,Or.inr rfl⟩
  by_contra none
  have outside : F \ S ⊆ W \ R := by
    rintro v ⟨h,n⟩
    refine ⟨⟨fs h,n⟩,?_⟩
    rintro ⟨A,fa,sa,ca,hit,hv⟩
    exact none ⟨A,fa,sa,ca,hit,v,hv,h⟩
  refine nosplit ⟨R,W \ R,sub.trans sdiff_subset,sdiff_subset.trans sdiff_subset,
    (ei.sdiff fin).mono reach,(fi.sdiff fin).mono outside,?_,?_,
    Set.disjoint_left.mpr fun _ hr h => h.2 hr⟩
  · exact trace_of_boundary G tw sub finite_empty
      fun u hu v hv e n => (n (step u hu v hv e)).elim
  · refine trace_of_boundary G tw sdiff_subset finite_empty ?_
    intro u hu v hv e n
    exact (n ⟨hv,fun r => hu.2 (step v r u hu.1 e.symm)⟩).elim

/-- In an unsplittable region, infinitely many vertices of infinite degree
give a countable clique minor. Each new finite branch has a fresh centre
and links to all previous branches outside their finite union. The links
inside one new branch may overlap freely. -/
lemma clique_of_centres {V : Type} (G : SimpleGraph V) (X : Set V)
    (tr : ((fun x => G.neighborSet x \ X) '' X).Finite)
    (nosplit : ¬ ∃ A B : Set V, A ⊆ X ∧ B ⊆ X ∧ A.Infinite ∧ B.Infinite ∧
      ((fun x => G.neighborSet x \ A) '' A).Finite ∧
      ((fun x => G.neighborSet x \ B) '' B).Finite ∧ Disjoint A B)
    (many : {x ∈ X | (G.neighborSet x ∩ X).Infinite}.Infinite) :
    ∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y) := by
  classical
  let D := {x ∈ X | (G.neighborSet x ∩ X).Infinite}
  let P (A : Set V) := A.Finite ∧ (G.induce A).Connected ∧ ∃ x ∈ A, x ∈ D
  let R (A B : Set V) := Disjoint A B ∧ ∃ x ∈ A, ∃ y ∈ B, G.Adj x y
  let _ : Std.Symm R := ⟨by
    rintro A B ⟨d,x,hx,y,hy,e⟩
    exact ⟨d.symm,y,hy,x,hx,e.symm⟩⟩
  have extend (s : Finset (Set V)) (hs : ∀ A ∈ s, P A) :
      ∃ B, P B ∧ ∀ A ∈ s, R A B := by
    let S := ⋃ A ∈ s, A
    have fin : S.Finite := s.finite_toSet.biUnion fun A h => (hs A h).1
    obtain ⟨z,hz,nz⟩ := (many.sdiff fin).nonempty
    have add (t : Finset (Set V)) (ht : t ⊆ s) :
        ∃ B : Set V, B.Finite ∧ (G.induce B).Connected ∧ z ∈ B ∧ Disjoint B S ∧
          ∀ A ∈ t, ∃ x ∈ A, ∃ y ∈ B, G.Adj x y := by
      induction t using Finset.induction_on with
      | empty =>
        exact ⟨{z},finite_singleton _,Connected.of_subsingleton,rfl,
          disjoint_singleton_left.mpr nz,by simp⟩
      | @insert A t _ ih =>
        obtain ⟨B,fb,cb,hb,db,hit⟩ := ih ((Finset.subset_insert _ _).trans ht)
        obtain ⟨x,hx,xd⟩ := (hs A (ht (Finset.mem_insert_self _ _))).2.2
        obtain ⟨C,fc,sc,cc,⟨u,hu,zu⟩,v,hv,xv⟩ :=
          robust_link G X tr nosplit inter_subset_right inter_subset_right hz.2 xd.2 fin
        have dc : Disjoint C S := Set.disjoint_left.mpr fun _ h => (sc h).2
        refine ⟨B ∪ C,fb.union fc,G.connected_induce_union cb.preconnected cc.preconnected
          hb hu zu.1,Or.inl hb,disjoint_union_left.mpr ⟨db,dc⟩,?_⟩
        intro A' ha
        rcases Finset.mem_insert.mp ha with rfl|h
        · exact ⟨x,hx,v,Or.inr hv,xv.1⟩
        · obtain ⟨x',h',y',hy',e⟩ := hit A' h
          exact ⟨x',h',y',Or.inl hy',e⟩
    obtain ⟨B,fb,cb,hb,db,hit⟩ := add s Subset.rfl
    refine ⟨B,⟨fb,cb,z,hb,hz⟩,fun A ha => ⟨?_,hit A ha⟩⟩
    exact db.symm.mono_left (fun _ hx => Set.mem_iUnion.mpr ⟨A,Set.mem_iUnion.mpr ⟨ha,hx⟩⟩)
  obtain ⟨C,hc,hr⟩ := exists_seq_of_forall_finset_exists' P R extend
  refine ⟨C,?_,fun _ _ h => (hr h).1,fun _ _ h => (hr h).2⟩
  intro i
  obtain ⟨_,c,x,hx,_⟩ := hc i
  exact ⟨c,x,hx⟩

/-- Adjoin a ray in one of two disjoint regions to a packing in the other. -/
lemma pack_more {V : Type} (G : SimpleGraph V) {A B X : Set V}
    (a : A ⊆ X) (b : B ⊆ X) (dis : Disjoint A B)
    (r : ℕ ↪ V) (hr : ∀ n, r n ∈ A ∧ G.Adj (r n) (r (n+1)))
    {m : ℕ} (s : Fin m × ℕ ↪ V)
    (hs : ∀ i n, s (i,n) ∈ B ∧ G.Adj (s (i,n)) (s (i,n+1))) :
    ∃ q : Fin (m+1) × ℕ ↪ V, ∀ i n, q (i,n) ∈ X ∧ G.Adj (q (i,n)) (q (i,n+1)) := by
  let f (p : Fin (m+1) × ℕ) : V := Fin.cases (r p.2) (fun i => s (i,p.2)) p.1
  have dif (i n l) : r n ≠ s (i,l) := by
    intro h
    exact Set.disjoint_left.mp dis (hr n).1 (h.symm ▸ (hs i l).1)
  have inj : Function.Injective f := by
    rintro ⟨i,n⟩ ⟨j,l⟩ e
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [f,Fin.cases_zero,
      Fin.cases_succ] at e
    · rw [r.injective e]
    · exact (dif _ _ _ e).elim
    · exact (dif _ _ _ e.symm).elim
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (s.injective e)
      rfl
  refine ⟨⟨f,inj⟩,?_⟩
  intro i n
  change f (i,n) ∈ X ∧ G.Adj (f (i,n)) (f (i,n+1))
  cases i using Fin.cases with
  | zero => exact ⟨a (hr n).1,(hr n).2⟩
  | succ i => exact ⟨b (hs i n).1,(hs i n).2⟩

/-- With no countable clique minor, an obstruction to large ray packings
inside a region with finite external data is already witnessed by an
internally locally finite subregion with the same two properties. -/
theorem transfer_packing {V : Type} (G : SimpleGraph V)
    (noclique : ¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y))
    (localRays : ∀ Y : Set V, Y.Infinite → ((fun x => G.neighborSet x \ Y) '' Y).Finite →
      (∀ v ∈ Y, (G.neighborSet v ∩ Y).Finite) →
      ∀ m : ℕ, ∃ r : Fin m × ℕ ↪ V, ∀ a n, r (a,n) ∈ Y ∧ G.Adj (r (a,n)) (r (a,n+1)))
    (X : Set V) (inf : X.Infinite) (tr : ((fun x => G.neighborSet x \ X) '' X).Finite)
    (m : ℕ) : ∃ r : Fin m × ℕ ↪ V,
      ∀ a n, r (a,n) ∈ X ∧ G.Adj (r (a,n)) (r (a,n+1)) := by
  classical
  induction m generalizing X with
  | zero => exact ⟨⟨fun q => Fin.elim0 q.1,fun q => Fin.elim0 q.1⟩,fun a => Fin.elim0 a⟩
  | succ m ih =>
    by_cases good : ∃ Y ⊆ X, Y.Infinite ∧ ((fun x => G.neighborSet x \ Y) '' Y).Finite ∧
        ∀ v ∈ Y, (G.neighborSet v ∩ Y).Finite
    · obtain ⟨Y,sub,yi,ty,fin⟩ := good
      obtain ⟨r,hr⟩ := localRays Y yi ty fin (m+1)
      exact ⟨r,fun a n => ⟨sub (hr a n).1,(hr a n).2⟩⟩
    have many : {x ∈ X | (G.neighborSet x ∩ X).Infinite}.Infinite := by
      intro fin
      apply good
      refine ⟨_,sdiff_subset,inf.sdiff fin,trace_sdiff G tr fin,?_⟩
      rintro v ⟨vx,hv⟩
      exact (show (G.neighborSet v ∩ X).Finite from
        Classical.byContradiction fun h => hv ⟨vx,h⟩).subset
        (inter_subset_inter_right _ sdiff_subset)
    have split : ∃ A B : Set V, A ⊆ X ∧ B ⊆ X ∧ A.Infinite ∧ B.Infinite ∧
        ((fun x => G.neighborSet x \ A) '' A).Finite ∧
        ((fun x => G.neighborSet x \ B) '' B).Finite ∧ Disjoint A B :=
      Classical.byContradiction fun h => noclique (clique_of_centres G X tr h many)
    obtain ⟨A,B,a,b,ai,bi,ta,tb,dis⟩ := split
    obtain ⟨r,hr⟩ := ray_when_dense G A ai ta
      (fun Y sub yi ty fin => good ⟨Y,sub.trans a,yi,ty,fin⟩)
    obtain ⟨s,hs⟩ := ih B bi tb
    exact pack_more G a b dis r hr s hs

/-- The cut argument needs neither countability nor global connectivity. -/
theorem bounded_packing_model (minor : H1) {V : Type} (G : SimpleGraph V)
    (noclique : ¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y))
    (X : Set V) (inf : X.Infinite) (tr : ((fun x => G.neighborSet x \ X) '' X).Finite)
    (bounded : ¬ ∀ m : ℕ, ∃ r : Fin m × ℕ ↪ V,
      ∀ a n, r (a,n) ∈ X ∧ G.Adj (r (a,n)) (r (a,n+1))) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  by_contra bad
  apply bounded
  refine transfer_packing G noclique ?_ X inf tr
  intro Y yi ty fin
  exact Classical.byContradiction fun h => bad (local_model minor G Y yi ty fin h)

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R3.H3 := by
  intro minor residual V _ _ G connected high _ _ noclique blocked
  by_contra bad
  apply bad
  apply residual V G connected high noclique blocked
  intro X inf tr
  exact Classical.byContradiction fun h => bad (bounded_packing_model minor G noclique X inf tr h)

end OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R3
