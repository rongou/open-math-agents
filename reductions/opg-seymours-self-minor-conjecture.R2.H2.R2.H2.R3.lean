import OMAReductions.R_opg_seymours_self_minor_conjecture_R2_H2_R2

/-!
# One-ended labelled graphs and Cantor families of ends

Author: Ethan
Credit: @Ethant35

The argument applies to every connected countably infinite graph. The
finite input H1 is the finite vertex-labelled graph minor theorem of
Robertson and Seymour (Graph Minors XXIII). It suffices to prove the
remaining cases H2, H3, H4. The first is a locally finite graph with
a single end supporting arbitrarily many disjoint rays. In the other
two, every infinite component after every finite cut contains a Cantor
family of ends. Either all degrees are finite, or there are infinitely
many vertices of infinite degree in every such component.

The cut and gluing lemmas are from my PRs 263998 and 264243. The shift
lemma is from @i-qedaudit. The external labels were also used for
bounded treedepth by @para1lel in PR 197301. For the countable clique
and extension of a model, see the credits on the individual lemmas.
The classification below uses the inverse limit definition of ends in
Mathlib. No assumption of local finiteness is made in the construction
of the binary system of components. For each finite cut the end projection
depends on a finite prefix of the binary input, uniformly in the input.
The two locally finite cases use finite vertex labels, with one witness
to the label inside each branch set. All three infinite cases are open
inputs to this proof.
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R3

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

/-- Only one end, with unbounded ray packing. Finite labels allow a
later extension to the whole graph across the deleted finite cut. -/
def H2 : Prop :=
  ∀ (V A : Type) [Countable V] [Infinite V] [Finite A] (G : SimpleGraph V), G.Connected →
    (∀ v, (G.neighborSet v).Finite) → Nonempty (Unique G.end) →
    (∀ m : ℕ, ∃ r : Fin m × ℕ ↪ V, ∀ i n, G.Adj (r (i,n)) (r (i,n+1))) →
    ∀ c : V → A, ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B ∧
      ∀ x, ∃ y ∈ B x, c x = c y

/-- The locally finite case with a Cantor family in every infinite
component, after every finite deletion. Labels record a fixed exterior. -/
def H3 : Prop :=
  ∀ (V A : Type) [Countable V] [Infinite V] [Finite A] (G : SimpleGraph V), G.Connected →
    (∀ v, (G.neighborSet v).Finite) →
    (∀ (K : Finset V) (C : G.ComponentCompl K), (C : Set V).Infinite →
      ∃ e : (ℕ → Bool) ↪ G.end, (∀ f, (e f).val (Opposite.op K) = C) ∧
        ∀ F : Finset V, ∃ n : ℕ, ∀ f g : ℕ → Bool, (∀ i < n, f i = g i) →
          (e f).val (Opposite.op F) = (e g).val (Opposite.op F)) →
    ∀ c : V → A, ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B ∧
      ∀ x, ∃ y ∈ B x, c x = c y

/-- The remaining case has a Cantor family and infinitely many vertices
of infinite degree inside every infinite component of a finite deletion.
The union of all finite components of any such deletion is finite. -/
def H4 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)) →
    (∀ K : Finset V,
      {v | ∃ C : G.ComponentCompl K, v ∈ C ∧ (C : Set V).Finite}.Finite) →
    (∀ (K : Finset V) (C : G.ComponentCompl K), (C : Set V).Infinite →
      {x ∈ (C : Set V) | (G.neighborSet x ∩ (C : Set V)).Infinite}.Infinite) →
    (∀ (K : Finset V) (C : G.ComponentCompl K), (C : Set V).Infinite →
      ∃ e : (ℕ → Bool) ↪ G.end, (∀ f, (e f).val (Opposite.op K) = C) ∧
        ∀ F : Finset V, ∃ n : ℕ, ∀ f g : ℕ → Bool, (∀ i < n, f i = g i) →
          (e f).val (Opposite.op F) = (e g).val (Opposite.op F)) →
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

/-- Two observations from a single end are never disjoint, even when
their two finite cuts are incomparable. -/
lemma meets {V : Type} {G : SimpleGraph V} (e : G.end) (K L : Finset V) :
    ¬ Disjoint (ComponentCompl.supp (e.val (Opposite.op K))) (ComponentCompl.supp (e.val (Opposite.op L))) := by
  classical
  let D : G.ComponentCompl (K ∪ L : Finset V) := e.val (Opposite.op (K ∪ L))
  have sub (F : Finset V) (h : F ⊆ K ∪ L) : (D : Set V) ⊆ (ComponentCompl.supp (e.val (Opposite.op F))) :=
    (ComponentCompl.hom_eq_iff_le D (Finset.coe_subset.mpr h) _).mp
      (e.prop (CategoryTheory.opHomOfLE h))
  obtain ⟨v,hv⟩ := ComponentCompl.nonempty D
  exact Set.not_disjoint_iff.mpr ⟨v,sub K Finset.subset_union_left hv,
    sub L Finset.subset_union_right hv⟩

/-- An antitone sequence of components for a cofinal family of cuts
determines an end. Its value at any other cut is recovered by projection. -/
lemma nested_end {V : Type} (G : SimpleGraph V)
    (K : ℕ → Finset V) (C : ∀ n, G.ComponentCompl (K n))
    (anti : Antitone fun n => (C n : Set V))
    (cofinal : ∀ F : Finset V, ∃ n, F ⊆ K n) :
    ∃ e : G.end, ∀ n, e.val (Opposite.op (K n)) = C n := by
  classical
  have hit (i j : ℕ) : ∃ x, x ∈ C i ∧ x ∈ C j := by
    obtain ⟨x,hx⟩ := ComponentCompl.nonempty (C (max i j))
    exact ⟨x,anti (le_max_left i j) hx,anti (le_max_right i j) hx⟩
  choose idx larger using cofinal
  let e (F : (Finset V)ᵒᵖ) : G.ComponentCompl F.unop :=
    (C (idx F.unop)).hom (Finset.coe_subset.mpr (larger F.unop))
  have incl (F) : (C (idx (Opposite.unop F)) : Set V) ⊆ (e F : Set V) :=
    ComponentCompl.subset_hom _ _
  have sec : e ∈ G.end := by
    intro K' L f
    have h : (L.unop : Set V) ⊆ K'.unop := Finset.coe_subset.mpr (CategoryTheory.le_of_op_hom f)
    apply (ComponentCompl.hom_eq_iff_not_disjoint (e K') h (e L)).mpr
    obtain ⟨x,hx,hy⟩ := hit (idx K'.unop) (idx L.unop)
    exact Set.not_disjoint_iff.mpr ⟨x,incl K' hx,incl L hy⟩
  refine ⟨⟨e,sec⟩,?_⟩
  intro n
  exact (ComponentCompl.hom_eq_iff_not_disjoint (C (idx (K n)))
    (Finset.coe_subset.mpr (larger (K n))) (C n)).mpr (Set.not_disjoint_iff.mpr (hit _ _))

open CategoryTheory in
/-- Each infinite component can be split into two smaller infinite
components after an arbitrarily prescribed additional deletion. Enumerate
all finite cuts and include one at each stage. The selected end is
determined on any given cut by a fixed finite prefix of the binary input. -/
theorem cantor_ends {V : Type} [Countable V] (G : SimpleGraph V)
    (split : ∀ (K : Finset V) (C : G.ComponentCompl K), (C : Set V).Infinite →
      ∀ F : Finset V, ∃ L : Finset V, K ⊆ L ∧ F ⊆ L ∧ ∃ A B : G.ComponentCompl L,
        (A : Set V).Infinite ∧ (B : Set V).Infinite ∧
        (A : Set V) ⊆ C ∧ (B : Set V) ⊆ C ∧ Disjoint (A : Set V) (B : Set V))
    (K : Finset V) (C : G.ComponentCompl K) (inf : (C : Set V).Infinite) :
      ∃ e : (ℕ → Bool) ↪ G.end, (∀ f, (e f).val (Opposite.op K) = C) ∧
        ∀ F : Finset V, ∃ n : ℕ, ∀ f g : ℕ → Bool, (∀ i < n, f i = g i) →
          (e f).val (Opposite.op F) = (e g).val (Opposite.op F) := by
  classical
  obtain ⟨F,hF⟩ := exists_surjective_nat (Finset V)
  let S := Σ J : Finset V, {D : G.ComponentCompl J // (D : Set V).Infinite}
  let U (s : S) : Set V := s.2.val
  have fork (n : ℕ) (s : S) : ∃ t : Bool → S,
      (∀ b, F n ⊆ (t b).1 ∧ U (t b) ⊆ U s) ∧ Disjoint (U (t false)) (U (t true)) := by
    obtain ⟨L,_,lf,A,B,ai,bi,a,b,d⟩ := split s.1 s.2.val s.2.property (F n)
    refine ⟨fun i => if i then ⟨L,B,bi⟩ else ⟨L,A,ai⟩,?_,d⟩
    intro i
    cases i
    · exact ⟨lf,a⟩
    · exact ⟨lf,b⟩
  choose next child apart using fork
  let path (f : ℕ → Bool) := Nat.rec (motive := fun _ => S)
    ⟨K,C,inf⟩ (fun n s => next n s (f n))
  have step (f n) : path f (n+1) = next n (path f n) (f n) := rfl
  have dec (f) : Antitone fun n => U (path f n) :=
    antitone_nat_of_succ_le fun n => (child n (path f n) (f n)).2
  have cofinal (f) (J : Finset V) : ∃ n, J ⊆ (path f n).1 := by
    obtain ⟨n,rfl⟩ := hF J
    exact ⟨n+1,(child n (path f n) (f n)).1⟩
  choose e he using fun f => nested_end G (fun n => (path f n).1)
    (fun n => (path f n).2.val) (dec f) (cofinal f)
  have agree (f g) (h : e f = e g) (n : ℕ) :
      ¬ Disjoint (U (path f n)) (U (path g n)) := by
    have hm := meets (e f) (path f n).1 (path g n).1
    rw [he f n,h,he g n] at hm
    exact hm
  have inj : Function.Injective e := by
    intro f g h
    have eq (n) (p : path f n = path g n) : f n = g n := by
      have hm := agree f g h (n+1)
      rw [step,step,p] at hm
      cases hf : f n <;> cases hg : g n
      · rfl
      · rw [hf,hg] at hm
        exact (hm (apart _ _)).elim
      · rw [hf,hg] at hm
        exact (hm (apart _ _).symm).elim
      · rfl
    funext n
    apply eq
    induction n with
    | zero => rfl
    | succ n ih => rw [step,step,eq n ih,ih]
  refine ⟨⟨e,inj⟩,fun f => he f 0,?_⟩
  intro J
  obtain ⟨n,rfl⟩ := hF J
  refine ⟨n+1,?_⟩
  intro f g same
  have agree_until (m) (le : m ≤ n+1) : path f m = path g m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [step,step,same m le,ih (by omega)]
  have hsub : F n ⊆ (path f (n+1)).1 := (child n (path f n) (f n)).1
  change (e f).val (Opposite.op (F n)) = (e g).val (Opposite.op (F n))
  let q : Opposite.op (path f (n+1)).1 ⟶ Opposite.op (F n) := CategoryTheory.opHomOfLE hsub
  rw [← (e f).prop q,← (e g).prop q]
  have hfg : (e f).val (Opposite.op (path f (n+1)).1) =
      (e g).val (Opposite.op (path f (n+1)).1) := by
    rw [he f (n+1),agree_until _ le_rfl,he g (n+1)]
  rw [hfg]

/-- The carrier of a component of a vertex deletion induces a connected
graph in the original ambient type. -/
lemma connected_carrier {V : Type} (G : SimpleGraph V)
    {K : Set V} (C : G.ComponentCompl K) : (G.induce (C : Set V)).Connected := by
  let D : (G.induce Kᶜ).ConnectedComponent := C
  let f : D.toSimpleGraph →g (G.induce (C : Set V)) :=
    ⟨fun x => ⟨x.val.val,x.val.property,x.property⟩,fun h => h⟩
  refine D.connected_toSimpleGraph.map f ?_
  rintro ⟨v,hv,eq⟩
  exact ⟨⟨⟨v,hv⟩,eq⟩,rfl⟩

/-- An infinite union of finite components on one side of a finite cut
is internally locally finite and admits no ray. -/
lemma finite_remainder {V : Type} (G : SimpleGraph V)
    (pack : ∀ (X K : Set V), X.Infinite → K.Finite →
      (∀ x ∈ X, ∀ y, G.Adj x y → y ∉ X → y ∈ K) →
      (∀ x ∈ X, (G.neighborSet x ∩ X).Finite) →
      ∀ m : ℕ, ∃ r : Fin m × ℕ ↪ V, ∀ i n, r (i,n) ∈ X ∧ G.Adj (r (i,n)) (r (i,n+1)))
    (K : Finset V) : {v | ∃ C : G.ComponentCompl K, v ∈ C ∧ (C : Set V).Finite}.Finite := by
  let X := {v | ∃ C : G.ComponentCompl K, v ∈ C ∧ (C : Set V).Finite}
  have away : ∀ v ∈ X, v ∉ K := by
    rintro v ⟨C,hv,_⟩
    exact ComponentCompl.notMem_of_mem hv
  have rim : ∀ x ∈ X, ∀ y, G.Adj x y → y ∉ X → y ∈ K := by
    rintro x ⟨C,hx,fc⟩ y e n
    exact Classical.byContradiction fun hy =>
      n ⟨C,ComponentCompl.mem_of_adj x y hx hy e,fc⟩
  have fin : ∀ x ∈ X, (G.neighborSet x ∩ X).Finite := by
    rintro x ⟨C,hx,fc⟩
    exact fc.subset fun y h => ComponentCompl.mem_of_adj x y hx (away y h.2) h.1
  by_contra inf
  obtain ⟨r,hr⟩ := pack X K inf K.finite_toSet rim fin 1
  obtain ⟨C,hc,fc⟩ := (hr 0 0).1
  have inside (n : ℕ) : r (0,n) ∈ C := by
    induction n with
    | zero => exact hc
    | succ n ih =>
      exact ComponentCompl.mem_of_adj _ _ ih (away _ (hr 0 _).1) (hr 0 n).2
  have inj : Function.Injective fun n => r (0,n) :=
    fun _ _ h => (Prod.mk.inj (r.injective h)).2
  exact (Set.infinite_range_of_injective inj) (fc.subset (Set.range_subset_iff.mpr inside))

/-- If no sufficiently late cut splits C, all but finitely many of
its vertices lie together in one connected piece after any finite
deletion. This also accounts for the vertices in the cut itself. -/
lemma cofinite_core {V : Type} (G : SimpleGraph V)
    (small : ∀ K : Finset V,
      {v | ∃ C : G.ComponentCompl K, v ∈ C ∧ (C : Set V).Finite}.Finite)
    (K : Finset V) (C : G.ComponentCompl K) (inf : (C : Set V).Infinite)
    (F : Finset V)
    (stop : ¬ ∃ L : Finset V, K ⊆ L ∧ F ⊆ L ∧ ∃ A B : G.ComponentCompl L,
      (A : Set V).Infinite ∧ (B : Set V).Infinite ∧
      (A : Set V) ⊆ C ∧ (B : Set V) ⊆ C ∧ Disjoint (A : Set V) (B : Set V))
    (S : Set V) (fs : S.Finite) : ∃ D : Set V, D ⊆ (C : Set V) \ S ∧
      (G.induce D).Connected ∧ ((C : Set V) \ D).Finite := by
  classical
  let L := K ∪ F ∪ fs.toFinset
  have kl : K ⊆ L := Finset.subset_union_left.trans Finset.subset_union_left
  have fl : F ⊆ L := Finset.subset_union_right.trans Finset.subset_union_left
  have sl : S ⊆ (L : Set V) := fun _ h => Finset.mem_union_right _ (fs.mem_toFinset.mpr h)
  let T := (L : Set V) ∪ {v | ∃ A : G.ComponentCompl L, v ∈ A ∧ (A : Set V).Finite}
  have ft : T.Finite := L.finite_toSet.union (small L)
  have large (x : V) (hx : x ∈ (C : Set V) \ T) :
      ∃ A : G.ComponentCompl L, x ∈ A ∧ (A : Set V).Infinite ∧ (A : Set V) ⊆ C := by
    have xl : x ∉ (L : Set V) := fun h => hx.2 (Or.inl h)
    let A := G.componentComplMk xl
    have xa : x ∈ A := G.componentComplMk_mem xl
    have ac := (ComponentCompl.hom_eq_iff_not_disjoint A (Finset.coe_subset.mpr kl) C).mpr
      (Set.not_disjoint_iff.mpr ⟨x,xa,hx.1⟩)
    exact ⟨A,xa,fun h => hx.2 (Or.inr ⟨A,xa,h⟩),
      (ComponentCompl.hom_eq_iff_le A _ C).mp ac⟩
  obtain ⟨x,hx⟩ := (inf.sdiff ft).nonempty
  obtain ⟨A,_,ai,ac⟩ := large x hx
  refine ⟨A,fun _ h => ⟨ac h,fun s => ComponentCompl.notMem_of_mem h (sl s)⟩,
    connected_carrier G A,ft.subset ?_⟩
  rintro y ⟨yc,ya⟩
  by_contra yt
  obtain ⟨B,yb,bi,bc⟩ := large y ⟨yc,yt⟩
  have ne : A ≠ B := fun e => ya (e.symm ▸ yb)
  exact stop ⟨L,kl,fl,A,B,ai,bi,ac,bc,ComponentCompl.pairwise_disjoint ne⟩

/-- A set closed under edges outside a cut contains every component
of the cut complement which it meets. -/
lemma absorb_component {V : Type} (G : SimpleGraph V)
    {K X : Set V} (closed : ∀ x ∈ X, ∀ y, y ∉ K → G.Adj x y → y ∈ X)
    (C : G.ComponentCompl K) {x : V} (hx : x ∈ C) (xx : x ∈ X) :
    (C : Set V) ⊆ X := by
  have along {u v : (Kᶜ : Set V)} (p : (G.induce Kᶜ).Walk u v) :
      u.val ∈ X → v.val ∈ X := by
    induction p with
    | nil => exact id
    | @cons u v w e _ ih =>
      exact fun h => ih (closed _ h v v.property e)
  intro y hy
  obtain ⟨nx,ex⟩ := hx
  obtain ⟨ny,ey⟩ := hy
  have h : (G.induce Kᶜ).Reachable ⟨x,nx⟩ ⟨y,ny⟩ :=
    ConnectedComponent.eq.mp (ex.trans ey.symm)
  obtain ⟨p⟩ := h
  exact along p xx

lemma whole_component {V : Type} (G : SimpleGraph V) (K X : Set V)
    (away : ∀ x ∈ X, x ∉ K) (conn : (G.induce X).Connected)
    (closed : ∀ x ∈ X, ∀ y, y ∉ K → G.Adj x y → y ∈ X) :
    ∃ C : G.ComponentCompl K, (C : Set V) = X := by
  obtain ⟨⟨x,hx⟩⟩ := conn.nonempty
  have sub : X ⊆ Kᶜ := fun _ h => away _ h
  refine ⟨G.componentComplMk (away x hx),
    Set.Subset.antisymm (absorb_component G closed _ (G.componentComplMk_mem _) hx) ?_⟩
  intro y hy
  exact ⟨away y hy,ConnectedComponent.eq.mpr
    ((conn.preconnected ⟨y,hy⟩ ⟨x,hx⟩).map (induceHom Hom.id sub))⟩

/-- A connected component on the ambient side of the cut also gives
an entire component in an induced subgraph containing it. -/
lemma pull_component {V : Type} (G : SimpleGraph V) (Y : Set V)
    {L : Set V} (A : G.ComponentCompl L) (sub : (A : Set V) ⊆ Y) :
    ∃ U : (G.induce Y).ComponentCompl (Subtype.val ⁻¹' L),
      (U : Set Y) = Subtype.val ⁻¹' (A : Set V) := by
  let T : Set Y := Subtype.val ⁻¹' (A : Set V)
  have co : ((G.induce Y).induce T).Connected := by
    let f : G.induce (A : Set V) →g (G.induce Y).induce T :=
      ⟨fun x => ⟨⟨x.val,sub x.property⟩,x.property⟩,fun h => h⟩
    exact (connected_carrier G A).map f (by rintro ⟨⟨x,_⟩,h⟩; exact ⟨⟨x,h⟩,rfl⟩)
  exact whole_component (G.induce Y) _ T (fun x h => ComponentCompl.notMem_of_mem (C := A) (c := x.val) h)
    co (fun x hx y ny e => ComponentCompl.mem_of_adj x.val y.val hx ny e)

/-- Splitting is inherited by any infinite induced graph with a finite
outside boundary. Project the larger of the two prescribed cuts into
the ambient graph, then pull the two new components back together. -/
lemma split_inside {V : Type} (G : SimpleGraph V)
    (small : ∀ K : Finset V,
      {v | ∃ C : G.ComponentCompl K, v ∈ C ∧ (C : Set V).Finite}.Finite)
    (split : ∀ (K : Finset V) (C : G.ComponentCompl K), (C : Set V).Infinite →
      ∀ F : Finset V, ∃ L : Finset V, K ⊆ L ∧ F ⊆ L ∧ ∃ A B : G.ComponentCompl L,
        (A : Set V).Infinite ∧ (B : Set V).Infinite ∧
        (A : Set V) ⊆ C ∧ (B : Set V) ⊆ C ∧ Disjoint (A : Set V) (B : Set V))
    (Y R : Set V) (fr : R.Finite)
    (rim : ∀ x ∈ Y, ∀ y, G.Adj x y → y ∉ Y → y ∈ R)
    (J : Finset Y) (C : (G.induce Y).ComponentCompl J) (inf : (C : Set Y).Infinite)
    (F : Finset Y) :
    ∃ M : Finset Y, J ⊆ M ∧ F ⊆ M ∧ ∃ U W : (G.induce Y).ComponentCompl M,
      (U : Set Y).Infinite ∧ (W : Set Y).Infinite ∧
      (U : Set Y) ⊆ C ∧ (W : Set Y) ⊆ C ∧ Disjoint (U : Set Y) (W : Set Y) := by
  classical
  let X := Subtype.val '' (C : Set Y)
  have xi : X.Infinite := inf.image Subtype.val_injective.injOn
  let E := (fr.union ((J ∪ F).finite_toSet.image Subtype.val)).toFinset
  have eqE : (E : Set V) = R ∪ Subtype.val '' ((J ∪ F : Finset Y) : Set Y) :=
    Set.Finite.coe_toFinset _
  have closed : ∀ x ∈ X, ∀ y, y ∉ (E : Set V) → G.Adj x y → y ∈ X := by
    rintro _ ⟨x,hx,rfl⟩ y ny e
    rw [eqE] at ny
    have yy : y ∈ Y := Classical.byContradiction fun h => ny (Or.inl (rim _ x.property _ e h))
    have n : (⟨y,yy⟩ : Y) ∉ (J : Set Y) := fun h => ny
      (Or.inr ⟨⟨y,yy⟩,Finset.mem_union_left _ h,rfl⟩)
    exact ⟨⟨y,yy⟩,ComponentCompl.mem_of_adj _ _ hx n e,rfl⟩
  obtain ⟨x,hx,nx⟩ := (xi.sdiff (E.finite_toSet.union (small E))).nonempty
  have xe : x ∉ (E : Set V) := fun h => nx (Or.inl h)
  let D := G.componentComplMk xe
  have xd : x ∈ D := G.componentComplMk_mem xe
  have di : (D : Set V).Infinite := fun h => nx (Or.inr ⟨D,xd,h⟩)
  have dx := absorb_component G closed D xd hx
  obtain ⟨L,el,_,A,B,ai,bi,ad,bd,dis⟩ := split E D di ∅
  let M := (L.finite_toSet.preimage (Subtype.val_injective.injOn (s := _)) (α := Y)).toFinset
  have eqM : (M : Set Y) = Subtype.val ⁻¹' (L : Set V) := Set.Finite.coe_toFinset _
  have cut : J ∪ F ⊆ M := by
    intro v hv
    change v ∈ (M : Set Y)
    rw [eqM]
    apply el
    change v.val ∈ (E : Set V)
    rw [eqE]
    exact Or.inr ⟨v,hv,rfl⟩
  have lift (P : G.ComponentCompl L) (pi : (P : Set V).Infinite) (pd : (P : Set V) ⊆ D) :
      ∃ U : (G.induce Y).ComponentCompl M, (U : Set Y).Infinite ∧
        (U : Set Y) ⊆ C ∧ ∀ v ∈ (U : Set Y), v.val ∈ P := by
    have px := pd.trans dx
    have py : (P : Set V) ⊆ Y := by
      intro v h
      obtain ⟨w,_,rfl⟩ := px h
      exact w.property
    have infp : (Subtype.val ⁻¹' (P : Set V) : Set Y).Infinite := by
      intro h
      apply pi
      exact (h.image Subtype.val).subset fun v hv => ⟨⟨v,py hv⟩,hv,rfl⟩
    rw [eqM]
    obtain ⟨U,u⟩ := pull_component G Y P py
    refine ⟨U,u.symm ▸ infp,?_,fun v hv => by rw [u] at hv; exact hv⟩
    rw [u]
    intro v h
    obtain ⟨w,hw,e⟩ := px h
    exact (Subtype.ext e : w = v) ▸ hw
  obtain ⟨U,ui,uc,ua⟩ := lift A ai ad
  obtain ⟨W,wi,wc,wb⟩ := lift B bi bd
  exact ⟨M,Finset.subset_union_left.trans cut,Finset.subset_union_right.trans cut,
    U,W,ui,wi,uc,wc,Set.disjoint_left.mpr fun v hu hw =>
      Set.disjoint_left.mp dis (ua v hu) (wb v hw)⟩

/-- Two infinite subsets of the core can be linked outside any prescribed
finite set, using just the finite support of a walk. -/
lemma link_in_core {V : Type} (G : SimpleGraph V) (X : Set V)
    (core : ∀ S : Set V, S.Finite → ∃ D : Set V, D ⊆ X \ S ∧
      (G.induce D).Connected ∧ (X \ D).Finite)
    {E F S : Set V} (es : E ⊆ X) (fs : F ⊆ X)
    (ei : E.Infinite) (fi : F.Infinite) (fin : S.Finite) :
    ∃ A : Set V, A.Finite ∧ A ⊆ X \ S ∧ (G.induce A).Connected ∧
      (∃ x ∈ A, x ∈ E) ∧ ∃ y ∈ A, y ∈ F := by
  obtain ⟨D,ds,dc,fd⟩ := core S fin
  obtain ⟨x,hx,nx⟩ := (ei.sdiff fd).nonempty
  obtain ⟨y,hy,ny⟩ := (fi.sdiff fd).nonempty
  have xd : x ∈ D := Classical.byContradiction fun h => nx ⟨es hx,h⟩
  have yd : y ∈ D := Classical.byContradiction fun h => ny ⟨fs hy,h⟩
  obtain ⟨p⟩ := dc.preconnected ⟨x,xd⟩ ⟨y,yd⟩
  let A : Set D := {u | u ∈ p.support}
  refine ⟨Subtype.val '' A,(List.finite_toSet p.support).image _,
    Set.image_subset_iff.mpr (fun z _ => ds z.property),?_,
    ⟨x,⟨⟨x,xd⟩,p.start_mem_support,rfl⟩,hx⟩,y,⟨⟨y,yd⟩,p.end_mem_support,rfl⟩,hy⟩
  let f : (G.induce D).induce A →g G.induce (Subtype.val '' A) :=
    ⟨fun z => ⟨z.val.val,z.val,z.property,rfl⟩,fun h => h⟩
  exact p.connected_induce_support.map f (by rintro ⟨_,z,hz,rfl⟩; exact ⟨⟨z,hz⟩,rfl⟩)

/-- In an unsplittable region, infinitely many vertices of infinite degree
give a countable clique minor. Each new finite branch has a fresh centre
and links to all previous branches outside their finite union. The links
inside one new branch may overlap freely. -/
lemma clique_of_centres {V : Type} (G : SimpleGraph V) (X : Set V)
    (core : ∀ S : Set V, S.Finite → ∃ D : Set V, D ⊆ X \ S ∧
      (G.induce D).Connected ∧ (X \ D).Finite)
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
          link_in_core G X core inter_subset_right inter_subset_right hz.2 xd.2 fin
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

/-- The actual end type is a singleton. Each of its values has infinite
support and must meet the cofinite connected set at the same cut. -/
lemma unique_of_cofinite {W : Type} [Infinite W] (H : SimpleGraph W)
    (hc : H.Connected) (hf : ∀ w, (H.neighborSet w).Finite)
    (cover : ∀ S : Set W, S.Finite → ∃ D : Set W, D ⊆ Sᶜ ∧
      (H.induce D).Connected ∧ Dᶜ.Finite) : Nonempty (Unique H.end) := by
  classical
  let _ : H.LocallyFinite := fun w => (hf w).fintype
  let _ : Fact H.Preconnected := ⟨hc.preconnected⟩
  obtain ⟨e,he⟩ := H.nonempty_ends_of_infinite
  have eq (a b : H.end) (S : Finset W) :
      a.val (Opposite.op S) = b.val (Opposite.op S) := by
    obtain ⟨D,ds,dc,fd⟩ := cover S S.finite_toSet
    have hit (p : H.end) : ∃ x ∈ D, ∃ h : x ∉ (S : Set W),
        H.componentComplMk h = p.val (Opposite.op S) := by
      obtain ⟨x,⟨h,eq⟩,n⟩ := ((H.end_componentCompl_infinite p (Opposite.op S)).sdiff fd).nonempty
      exact ⟨x,not_not.mp n,h,eq⟩
    obtain ⟨x,hx,nx,ax⟩ := hit a
    obtain ⟨y,hy,ny,by'⟩ := hit b
    have h := (dc.preconnected ⟨x,hx⟩ ⟨y,hy⟩).map (induceHom Hom.id ds)
    exact ax.symm.trans ((ConnectedComponent.eq.mpr h).trans by')
  refine ⟨⟨⟨⟨e,he⟩⟩,?_⟩⟩
  intro p
  apply Subtype.ext
  funext S
  exact eq p ⟨e,he⟩ S.unop

/-- The connectivity property passes to a cofinite induced subgraph. -/
lemma core_inherit {V : Type} (G : SimpleGraph V) (X : Set V)
    (core : ∀ S : Set V, S.Finite → ∃ D : Set V, D ⊆ X \ S ∧
      (G.induce D).Connected ∧ (X \ D).Finite)
    {Y : Set V} (sub : Y ⊆ X) (cof : (X \ Y).Finite)
    (S : Set Y) (fin : S.Finite) :
    ∃ D : Set Y, D ⊆ Sᶜ ∧ ((G.induce Y).induce D).Connected ∧ Dᶜ.Finite := by
  obtain ⟨Z,sz,cz,fz⟩ := core _ (cof.union (fin.image Subtype.val))
  have zy : Z ⊆ Y := fun _ h =>
    Classical.byContradiction fun n => (sz h).2 (Or.inl ⟨(sz h).1,n⟩)
  let D : Set Y := Subtype.val ⁻¹' Z
  refine ⟨D,fun u hu n => (sz hu).2 (Or.inr ⟨u,n,rfl⟩),?_,?_⟩
  · let f : G.induce Z →g (G.induce Y).induce D :=
      ⟨fun x => ⟨⟨x.val,zy x.property⟩,x.property⟩,fun h => h⟩
    exact cz.map f (by rintro ⟨⟨x,_⟩,hx⟩; exact ⟨⟨x,hx⟩,rfl⟩)
  · exact (fz.preimage (Subtype.val_injective.injOn (s := _))).subset
      fun u h => ⟨sub u.property,h⟩

-- Adapted from the component extension in PR 112862, used in
-- https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/opg-seymours-self-minor-conjecture.R3.lean#L31-L93
/-- A labelled proper model within C extends by singletons outside C.
A witness to properness inside C remains a witness in the whole graph. -/
theorem extend_labelled {V : Type} (G : SimpleGraph V) (C : Set V)
    {B : C → Set C} (hB : IsSelfMinorModel (G.induce C) B) (hP : IsProperModel (G.induce C) B)
    (labels : ∀ x : C, ∃ y ∈ B x, ∀ v ∉ C, G.Adj x.val v → G.Adj y.val v) :
    ∃ D : V → Set V, IsSelfMinorModel G D ∧ IsProperModel G D := by
  classical
  let D (v : V) : Set V :=
    if hv : v ∈ C then Subtype.val '' B ⟨v,hv⟩ else {v}
  have ins (v : C) : D v.val = Subtype.val '' B v := dif_pos v.property
  have outs {v : V} (hv : v ∉ C) : D v = {v} := dif_neg hv
  have same {u v w : V} (hu : w ∈ D u) (hv : w ∈ D v) : u = v := by
    by_cases a : u ∈ C <;> by_cases b : v ∈ C
    · rw [ins ⟨_,a⟩] at hu
      rw [ins ⟨_,b⟩] at hv
      obtain ⟨x,hx,rfl⟩ := hu
      obtain ⟨y,hy,e⟩ := hv
      have hxy : y = x := Subtype.ext e
      subst y
      by_contra ne
      exact Set.disjoint_left.mp (hB.2.1 (show (⟨u,a⟩ : C) ≠ ⟨v,b⟩ from fun eq => ne (congrArg Subtype.val eq))) hx hy
    · rw [ins ⟨_,a⟩] at hu
      rw [outs b, Set.mem_singleton_iff] at hv
      obtain ⟨x,_,rfl⟩ := hu
      exact False.elim (b (hv ▸ x.property))
    · rw [ins ⟨_,b⟩] at hv
      rw [outs a, Set.mem_singleton_iff] at hu
      obtain ⟨x,_,rfl⟩ := hv
      exact False.elim (a (hu ▸ x.property))
    · simp_all
  refine ⟨D, ⟨?_, fun u v huv => Set.disjoint_left.mpr fun w hu hv => huv (same hu hv), ?_⟩, ?_⟩
  · intro v
    by_cases hv : v ∈ C
    · rw [ins ⟨_,hv⟩]
      let S := B ⟨v,hv⟩
      let φ : ((G.induce C).induce S) →g (G.induce (Subtype.val '' S)) :=
        ⟨fun x => ⟨x.val.val, x.val, x.property, rfl⟩, fun h => h⟩
      exact (hB.1 ⟨v,hv⟩).map φ (by rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩)
    · rw [outs hv]
      exact Connected.of_subsingleton
  · intro u v hadj
    by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
    · obtain ⟨x,hx,y,hy,hxy⟩ := hB.2.2 ⟨u,hu⟩ ⟨v,hv⟩ hadj
      rw [ins ⟨_,hu⟩,ins ⟨_,hv⟩]
      exact ⟨x,⟨x,hx,rfl⟩,y,⟨y,hy,rfl⟩,hxy⟩
    · obtain ⟨x,hx,e⟩ := labels ⟨u,hu⟩
      rw [ins ⟨_,hu⟩,outs hv]
      exact ⟨x,⟨x,hx,rfl⟩,v,rfl,e v hv hadj⟩
    · obtain ⟨y,hy,e⟩ := labels ⟨v,hv⟩
      rw [outs hu,ins ⟨_,hv⟩]
      exact ⟨u,rfl,y,⟨y,hy,rfl⟩,(e u hu hadj.symm).symm⟩
    · rw [outs hu,outs hv]
      exact ⟨u,rfl,v,rfl,hadj⟩
  · rcases hP with ⟨w,hw⟩ | ⟨v,x,hx,y,hy,hne⟩ | ⟨u,v,x,y,huv,hna,hx,hy,hxy⟩
    · left
      refine ⟨w,fun v hv => ?_⟩
      by_cases h : v ∈ C
      · rw [ins ⟨_,h⟩] at hv
        obtain ⟨z,hz,he⟩ := hv
        exact hw ⟨v,h⟩ ((Subtype.ext he : z = w) ▸ hz)
      · rw [outs h, Set.mem_singleton_iff] at hv
        exact h (hv ▸ w.property)
    · right; left
      refine ⟨v, x, ?_, y, ?_, fun h => hne (Subtype.ext h)⟩
      · rw [ins]; exact ⟨x,hx,rfl⟩
      · rw [ins]; exact ⟨y,hy,rfl⟩
    · right; right
      refine ⟨u,v,x,y,fun h => huv (Subtype.ext h), hna, ?_, ?_,hxy⟩
      · rw [ins]; exact ⟨x,hx,rfl⟩
      · rw [ins]; exact ⟨y,hy,rfl⟩

/-- Finitely many vertices can have infinite degree inside this region,
as otherwise they supply clique-minor centres. Delete them and keep a
cofinite connected subregion. Its one-end property holds in its own
induced graph, and its exterior is encoded by finitely many labels. -/
theorem isolated_model (one : H2) {V : Type} [Countable V] (G : SimpleGraph V)
    (noclique : ¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y))
    (pack : ∀ (X K : Set V), X.Infinite → K.Finite →
      (∀ x ∈ X, ∀ y, G.Adj x y → y ∉ X → y ∈ K) →
      (∀ x ∈ X, (G.neighborSet x ∩ X).Finite) →
      ∀ m : ℕ, ∃ r : Fin m × ℕ ↪ V, ∀ i n, r (i,n) ∈ X ∧ G.Adj (r (i,n)) (r (i,n+1)))
    (X K : Set V) (inf : X.Infinite) (fk : K.Finite)
    (bd : ∀ x ∈ X, ∀ y, G.Adj x y → y ∉ X → y ∈ K)
    (core : ∀ S : Set V, S.Finite → ∃ D : Set V, D ⊆ X \ S ∧
      (G.induce D).Connected ∧ (X \ D).Finite) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  have hubs : {x ∈ X | (G.neighborSet x ∩ X).Infinite}.Finite :=
    Classical.byContradiction fun h => noclique (clique_of_centres G X core h)
  obtain ⟨Y,keep,conn,cof⟩ := core _ hubs
  have sub : Y ⊆ X := keep.trans sdiff_subset
  have yi : Y.Infinite := (inf.sdiff cof).mono fun _ h =>
    Classical.byContradiction fun n => h.2 ⟨h.1,n⟩
  have internal (x) (hx : x ∈ Y) : (G.neighborSet x ∩ Y).Finite := by
    have h : (G.neighborSet x ∩ X).Finite :=
      Classical.byContradiction fun n => (keep hx).2 ⟨sub hx,n⟩
    exact h.subset (inter_subset_inter_right _ sub)
  let T := K ∪ (X \ Y)
  have ft : T.Finite := fk.union cof
  have border : ∀ x ∈ Y, ∀ y, G.Adj x y → y ∉ Y → y ∈ T := by
    intro x hx y e n
    by_cases h : y ∈ X
    · exact Or.inr ⟨h,n⟩
    · exact Or.inl (bd _ (sub hx) y e h)
  let _ : Infinite Y := Set.infinite_coe_iff.mpr yi
  let _ : Finite T := ft.to_subtype
  let H := G.induce Y
  have loc (v : Y) : (H.neighborSet v).Finite := by
    apply ((internal v v.property).preimage (Subtype.val_injective.injOn (s := _))).subset
    exact fun u h => ⟨h,u.property⟩
  have unq := unique_of_cofinite H conn loc (core_inherit G X core sub cof)
  have rays (m : ℕ) : ∃ r : Fin m × ℕ ↪ Y, ∀ i n, H.Adj (r (i,n)) (r (i,n+1)) := by
    obtain ⟨r,hr⟩ := pack Y T yi ft border internal m
    let f (p : Fin m × ℕ) : Y := ⟨r p,(hr p.1 p.2).1⟩
    have inj : Function.Injective f := fun _ _ e => r.injective (congrArg Subtype.val e)
    exact ⟨⟨f,inj⟩,fun i n => (hr i n).2⟩
  let c (x : Y) : Set T := {t | G.Adj x.val t.val}
  obtain ⟨B,model,proper,label⟩ := one Y (Set T) H conn loc unq rays c
  apply extend_labelled G Y model proper
  intro x
  obtain ⟨y,hy,eq⟩ := label x
  refine ⟨y,hy,?_⟩
  intro v n e
  let t : T := ⟨v,border x x.property v e n⟩
  have ht : t ∈ c x := e
  rw [eq] at ht
  exact ht

/-- If even one infinite exposed connected region has finite internal
degrees, the locally finite version of the perfect end-space case applies. -/
lemma perfect_inside (many : H3) {V : Type} [Countable V] (G : SimpleGraph V)
    (small : ∀ K : Finset V,
      {v | ∃ C : G.ComponentCompl K, v ∈ C ∧ (C : Set V).Finite}.Finite)
    (split : ∀ (K : Finset V) (C : G.ComponentCompl K), (C : Set V).Infinite →
      ∀ F : Finset V, ∃ L : Finset V, K ⊆ L ∧ F ⊆ L ∧ ∃ A B : G.ComponentCompl L,
        (A : Set V).Infinite ∧ (B : Set V).Infinite ∧
        (A : Set V) ⊆ C ∧ (B : Set V) ⊆ C ∧ Disjoint (A : Set V) (B : Set V))
    (Y R : Set V) (yi : Y.Infinite) (fr : R.Finite)
    (rim : ∀ x ∈ Y, ∀ y, G.Adj x y → y ∉ Y → y ∈ R)
    (conn : (G.induce Y).Connected)
    (internal : ∀ x ∈ Y, (G.neighborSet x ∩ Y).Finite) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  let _ : Infinite Y := Set.infinite_coe_iff.mpr yi
  let _ : Finite R := fr.to_subtype
  let H := G.induce Y
  have loc (v : Y) : (H.neighborSet v).Finite :=
    ((internal v v.property).preimage (Subtype.val_injective.injOn (s := _))).subset
      (fun u h => ⟨h,u.property⟩)
  let c (x : Y) : Set R := {t | G.Adj x.val t.val}
  obtain ⟨B,model,proper,label⟩ := many Y (Set R) H conn loc
    (cantor_ends H (split_inside G small split Y R fr rim)) c
  apply extend_labelled G Y model proper
  intro x
  obtain ⟨y,hy,eq⟩ := label x
  refine ⟨y,hy,?_⟩
  intro v n e
  let t : R := ⟨v,rim x x.property v e n⟩
  have ht : t ∈ c x := e
  rw [eq] at ht
  exact ht

/-- The alternative to an isolated end holds simultaneously in every
infinite component. It applies without a bound on any vertex degree. -/
theorem end_classification (one : H2) (many : H3) (high : H4) {V : Type} [Countable V] [Infinite V]
    (G : SimpleGraph V) (conn : G.Connected)
    (pack : ∀ (X K : Set V), X.Infinite → K.Finite →
      (∀ x ∈ X, ∀ y, G.Adj x y → y ∉ X → y ∈ K) →
      (∀ x ∈ X, (G.neighborSet x ∩ X).Finite) →
      ∀ m : ℕ, ∃ r : Fin m × ℕ ↪ V, ∀ i n, r (i,n) ∈ X ∧ G.Adj (r (i,n)) (r (i,n+1))) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  by_contra bad
  have noclique : ¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y) := by
    rintro ⟨C,connected,disj,cross⟩
    exact bad (clique_model G C connected disj cross)
  have small := finite_remainder G pack
  have split : ∀ (K : Finset V) (C : G.ComponentCompl K), (C : Set V).Infinite →
      ∀ F : Finset V, ∃ L : Finset V, K ⊆ L ∧ F ⊆ L ∧ ∃ A B : G.ComponentCompl L,
        (A : Set V).Infinite ∧ (B : Set V).Infinite ∧
        (A : Set V) ⊆ C ∧ (B : Set V) ⊆ C ∧ Disjoint (A : Set V) (B : Set V) := by
    intro K C inf F
    by_contra stop
    have boundary : ∀ x ∈ (C : Set V), ∀ y, G.Adj x y → y ∉ (C : Set V) → y ∈ (K : Set V) :=
      fun x hx y e n => Classical.byContradiction fun h =>
        n (ComponentCompl.mem_of_adj x y hx h e)
    exact bad (isolated_model one G noclique pack C K inf K.finite_toSet boundary
      (cofinite_core G small K C inf F stop))
  apply bad
  refine high V G conn noclique small ?_ (cantor_ends G split)
  intro K C inf finite
  obtain ⟨L,_,fl,A,_,ai,_,ac,_,_⟩ := split K C inf (Set.Finite.toFinset finite)
  have internal (x) (hx : x ∈ (A : Set V)) : (G.neighborSet x ∩ (A : Set V)).Finite := by
    have hf : (G.neighborSet x ∩ (C : Set V)).Finite := by
      by_contra hn
      exact ComponentCompl.notMem_of_mem hx
        (fl (finite.mem_toFinset.mpr ⟨ac hx,hn⟩))
    exact hf.subset (inter_subset_inter_right _ ac)
  have rim : ∀ x ∈ (A : Set V), ∀ y, G.Adj x y → y ∉ (A : Set V) → y ∈ (L : Set V) :=
    fun x hx y e n => Classical.byContradiction fun h =>
      n (ComponentCompl.mem_of_adj x y hx h e)
  exact bad (perfect_inside many G small split A L ai L.finite_toSet
    rim (connected_carrier G A) internal)

/-- The classification does not require either of the two additional
exclusions in the parent, or a ray supplied in advance. -/
theorem connected_case (finiteGraphs : H1) (one : H2) (many : H3) (high : H4)
    {V : Type} [Countable V] [Infinite V] (G : SimpleGraph V) (conn : G.Connected) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  by_contra bad
  apply bad
  apply end_classification one many high G conn
  intro X K inf fin bd loc
  have tr : ((fun x => G.neighborSet x \ X) '' X).Finite := by
    apply fin.powerset.subset
    rintro _ ⟨x,hx,rfl⟩
    exact fun y h => bd x hx y h.1 h.2
  exact Classical.byContradiction fun no => bad (local_model finiteGraphs G X inf tr loc no)

theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2.H2 := by
  intro finiteGraphs one many high V _ _ G conn _ _ _
  exact connected_case finiteGraphs one many high G conn

end OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R3
