import OMAStatements.S_mo_330350
import Mathlib

/-!
Color the pairs of clique indices with a symmetric Latin square. A support
(cliques incident with a shared vertex) may use a color if it contains all its
members' partners of that color. If every member has a distinct partner, the
support can use that color freely: another closed support meeting it in the
same color would share a second index. Thus the remaining problem is a list
coloring on the supports lacking any such perfect matching. Every pair has
a perfect matching. Hall's condition on the remaining palettes suffices.

This develops the support and pair-coloring viewpoint of N. Hindman (1981).
Compare the interval endpoint construction of @zarnab222-dev in the reduction
of Erdős problem 19. Here no linear ordering or interval hypothesis is needed.
The private-vertex extension adapts `Erdos19.EFLConfig.colorable_of_sharedColoring`
from the pinned formal-conjectures sources, allowing isolated vertices.
-/

-- Credit: @Deldor14
namespace OMA.R_mo_330350_R1
open Finset
open scoped Classical

private abbrev Block (k : ℕ) := Finset (Fin k)
private abbrev Frame (k : ℕ) := Fin k → Fin k → Fin k

private def Latin {k : ℕ} (f : Frame k) : Prop :=
  (∀ i j, f i j = f j i) ∧ ∀ i, Function.Injective (f i)

private def Closed {k : ℕ} (f : Frame k) (A : Block k) (c : Fin k) : Prop :=
  ∀ i ∈ A, ∀ j, f i j = c → j ∈ A

private def Paired {k : ℕ} (f : Frame k) (A : Block k) (c : Fin k) : Prop :=
  ∀ i ∈ A, ∃ j ∈ A, j ≠ i ∧ f i j = c

private theorem closed_of_paired {k : ℕ} {f : Frame k} (hf : Latin f)
    {A : Block k} {c : Fin k} (h : Paired f A c) : Closed f A c := by
  intro i hi j hj
  obtain ⟨p,hp,_,he⟩ := h i hi
  rwa [show j = p from hf.2 i (hj.trans he.symm)]

private theorem pair_paired {k : ℕ} {f : Frame k} (hf : Latin f) {A : Block k}
    (h : A.card = 2) : ∃ c, Paired f A c := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h
  refine ⟨f i j, ?_⟩
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨j, by simp, hij.symm, rfl⟩
  · exact ⟨i, by simp, hij, hf.1 _ _⟩

private def Linear {k : ℕ} (F : Finset (Block k)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1

private def ProperOn {k : ℕ} (F : Finset (Block k)) (g : Block k → Fin k) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty → g A ≠ g B

private noncomputable def exceptional {k : ℕ} (F : Finset (Block k)) (f : Frame k) :=
  F.filter fun A => ¬ ∃ c, Paired f A c

private noncomputable def palette {k : ℕ} (f : Frame k) (A : Block k) :=
  univ.filter fun c => Closed f A c

private theorem incompatible {k : ℕ} {A B : Block k} {f : Frame k} {c : Fin k}
    (h : (A ∩ B).card ≤ 1) (meet : (A ∩ B).Nonempty)
    (p : Paired f A c) (q : Closed f B c) : False := by
  obtain ⟨i, hi⟩ := meet
  obtain ⟨j,hj,hne,hc⟩ := p i (mem_inter.mp hi).1
  exact hne (card_le_one.mp h j (mem_inter.mpr ⟨hj,q i (mem_inter.mp hi).2 j hc⟩) i hi)

/-- A list coloring on just the exceptional supports extends over every paired support. -/
theorem extend_closed {k : ℕ} {F : Finset (Block k)} (lin : Linear F)
    {f : Frame k} (hf : Latin f) (g : Block k → Fin k)
    (hg : ProperOn (exceptional F f) g)
    (allowed : ∀ A ∈ exceptional F f, g A ∈ palette f A) :
    ∃ c, ProperOn F c ∧ ∀ A ∈ F, Closed f A (c A) := by
  classical
  let c (A : Block k) := if h : ∃ b, Paired f A b then h.choose else g A
  have p {A : Block k} (h : ∃ b, Paired f A b) : Paired f A (c A) := by
    simpa [c,h] using h.choose_spec
  have q {A : Block k} (hA : A ∈ F) : Closed f A (c A) := by
    by_cases h : ∃ b, Paired f A b
    · exact closed_of_paired hf (p h)
    · have h' := (mem_filter.mp (allowed A (mem_filter.mpr ⟨hA,h⟩))).2
      simpa [c,h] using h'
  refine ⟨c, ?_, fun _ h => q h⟩
  intro A hA B hB hn hm eq
  by_cases a : ∃ b, Paired f A b
  · exact incompatible (lin A hA B hB hn) hm (p a) (eq.symm ▸ q hB)
  by_cases b : ∃ d, Paired f B d
  · exact incompatible (lin B hB A hA hn.symm) (by rwa [inter_comm]) (p b) (eq ▸ q hA)
  exact hg A (mem_filter.mpr ⟨hA,a⟩) B (mem_filter.mpr ⟨hB,b⟩) hn hm (by simpa [c,a,b] using eq)

/-- Hall is required only for exceptional supports, regardless of how many paired
supports use the same color. -/
theorem closed_coloring_of_hall {k : ℕ} (hk : 0 < k) {F : Finset (Block k)} (lin : Linear F)
    {f : Frame k} (hf : Latin f)
    (hall : ∀ T ⊆ exceptional F f, T.card ≤ (T.biUnion (palette f)).card) :
    ∃ c, ProperOn F c ∧ ∀ A ∈ F, Closed f A (c A) := by
  classical
  let E := exceptional F f
  let opts (A : E) := palette f A.val
  have h (U : Finset E) : U.card ≤ (U.biUnion opts).card := by
    let T := U.map (Function.Embedding.subtype (· ∈ E))
    have sub : T ⊆ E := by
      intro A hA
      obtain ⟨x,_,rfl⟩ := mem_map.mp hA
      exact x.property
    have eq : T.biUnion (palette f) = U.biUnion opts := by ext; simp [T,opts]
    simpa [T,eq] using (show U.card ≤ (T.biUnion (palette f)).card by simpa [T] using hall T sub)
  obtain ⟨col,inj,mem⟩ := (all_card_le_biUnion_card_iff_exists_injective opts).mp h
  let g (A : Block k) := if hA : A ∈ E then col ⟨A,hA⟩ else ⟨0,hk⟩
  apply extend_closed lin hf g
  · intro A hA B hB hn _ eq
    exact hn (congrArg Subtype.val (inj (by simpa [g,show A ∈ E from hA,show B ∈ E from hB] using eq)))
  · intro A hA
    simpa [g,show A ∈ E from hA,opts] using mem ⟨A,hA⟩

/-- On a binary vector space, use a nonzero translation preserving each periodic
support. Aperiodic supports, if pairwise disjoint, can all use zero. -/
theorem binary_periods {k d : ℕ} (e : Fin k ≃ (Fin d → ZMod 2))
    {F : Finset (Block k)} (lin : Linear F)
    (disj : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty →
      (∃ t : Fin d → ZMod 2, t ≠ 0 ∧ ∀ i ∈ A, e.symm (e i + t) ∈ A) ∨
      (∃ t : Fin d → ZMod 2, t ≠ 0 ∧ ∀ i ∈ B, e.symm (e i + t) ∈ B)) :
    ∃ c, ProperOn F c := by
  classical
  let f : Frame k := fun i j => e.symm (e j - e i)
  have negself (a : Fin d → ZMod 2) : -a = a := by
    ext x
    have h (z : ZMod 2) : -z = z := by decide +revert
    exact h _
  have hf : Latin f := by
    constructor
    · intro i j
      change e.symm (e j - e i) = e.symm (e i - e j)
      rw [← neg_sub,negself]
    · intro i j l h
      exact e.injective (sub_left_inj.mp (e.symm.injective h))
  have periodic {A : Block k} (t : Fin d → ZMod 2) (hn : t ≠ 0)
      (ht : ∀ i ∈ A, e.symm (e i + t) ∈ A) : Paired f A (e.symm t) := by
    intro i hi
    refine ⟨_,ht i hi,?_,?_⟩
    · intro h
      have he := congrArg e h
      exact hn (by simpa using he)
    · simp [f]
  suffices h : ∃ c, ProperOn F c ∧ ∀ A ∈ F, Closed f A (c A) from
    ⟨h.choose,h.choose_spec.1⟩
  apply extend_closed lin hf (fun _ => e.symm 0)
  · intro A hA B hB hn hm _
    rcases disj A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hn hm with ⟨t,ht,hs⟩ | ⟨t,ht,hs⟩
    · exact (mem_filter.mp hA).2 ⟨_,periodic t ht hs⟩
    · exact (mem_filter.mp hB).2 ⟨_,periodic t ht hs⟩
  · intro A _
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    intro i hi j hj
    have : e j - e i = 0 := e.symm.injective hj
    rwa [e.injective (sub_eq_zero.mp this)]

/-- If the diagonal is injective (as with modular addition at odd orders), Hall's
condition is exact for colorings respecting the chosen partner rule. Two exceptional
supports using the same closed color would contain its same unique diagonal index. -/
theorem hall_iff_closed_coloring {k : ℕ} (hk : 0 < k) {F : Finset (Block k)}
    (lin : Linear F) {f : Frame k} (hf : Latin f) (diag : Function.Injective fun i => f i i) :
    (∀ T ⊆ exceptional F f, T.card ≤ (T.biUnion (palette f)).card) ↔
    ∃ c, ProperOn F c ∧ ∀ A ∈ F, Closed f A (c A) := by
  classical
  refine ⟨closed_coloring_of_hall hk lin hf, ?_⟩
  rintro ⟨c,proper,closed⟩ T sub
  have hole (A : Block k) (hA : A ∈ T) : ∃ i ∈ A, f i i = c A := by
    obtain ⟨mem,no⟩ := mem_filter.mp (sub hA)
    by_contra! h
    apply no
    refine ⟨c A, ?_⟩
    intro i hi
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective (hf.2 i) (c A)
    exact ⟨j,closed A mem i hi j hj,fun eq => h i hi (eq ▸ hj),hj⟩
  have inj : Set.InjOn c (T : Set (Block k)) := by
    intro A hA B hB eq
    by_contra hn
    obtain ⟨i,hi,he⟩ := hole A hA
    obtain ⟨j,hj,hj'⟩ := hole B hB
    have e := diag (he.trans (eq.trans hj'.symm))
    subst j
    exact proper A (mem_filter.mp (sub hA)).1 B (mem_filter.mp (sub hB)).1 hn
      ⟨i,mem_inter.mpr ⟨hi,hj⟩⟩ eq
  rw [← card_image_of_injOn inj]
  apply card_le_card
  intro z hz
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hz
  exact mem_biUnion.mpr ⟨A,hA,mem_filter.mpr ⟨mem_univ _,closed A (mem_filter.mp (sub hA)).1⟩⟩

/-- The round-robin factorization of the complete graph of even order gives a
symmetric Latin square with a constant diagonal. The diagonal color is closed
on every support at once. -/
theorem even_spare {k : ℕ} (hk : 0 < k) (even : Even k) :
    ∃ (f : Frame k) (s : Fin k), Latin f ∧ ∀ (A : Block k), Closed f A s := by
  obtain ⟨m,hm⟩ := even
  cases m with
  | zero => omega
  | succ n =>
    let R := ZMod (2*n+1)
    have odd : Odd (2*n+1) := ⟨n,rfl⟩
    have dbl (x y : R) (h : x+x=y+y) : x=y := by
      apply sub_eq_zero.mp
      apply (ZMod.add_self_eq_zero_iff_eq_zero odd).mp
      linear_combination h
    let op : Option R → Option R → Option R
      | none, none => none
      | some x, none | none, some x => some (x+x)
      | some x, some y => if x=y then none else some (x+y)
    have sym (x y : Option R) : op x y = op y x := by
      cases x with
      | none => cases y <;> rfl
      | some x =>
        cases y with
        | none => rfl
        | some y => by_cases h : x=y <;> simp [op,h,eq_comm,add_comm]
    have inj (i : Option R) : Function.Injective (op i) := by
      intro x y he
      cases i with
      | none =>
        cases x with
        | none => cases y <;> first | rfl | contradiction
        | some x =>
          cases y with
          | none => contradiction
          | some y => exact congrArg some (dbl x y (Option.some.inj he))
      | some i =>
        cases x with
        | none =>
          cases y with
          | none => rfl
          | some y =>
            by_cases h : i=y
            · simp [op,h] at he
            · simp [op,h] at he
        | some x =>
          cases y with
          | none =>
            by_cases h : i=x
            · simp [op,h] at he
            · simp [op,h] at he
              exact (h he.symm).elim
          | some y =>
            by_cases hx : i=x <;> by_cases hy : i=y
            · exact congrArg some (hx.symm.trans hy)
            · simp only [op,if_pos hx,if_neg hy] at he
              cases he
            · simp only [op,if_pos hy,if_neg hx] at he
              cases he
            · exact congrArg some (add_left_cancel (Option.some.inj (by simpa only [op,if_neg hx,if_neg hy] using he)))
    have diag (i : Option R) : op i i = none := by cases i <;> simp [op]
    have size : Fintype.card (Option R) = k := by
      simp only [Fintype.card_option,R,ZMod.card]; omega
    let e := (Fintype.equivFinOfCardEq size).symm
    let f : Frame k := fun i j => e.symm (op (e i) (e j))
    refine ⟨f,e.symm none,⟨fun i j => congrArg e.symm (sym _ _),?_⟩,?_⟩
    · intro i j l he
      exact e.injective (inj _ (e.symm.injective he))
    · intro A i hi j hj
      rwa [e.injective (inj _ ((e.symm.injective hj).trans (diag _).symm))]

/-- At odd order, every symmetric Latin square leaves some large support without a closed color. -/
def H1 : Prop := ∀ (k : ℕ) (F : Finset (Finset (Fin k))), Odd k → (∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ A ∈ F, 2 ≤ A.card) →
  (∀ f : Fin k → Fin k → Fin k, (∀ i j, f i j = f j i) ∧ (∀ i, Function.Injective (f i)) → ∃ A ∈ F, 3 ≤ A.card ∧ ¬ ∃ c, ∀ i ∈ A, ∀ j, f i j = c → j ∈ A) →
  ∃ c : Finset (Fin k) → Fin k, ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

/-- All exceptional supports have options in one frame, but a subfamily of at
least two large exceptional supports has fewer options in total than members. -/
def H2 : Prop := ∀ (k : ℕ) (F : Finset (Finset (Fin k))) (f : Fin k → Fin k → Fin k), 0 < k → (∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ A ∈ F, 2 ≤ A.card) → (∀ i j, f i j = f j i) ∧ (∀ i, Function.Injective (f i)) → (∀ A ∈ F, ∃ c, ∀ i ∈ A, ∀ j, f i j = c → j ∈ A) →
  (∃ T ⊆ F.filter (fun A => ¬ ∃ c, ∀ i ∈ A, ∃ j ∈ A, j ≠ i ∧ f i j = c), 2 ≤ T.card ∧ (∀ A ∈ T, 3 ≤ A.card) ∧
    (T.biUnion (fun A => univ.filter (fun c => ∀ i ∈ A, ∀ j, f i j = c → j ∈ A))).card < T.card) → ∃ c : Finset (Fin k) → Fin k, ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

section

private theorem paint (h₁ : H1) (h₂ : H2) {k : ℕ} (hk : 0 < k) (F : Finset (Block k))
    (lin : Linear F) (sz : ∀ A ∈ F, 2 ≤ A.card) : ∃ c, ProperOn F c := by
  classical
  by_cases h : ∃ f : Frame k, Latin f ∧ ∀ A ∈ F, (palette f A).Nonempty
  · obtain ⟨f,hf,all⟩ := h
    by_cases ok : ∀ T ⊆ exceptional F f, T.card ≤ (T.biUnion (palette f)).card
    · obtain ⟨c,hc,_⟩ := closed_coloring_of_hall hk lin hf ok
      exact ⟨c,hc⟩
    push Not at ok
    obtain ⟨T,sub,bad⟩ := ok
    have pos : 0 < T.card := by omega
    obtain ⟨A,hA⟩ := card_pos.mp pos
    obtain ⟨c,hc⟩ := all A (mem_filter.mp (sub hA)).1
    have nonempty : (T.biUnion (palette f)).Nonempty := ⟨c,mem_biUnion.mpr ⟨A,hA,hc⟩⟩
    have options (A) (hA : A ∈ F) : ∃ c, Closed f A c := by
      obtain ⟨c,m⟩ := all A hA
      exact ⟨c,(mem_filter.mp m).2⟩
    refine h₂ k F f hk lin sz hf options ⟨T,?_,by have := card_pos.mpr nonempty; omega,?_,?_⟩
    · intro A hA
      exact mem_filter.mpr ⟨(mem_filter.mp (sub hA)).1,(mem_filter.mp (sub hA)).2⟩
    · intro B hB
      obtain ⟨mem,no⟩ := mem_filter.mp (sub hB)
      have ge := sz B mem
      by_contra! small
      exact no (pair_paired hf (by omega))
    · have eq : T.biUnion (fun A => univ.filter (fun c => ∀ i ∈ A, ∀ j, f i j = c → j ∈ A)) = T.biUnion (palette f) := by
        apply biUnion_congr rfl
        intro A _
        ext c
        constructor <;> intro m <;> exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
      rw [eq]
      exact bad
  · have odd : Odd k := by
      rcases Nat.even_or_odd k with even | odd
      · obtain ⟨f,s,hf,hs⟩ := even_spare hk even
        exact (h ⟨f,hf,fun A _ => ⟨s,mem_filter.mpr ⟨mem_univ _,hs A⟩⟩⟩).elim
      · exact odd
    apply h₁ k F odd lin sz
    intro f hf
    have bad : ¬ ∀ A ∈ F, (palette f A).Nonempty := fun a => h ⟨f,hf,a⟩
    push Not at bad
    obtain ⟨A,hA,no⟩ := bad
    have eq : palette f A = ∅ := by simpa using no
    have absent : ¬ ∃ c, Closed f A c := by
      rintro ⟨c,hc⟩
      have m : c ∈ palette f A := mem_filter.mpr ⟨mem_univ _,hc⟩
      simp [eq] at m
    refine ⟨A,hA,?_,absent⟩
    have ge := sz A hA
    by_contra! small
    obtain ⟨c,hc⟩ := pair_paired hf (show A.card = 2 by omega)
    have m : c ∈ palette f A := mem_filter.mpr ⟨mem_univ _,closed_of_paired hf hc⟩
    simp [eq] at m

open OMA.S_mo_330350

theorem main : H1 → H2 → type_of% @OMA.S_mo_330350.main := by
  classical
  intro h₁ h₂ k V _ _ C hk sizes intersections
  let S (v : V) : Block k := univ.filter fun i => v ∈ C i
  have inc (i : Fin k) (v : V) : i ∈ S v ↔ v ∈ C i := by simp [S]
  have dual (u v : V) (hne : u ≠ v) : (S u ∩ S v).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra hn
    obtain ⟨hui,hvi⟩ := mem_inter.mp hi
    obtain ⟨huj,hvj⟩ := mem_inter.mp hj
    have bound := card_le_one.mp (intersections i j hn)
    exact hne (bound u (mem_inter.mpr ⟨(inc i u).mp hui,(inc j u).mp huj⟩)
      v (mem_inter.mpr ⟨(inc i v).mp hvi,(inc j v).mp hvj⟩))
  let F := (univ.image S).filter fun A => 2 ≤ A.card
  have lin : Linear F := by
    intro A hA B hB hn
    obtain ⟨u,_,rfl⟩ := mem_image.mp (mem_filter.mp hA).1
    obtain ⟨v,_,rfl⟩ := mem_image.mp (mem_filter.mp hB).1
    exact dual u v (fun eq => hn (congrArg S eq))
  obtain ⟨g,pg⟩ := paint h₁ h₂ hk F lin (fun _ h => (mem_filter.mp h).2)
  let shared (v : V) := 2 ≤ (S v).card
  let c (v : V) := g (S v)
  have proper (i : Fin k) (u v : V) (hu : u ∈ C i) (hv : v ∈ C i)
      (su : shared u) (sv : shared v) (eq : c u = c v) : u = v := by
    by_contra hn
    have unequal : S u ≠ S v := by
      intro he
      have b := dual u v hn
      rw [← he,inter_self] at b
      exact (by omega : ¬ 2 ≤ (S u).card) su
    exact pg _ (mem_filter.mpr ⟨mem_image_of_mem S (mem_univ _),su⟩)
      _ (mem_filter.mpr ⟨mem_image_of_mem S (mem_univ _),sv⟩) unequal
      ⟨i,mem_inter.mpr ⟨(inc _ _).mpr hu,(inc _ _).mpr hv⟩⟩ eq
  let P (i : Fin k) := (C i).filter (fun v => ¬ shared v)
  let U (i : Fin k) := (C i).filter shared
  let free (i : Fin k) := univ \ (U i).image c
  have cap (i : Fin k) : (P i).card ≤ (free i).card := by
    have tot : (U i).card + (P i).card = k := by
      rw [← sizes i]; exact card_filter_add_card_filter_not _
    have used : ((U i).image c).card ≤ (U i).card := card_image_le
    have left : (free i).card = k - ((U i).image c).card := by simp [free,card_sdiff]
    omega
  let e (i : Fin k) : P i ↪ free i := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa using cap i))
  let col (v : V) : Fin k := if s : shared v then c v else
    if h : ∃ i, v ∈ C i then (e h.choose ⟨v,mem_filter.mpr ⟨h.choose_spec,s⟩⟩).val else ⟨0,hk⟩
  have priv (v : V) (hv : ¬ shared v) (i : Fin k) (hi : v ∈ C i) :
      col v = (e i ⟨v,mem_filter.mpr ⟨hi,hv⟩⟩).val := by
    have h : ∃ j, v ∈ C j := ⟨i,hi⟩
    have eq : h.choose = i := by
      by_contra hn
      exact hv (one_lt_card.mpr ⟨h.choose,(inc _ _).mpr h.choose_spec,i,(inc _ _).mpr hi,hn⟩)
    simp only [col,dif_neg hv,dif_pos h]
    have transport (j : Fin k) (hj : j = i) (m : v ∈ P j) :
        (e j ⟨v,m⟩).val = (e i ⟨v,mem_filter.mpr ⟨hi,hv⟩⟩).val := by subst j; rfl
    exact transport _ eq _
  have unused (v : V) (hv : ¬ shared v) (i : Fin k) (hi : v ∈ C i) : col v ∈ free i := by
    rw [priv v hv i hi]; exact Subtype.property _
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro u v adj eq
  obtain ⟨hn,edge⟩ := adj
  obtain ⟨i,hu,hv⟩ : ∃ i, u ∈ C i ∧ v ∈ C i := by
    rcases edge with h | ⟨i,hv,hu⟩
    · exact h
    · exact ⟨i,hu,hv⟩
  by_cases su : shared u <;> by_cases sv : shared v
  · exact hn (proper i u v hu hv su sv (by simpa [col,su,sv] using eq))
  · apply (mem_sdiff.mp (unused v sv i hv)).2
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,su⟩,by simpa only [col,dif_pos su] using eq⟩
  · apply (mem_sdiff.mp (unused u su i hu)).2
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,sv⟩,by simpa only [col,dif_pos sv] using eq.symm⟩
  · rw [priv u su i hu,priv v sv i hv] at eq
    exact hn (congrArg Subtype.val ((e i).injective (Subtype.ext eq)))

end
end OMA.R_mo_330350_R1
