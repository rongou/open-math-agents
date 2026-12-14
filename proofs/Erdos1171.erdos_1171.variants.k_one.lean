import FormalConjectures.ErdosProblems.«1171»

/-!
# The Erdős–Hajnal relation on the ordinal square

Same argument as the incumbent proof, reused step by step: view the ordinal square as a
lexicographic grid; in a triangle-free graph each neighborhood is independent, so a
neighborhood meeting infinitely many rows in uncountable sets yields the pattern
(many_rows). Otherwise thin each row so all but finitely many target rows occur countably
often (thin: maximize a common finite subset via Nat.findGreatest), choose countably many
rows avoiding each other's exceptions (free_rows), remove the remaining exceptions and run
the transfinite choice (pick) along the lex order (lex_initial, sparse, rectangle).
square_rel and the final reduction are the incumbent's. All lemmas and ideas come from the
incumbent. Changes: the two order embeddings (incumbent emb_big, emb_inf) are merged into
one lemma emb taking a cardinal bound; count_slice and the helper facts
(memF, p0, th) are inlined; redundant private modifiers, universe annotations, namespace
prefixes and classical calls are dropped; a few tactic blocks are compressed.
-/

open Set Ordinal Cardinal
universe u
namespace EH1171

abbrev W := (ω₁ : Ordinal.{u}).ToType
abbrev V := (ω : Ordinal.{u}).ToType

theorem w_big : ¬ (univ : Set W).Countable := by
  rw [← le_aleph0_iff_set_countable, Cardinal.mk_univ, Cardinal.mk_toType, card_omega]
  exact not_le.mpr aleph0_lt_aleph_one

theorem w_iic (x : W) : (Iic x).Countable := by
  have h : (Iio x).Countable := by
    apply le_aleph0_iff_set_countable.mp
    apply lt_aleph_one_iff.mp
    simpa [W] using mk_Iio_lt x (by simp [W])
  simpa only [Iio_insert] using h.insert x

instance v_count : Countable V := by
  apply mk_le_aleph0_iff.mp
  simp [V]

theorem thin {α β : Type*} (X : Set α) (hX : ¬X.Countable) (F : α → Finset β) :
    ∃ (Y : Set α) (r : Finset β), Y ⊆ X ∧ ¬Y.Countable ∧
      ∀ b ∉ r, {x ∈ Y | b ∈ F x}.Countable := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, ¬ {x ∈ X | (F x).card = n}.Countable := by
    by_contra! h
    apply hX; apply (countable_iUnion h).mono; exact fun a ha => mem_iUnion.2 ⟨_, ha, rfl⟩
  let U := {x ∈ X | (F x).card = n}
  let P (k : ℕ) := ∃ r : Finset β, r.card = k ∧ ¬ {x ∈ U | r ⊆ F x}.Countable
  obtain ⟨r, hr, hY⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le n) ⟨∅, rfl, by simpa [U] using hn⟩
  refine ⟨_, r, fun x hx => hx.1.1, hY, ?_⟩
  intro b hb
  by_contra H
  let T := {x ∈ U | insert b r ⊆ F x}
  have ht : ¬T.Countable := fun h => H (h.mono fun x hx =>
    (show x ∈ T from ⟨hx.1.1, Finset.insert_subset_iff.2 ⟨hx.2, hx.1.2⟩⟩))
  obtain ⟨x, hx⟩ : T.Nonempty := nonempty_iff_ne_empty.2 fun h => ht (h ▸ countable_empty)
  have hle := (Finset.card_le_card hx.2).trans_eq hx.1.2
  have hmax := Nat.le_findGreatest (P := P) hle ⟨_, rfl, ht⟩
  rw [Finset.card_insert_of_notMem hb, hr] at hmax
  omega

theorem pick {D : Type*} [LinearOrder D] [WellFoundedLT D]
    (hc : ∀ d : D, (Iio d).Countable) {α : Type*}
    (X : D → Set α) (hX : ∀ d, ¬(X d).Countable)
    (B : D → α → D → Set α) (hB : ∀ i a, a ∈ X i → ∀ j, (B i a j).Countable) :
    ∃ f : D → α, (∀ i, f i ∈ X i) ∧ ∀ i j, i < j → f j ∉ B i (f i) j := by
  have step (j : D) (g : ∀ i, i < j → X i) :
      ∃ x : X j, ∀ i (h : i < j), x.val ∉ B i (g i h).val j := by
    let T := ⋃ i : Iio j, B i.val (g i.val i.property).val j
    have : Countable (Iio j) := hc j
    have hT : T.Countable := countable_iUnion fun i => hB _ _ (g _ i.property).property _
    obtain ⟨x, hx, hn⟩ := Set.not_subset.mp fun h => hX j (hT.mono h)
    exact ⟨⟨x,hx⟩, fun i hi hm => hn (mem_iUnion.mpr ⟨⟨i,hi⟩,hm⟩)⟩
  let f : (j : D) → X j := wellFounded_lt.fix fun j g => (step j g).choose
  refine ⟨fun j => (f j).val, fun j => (f j).property, ?_⟩
  intro i j hij
  have heq : f j = (step j (fun i _ => f i)).choose := WellFounded.fix_eq _ _ _
  change (f j).val ∉ B i (f i).val j
  exact heq ▸ (step j (fun i _ => f i)).choose_spec i hij

theorem emb {α : Type u} [LinearOrder α] [WellFoundedLT α] {X : Set W.{u}} {c}
    (hα : typeLT α = ord c) (h : c ≤ #X) : ∃ f : α → W, StrictMono f ∧ ∀ x, f x ∈ X := by
  obtain ⟨e⟩ := type_le_iff'.mp (hα.trans_le (Cardinal.ord_le.mpr (by rwa [card_type])) : typeLT α ≤ typeLT X)
  exact ⟨fun x => (e x).val, fun _ _ h => e.map_rel_iff.mpr h, fun x => (e x).property⟩


theorem free_rows (R : W → Finset W) :
    ∃ f : V.{u} → W, StrictMono f ∧ ∀ i j, i ≠ j → f j ∉ R (f i) := by
  obtain ⟨Y, r, _, hY, hrare⟩ := thin univ w_big R
  let U := Y \ (↑r : Set W)
  have hU : ¬U.Countable := fun h => hY (h.of_sdiff r.finite_toSet.countable)
  let B (a : W) := Iic a ∪ (↑(R a) : Set W) ∪ {x ∈ Y | a ∈ R x}
  have hB (a : W) (ha : a ∈ U) : (B a).Countable :=
    ((w_iic a).union (R a).finite_toSet.countable).union (hrare a ha.2)
  obtain ⟨f,hf,h⟩ := pick (D := V.{u}) (fun _ => to_countable _)
    (fun _ => U) (fun _ => hU) (fun _ a _ => B a) (fun _ a ha _ => hB a ha)
  refine ⟨f, fun i j hij => lt_of_not_ge (fun hle => h i j hij (Or.inl (Or.inl hle))), fun i j hij hm => ?_⟩
  rcases lt_or_gt_of_ne hij with hl|hl
  · exact h i j hl (Or.inl (Or.inr hm))
  · exact h j i hl (Or.inr ⟨(hf i).1, hm⟩)

abbrev Edge := W.{u} → W.{u} → W.{u} → W.{u} → Prop

def Pattern (E : Edge.{u}) : Prop :=
  ∃ (f : V.{u} → W) (c : V → W.{u} → W), StrictMono f ∧
    (∀ i, StrictMono (c i)) ∧ ∀ i a j b, ¬E (f i) (c i a) (f j) (c j b)

theorem many_rows (E : Edge.{u})
    (hn : ∀ i a j b k c, E i a j b → E i a k c → ¬ E j b k c)
    (X : W → Set W) (i a : W)
    (hinf : {j | ¬{b ∈ X j | E i a j b}.Countable}.Infinite) : Pattern E := by
  obtain ⟨f, hf, hmem⟩ := emb ((type_toType _).trans ord_aleph0.symm) (@aleph0_le_mk _ hinf.to_subtype)
  choose c hc hm using fun j => emb (X := {b ∈ X (f j) | E i a (f j) b})
    ((type_toType _).trans (ord_aleph 1).symm)
    (by simpa only [mem_setOf_eq, aleph_one_le_iff, lt_iff_not_ge, le_aleph0_iff_set_countable] using hmem j)
  exact ⟨f,c,hf,hc,fun j b k d => hn _ _ _ _ _ _ (hm j b).2 (hm k d).2⟩

theorem lex_initial (d : W ×ₗ V) : (Iio d).Countable := by
  have h := ((w_iic (ofLex d).1).prod (countable_univ (α := V))).image toLex
  refine h.mono ?_
  intro e he
  exact ⟨ofLex e, ⟨(Prod.Lex.lt_iff.mp he).elim le_of_lt (fun h => h.1.le), trivial⟩, rfl⟩

theorem sparse (E : Edge.{u}) (hsym : ∀ i a j b, E i a j b → E j b i a)
    (hloop : ∀ i a, ¬E i a i a)
    (f : V.{u} → W) (hf : StrictMono f) (X : V → Set W)
    (hX : ∀ i, ¬(X i).Countable)
    (hs : ∀ i a, a ∈ X i → ∀ j, {b ∈ X j | E (f i) a (f j) b}.Countable) :
    Pattern E := by
  let row (d : W.{u} ×ₗ V.{u}) := (ofLex d).2
  let B (d : W.{u} ×ₗ V.{u}) (a : W) (e : W.{u} ×ₗ V.{u}) :=
    Iic a ∪ {b ∈ X (row e) | E (f (row d)) a (f (row e)) b}
  obtain ⟨c, hc, hb⟩ := pick lex_initial (fun d => X (row d)) (fun d => hX _)
    B (fun d a ha e => (w_iic a).union (hs _ _ ha _))
  refine ⟨f, fun i a => c (toLex (a,i)), hf, ?_, ?_⟩
  · intro i a b hab
    exact lt_of_not_ge fun hn => hb _ _ (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hab)) (Or.inl hn)
  · intro i a j b he
    let d := toLex (a,i)
    let e := toLex (b,j)
    rcases lt_trichotomy d e with h|h|h
    · exact hb d e h (Or.inr ⟨hc e, he⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (toLex_inj.1 h)
      exact hloop _ _ he
    · exact hb e d h (Or.inr ⟨hc d, hsym _ _ _ _ he⟩)

theorem rectangle (E : Edge.{u})
    (hsym : ∀ i a j b, E i a j b → E j b i a) (hloop : ∀ i a, ¬E i a i a)
    (hn : ∀ i a j b k c, E i a j b → E i a k c → ¬ E j b k c) :
    Pattern E := by
  by_contra h
  have row (i : W) : ∃ X : Set W, ¬X.Countable ∧
      ∀ a ∈ X, {b ∈ X | E i a i b}.Countable := by
    by_cases hex : ∃ t, ¬ {b | E i t i b}.Countable
    · obtain ⟨t,ht⟩ := hex; exact ⟨_, ht, fun a ha => countable_empty.mono fun b hb => hn i t i a i b ha hb.1 hb.2⟩
    · push Not at hex
      exact ⟨univ, w_big, fun a _ => (hex a).mono (fun _ h => h.2)⟩
  choose X hX hrow using row
  let D (i a : W) := {j | ¬ {b ∈ X j | E i a j b}.Countable}
  have hD (i a : W) : (D i a).Finite :=
    by_contra fun hi => h (many_rows E hn X i a hi)
  let F (i a : W) := (hD i a).toFinset
  choose Y r hYX hY hr using fun i => thin (X i) (hX i) (F i)
  obtain ⟨f, hf, hfree⟩ := free_rows r
  let T (i j : V.{u}) := if i = j then ∅
    else {a ∈ Y (f i) | f j ∈ F (f i) a}
  have ht (i j : V) : (T i j).Countable := by
    by_cases he : i = j
    · simp [T,he]
    · simpa [T,he] using hr (f i) (f j) (hfree i j he)
  let U (i : V) := Y (f i) \ ⋃ j, T i j
  apply h (sparse E hsym hloop f hf U (fun i h => hY _ (h.of_sdiff (countable_iUnion (ht i)))) ?_)
  intro i a ha j
  have hsub (j : V) : U j ⊆ X (f j) := fun b hb => hYX _ hb.1
  have hcnt : {b ∈ X (f j) | E (f i) a (f j) b}.Countable := by
    by_cases he : i = j
    · subst j; exact hrow _ _ (hsub _ ha)
    · by_contra H
      exact ha.2 (mem_iUnion.mpr ⟨j, by simpa [T,he,F] using And.intro ha.1 ((hD (f i) a).mem_toFinset.mpr H)⟩)
  apply hcnt.mono; exact fun b hb => ⟨hsub _ hb.1, hb.2⟩

theorem blue_triangle {A : Type u} {G : SimpleGraph A} {x y z : A}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    ∃ S : Set A, G.IsClique S ∧ #S = 3 := by
  classical
  refine ⟨↑({x, y, z} : Finset A), ?_, by simp [hxy.ne, hxz.ne, hyz.ne]⟩
  simp [SimpleGraph.isClique_insert, hxy, hxz, hyz]

theorem square_rel : OrdinalCardinalRamsey.{u} (ω₁ ^ 2) (ω₁ * ω) 3 := by
  intro red blue hcomp
  by_cases hex : ∃ s, blue.IsClique s ∧ #s = 3
  · exact Or.inr hex
  left
  let A := (ω₁ ^ 2 : Ordinal.{u}).ToType
  have htype : typeLT (W.{u} ×ₗ W.{u}) = typeLT A := by
    change type (Prod.Lex (α := W.{u}) (β := W.{u}) (· < ·) (· < ·)) = _
    rw [type_prod_lex, type_toType, type_toType]
    simp [pow_two]
  obtain ⟨e⟩ := Ordinal.type_eq.mp htype
  let loc (i a : W) : A := e (toLex (i,a))
  let E : Edge := fun i a j b => blue.Adj (loc i a) (loc j b)
  have hn : ∀ i a j b k c, E i a j b → E i a k c → ¬E j b k c :=
    fun _ _ _ _ _ _ hx hy hz => hex (blue_triangle hx hy hz)
  obtain ⟨f, c, hf, hc, hnone⟩ := rectangle E (fun _ _ _ _ h => h.symm)
    (fun _ _ he => he.ne rfl) hn
  let g (x : V ×ₗ W) : A := loc (f (ofLex x).1) (c (ofLex x).1 (ofLex x).2)
  have hg : StrictMono g := by
    intro x y h
    apply e.map_rel_iff.mpr
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases Prod.Lex.lt_iff.mp h with h|⟨he,h⟩
    · exact .inl (hf h)
    · exact .inr ⟨congrArg f he, he ▸ hc _ h⟩
  refine ⟨Set.range g, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hne
    have hab : (red ⊔ blue).Adj (g x) (g y) := by rw [hcomp.sup_eq_top]; exact hne
    exact hab.resolve_right (hnone _ _ _ _)
  · have ht := (hg.orderIso g).toRelIsoLT.ordinalType_congr
    calc
      _ = typeLT (V.{u} ×ₗ W.{u}) := ht.symm
      _ = ω₁ * ω := by
        change type (Prod.Lex (α := V.{u}) (β := W.{u}) (· < ·) (· < ·)) = _
        rw [type_prod_lex, type_toType, type_toType]

end EH1171

theorem OMA.solution : type_of% @Erdos1171.erdos_1171.variants.k_one :=
  (ordinalMultiColorRamsey_one_iff_ordinalCardinalRamsey ..).mpr EH1171.square_rel
