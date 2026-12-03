import OMAStatements.S_opg_monochromatoc_reachability_in_arc_colored_digraphs

/-!
We reduce to essential cover presentations of strict partial orders. A color with a
rank map into at most k levels can be eliminated by applying the k-1 color theorem
inside each level. The one- and two-color cases use the finite kernel argument
of Sands–Sauer–Woodrow (1982). For the remaining tall cover presentations, the
hypotheses distinguish whether the closures contain opposite comparisons.
-/

namespace OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R2

open OMA.S_opg_monochromatoc_reachability_in_arc_colored_digraphs

/-- A family of strict partial orders admits a bounded union of joint antichains
which meets or succeeds every vertex in at least one order. -/
private def strictOrdersBound (k n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (R : Fin k → V → V → Prop),
    (∀ i, Std.Irrefl (R i)) → (∀ i, IsTrans V (R i)) →
    ∃ I : Fin n → Set V,
      (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, ∀ c, ¬ R c x y) ∧
      ∀ x, x ∈ (⋃ i, I i) ∨ ∃ y ∈ (⋃ i, I i), ∃ c, R c x y

/-- Tie-breaking refines each transitive closure to a strict partial order,
preserving comparability between every pair of distinct vertices. -/
private theorem of_strict_orders (h : ∀ k, ∃ n, strictOrdersBound k n) : (∀ k : ℕ, ∃ n : ℕ, ∀ (V : Type) [Fintype V] (G : Digraph V) (col : V → V → Fin k),
    ∃ I : Fin n → Set V, (∀ i, IsStable G (I i)) ∧
      ∀ v : V, v ∈ (⋃ i, I i) ∨
        ∃ s ∈ (⋃ i, I i), ∃ c : Fin k,
          Relation.TransGen (fun x y => G.Adj x y ∧ col x y = c) v s) := by
  classical
  intro k
  obtain ⟨n, hn⟩ := h k
  refine ⟨n, ?_⟩
  intro V iV G col
  let f : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let S (c : Fin k) (a b : V) := Relation.TransGen (fun x y => G.Adj x y ∧ col x y = c) a b
  let R (c : Fin k) (a b : V) := S c a b ∧ (¬ S c b a ∨ f a < f b)
  have irrefl (c : Fin k) : Std.Irrefl (R c) := ⟨fun a h => h.2.elim (fun h' => h' h.1) (fun h' => (lt_irrefl _ h'))⟩
  have trans (c : Fin k) : IsTrans V (R c) := by
    constructor
    intro a b d hab hbd
    refine ⟨hab.1.trans hbd.1, ?_⟩
    by_cases h : S c d a
    · have hba := hbd.1.trans h
      have hdb := h.trans hab.1
      exact Or.inr ((hab.2.resolve_left (fun m => m hba)).trans (hbd.2.resolve_left (fun m => m hdb)))
    · exact Or.inl h
  obtain ⟨I, hI, hDom⟩ := hn V R irrefl trans
  refine ⟨I, ?_, ?_⟩
  · intro i x hx y hy hne hxy
    let c := col x y
    have he : S c x y := Relation.TransGen.single ⟨hxy, rfl⟩
    by_cases hOpp : S c y x
    · have hd : f x ≠ f y := fun hf => hne (f.injective hf)
      rcases lt_or_gt_of_ne hd with hlt | hgt
      · exact hI i x hx y hy c ⟨he, Or.inr hlt⟩
      · exact hI i y hy x hx c ⟨hOpp, Or.inr hgt⟩
    · exact hI i x hx y hy c ⟨he, Or.inl hOpp⟩
  · intro v
    rcases hDom v with hiv | ⟨w, hw, c, hcw⟩
    · exact Or.inl hiv
    · exact Or.inr ⟨w, hw, c, hcw.1⟩

private noncomputable def arcSet {k : ℕ} {V : Type} [Fintype V] (R : Fin k → V → V → Prop) :
    Finset (Fin k × V × V) := by
  classical
  exact Finset.univ.filter (fun (i,x,y) => R i x y)

private theorem mem_arcSet {k : ℕ} {V : Type} [Fintype V] (R : Fin k → V → V → Prop)
    (i : Fin k) (x y : V) : (i,x,y) ∈ arcSet R ↔ R i x y := by
  classical
  simp [arcSet]

private def comparable {k : ℕ} {V : Type} (R : Fin k → V → V → Prop) (x y : V) : Prop :=
  ∃ c, R c x y ∨ R c y x

/-- In a minimal transitive presentation, an immediate comparison is unique
across all colors and neither orientation of it occurs in a different order. -/
private theorem minimal_strict_order_family {k : ℕ} {V : Type} [Fintype V]
    (R : Fin k → V → V → Prop) (hr : ∀ i, Std.Irrefl (R i)) (ht : ∀ i, IsTrans V (R i)) :
    ∃ S : Fin k → V → V → Prop,
      (∀ i, Std.Irrefl (S i)) ∧ (∀ i, IsTrans V (S i)) ∧
      (∀ i x y, S i x y → R i x y) ∧ (∀ x y, comparable S x y ↔ comparable R x y) ∧
      ∀ i x y, S i x y → (¬ ∃ z, S i x z ∧ S i z y) →
        (∀ j, S j x y → j = i) ∧ ∀ j, ¬ S j y x := by
  classical
  let valid (S : Fin k → V → V → Prop) :=
    (∀ i, IsTrans V (S i)) ∧ (∀ i x y, S i x y → R i x y) ∧
      ∀ x y, comparable S x y ↔ comparable R x y
  have hex : ∃ n, ∃ S, valid S ∧ (arcSet S).card = n := ⟨_, R, ⟨ht, fun _ _ _ h => h, fun _ _ => Iff.rfl⟩, rfl⟩
  obtain ⟨S, hs, hcard⟩ := Nat.find_spec hex
  refine ⟨S, fun i => ⟨fun x hx => (hr i).irrefl x (hs.2.1 i x x hx)⟩,
    hs.1, hs.2.1, hs.2.2, ?_⟩
  intro i x y hxy hcov
  have hneq : x ≠ y := by
    rintro rfl
    exact (hr i).irrefl x (hs.2.1 i x x hxy)
  have cannot (j : Fin k) (a b : V) (hab : S j a b)
      (hdup : (a = x ∧ b = y) ∨ (a = y ∧ b = x)) (hne : (j,a,b) ≠ (i,x,y)) : False := by
    let T (c : Fin k) (u v : V) := S c u v ∧ (c,u,v) ≠ (i,x,y)
    have hAB : comparable T x y := by
      rcases hdup with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨j, Or.inl ⟨hab,hne⟩⟩
      · exact ⟨j, Or.inr ⟨hab,hne⟩⟩
    have preserve (u v : V) : comparable S u v ↔ comparable T u v := by
      constructor
      · rintro ⟨c,h | h⟩
        · by_cases he : (c,u,v) = (i,x,y)
          · have e₁ : u = x := congrArg (fun e : Fin k × V × V => e.2.1) he
            have e₂ : v = y := congrArg (fun e : Fin k × V × V => e.2.2) he
            rwa [e₁, e₂]
          · exact ⟨c,Or.inl ⟨h,he⟩⟩
        · by_cases he : (c,v,u) = (i,x,y)
          · have e₁ : v = x := congrArg (fun e : Fin k × V × V => e.2.1) he
            have e₂ : u = y := congrArg (fun e : Fin k × V × V => e.2.2) he
            rw [e₁,e₂]
            obtain ⟨t, ht⟩ := hAB
            exact ⟨t, ht.symm⟩
          · exact ⟨c,Or.inr ⟨h,he⟩⟩
      · rintro ⟨c,h | h⟩
        · exact ⟨c,Or.inl h.1⟩
        · exact ⟨c,Or.inr h.1⟩
    have htrans (c : Fin k) : IsTrans V (T c) := by
      constructor
      intro u v w huv hvw
      refine ⟨(hs.1 c).trans _ _ _ huv.1 hvw.1, ?_⟩
      intro he
      have e₀ : c = i := congrArg Prod.fst he
      have e₁ : u = x := congrArg (fun e : Fin k × V × V => e.2.1) he
      have e₂ : w = y := congrArg (fun e : Fin k × V × V => e.2.2) he
      subst c; subst u; subst w
      exact hcov ⟨v, huv.1, hvw.1⟩
    have hvalid : valid T := ⟨htrans, fun c u v h => hs.2.1 c u v h.1,
      fun u v => (preserve u v).symm.trans (hs.2.2 u v)⟩
    have hlt : (arcSet T).card < (arcSet S).card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · rintro ⟨c,u,v⟩ hm
        exact (mem_arcSet S c u v).mpr ((mem_arcSet T c u v).mp hm).1
      · intro he
        have hm : (i,x,y) ∈ arcSet T := he.symm ▸ (mem_arcSet S i x y).mpr hxy
        exact ((mem_arcSet T i x y).mp hm).2 rfl
    have hmin := Nat.find_min' hex ⟨T,hvalid,rfl⟩
    omega
  refine ⟨?_, ?_⟩
  · intro j hj
    by_contra hne
    exact cannot j x y hj (Or.inl ⟨rfl,rfl⟩) (fun h => hne (congrArg Prod.fst h))
  · intro j hj
    exact cannot j y x hj (Or.inr ⟨rfl,rfl⟩)
      (fun h => hneq (congrArg (fun e : Fin k × V × V => e.2.2) h))



private def cover {V : Type} (R : V → V → Prop) (x y : V) : Prop :=
  R x y ∧ ¬ ∃ z, R x z ∧ R z y

/-- Every comparison of a finite strict partial order is generated by its covers. -/
private theorem cover_transGen {V : Type} [Fintype V] (R : V → V → Prop)
    (hi : Std.Irrefl R) (ht : IsTrans V R) (x y : V) :
    Relation.TransGen (cover R) x y ↔ R x y := by
  classical
  constructor
  · intro h
    induction h with
    | single h => exact h.1
    | tail _ h ih => exact ht.trans _ _ _ ih h.1
  · let between (a b : V) := Finset.univ.filter (fun z => R a z ∧ R z b)
    have missing (a b z : V) (haz : R a z) (hzb : R z b) :
        (between a z).card < (between a b).card ∧ (between z b).card < (between a b).card := by
      have hz : z ∈ between a b := by simp [between, haz, hzb]
      constructor
      · apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro w hw
          have hw' : R a w ∧ R w z := by simpa [between] using hw
          simp [between, hw'.1, ht.trans _ _ _ hw'.2 hzb]
        · intro heq
          have hz' : z ∈ between a z := heq.symm ▸ hz
          simp [between, hi.irrefl z] at hz'
      · apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro w hw
          have hw' : R z w ∧ R w b := by simpa [between] using hw
          simp [between, ht.trans _ _ _ haz hw'.1, hw'.2]
        · intro heq
          have hz' : z ∈ between z b := heq.symm ▸ hz
          simp [between, hi.irrefl z] at hz'
    have main_aux (n : ℕ) : ∀ a b : V, (between a b).card = n →
        R a b → Relation.TransGen (cover R) a b := by
      induction n using Nat.strong_induction_on with
      | h n ihn =>
        intro a b hab h
        by_cases hE : ∃ z, R a z ∧ R z b
        · obtain ⟨z,hL,hR⟩ := hE
          obtain ⟨h₁,h₂⟩ := missing a b z hL hR
          rw [hab] at h₁ h₂
          exact (ihn _ h₁ a z rfl hL).trans (ihn _ h₂ z b rfl hR)
        · exact .single ⟨h,hE⟩
    exact main_aux _ x y rfl

/-- The finite two-order case of Sands–Sauer–Woodrow. The proof maximizes the
blue predecessor set among stable sets whose red successors are absorbed. -/
private theorem two_strict_orders_kernel {V : Type} [Fintype V] (B R : V → V → Prop)
    (bi : Std.Irrefl B) (ri : Std.Irrefl R) (bt : IsTrans V B) (rt : IsTrans V R) :
    ∃ S : Set V,
      (∀ x ∈ S, ∀ y ∈ S, ¬ B x y ∧ ¬ R x y) ∧
      ∀ x, x ∈ S ∨ ∃ y ∈ S, B x y ∨ R x y := by
  classical
  let absorbed (S : Set V) (x : V) := x ∈ S ∨ ∃ y ∈ S, B x y ∨ R x y
  let valid (S : Set V) := (∀ x ∈ S, ∀ y ∈ S, ¬ B x y ∧ ¬ R x y) ∧
    ∀ x ∈ S, ∀ y, R x y → absorbed S y
  let down (S : Set V) : Finset V := Finset.univ.filter (fun x => x ∈ S ∨ ∃ y ∈ S, B x y)
  let good : Finset (Set V) := Finset.univ.filter valid
  have hnon : good.Nonempty := ⟨∅, by simp [good, valid]⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image good (fun U => (down U).card) hnon
  have hvalid : valid S := (Finset.mem_filter.mp hS).2

  refine ⟨S, hvalid.1, ?_⟩
  intro v
  by_contra hv
  let U : Set V := {x | ¬ absorbed S x}
  have wf : WellFounded (fun a b => R b a) := by
    let _ : Std.Irrefl (fun a b => R b a) := ⟨fun a => ri.irrefl a⟩
    let _ : IsTrans V (fun a b => R b a) := ⟨fun a b c hab hbc => rt.trans c b a hbc hab⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨x,hx,hTop⟩ := wf.has_min U ⟨v,hv⟩
  have hxS : x ∉ S := fun hs => hx (Or.inl hs)
  let T : Set V := insert x {s ∈ S | ¬ B s x}
  have keep (s : V) (hs : s ∈ S) : s ∈ T ∨ B s x := by
    by_cases h : B s x
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨hs,h⟩)
  have retain (y : V) (hy : absorbed S y) (forbidden : ∀ s ∈ S, B s x → ¬ R y s) :
      absorbed T y := by
    rcases hy with h | ⟨s,hs,hb | hr⟩
    · rcases keep y h with hy | hb
      · exact Or.inl hy
      · exact Or.inr ⟨x, Or.inl rfl, Or.inl hb⟩
    · rcases keep s hs with h | h
      · exact Or.inr ⟨s,h,Or.inl hb⟩
      · exact Or.inr ⟨x,Or.inl rfl, Or.inl (bt.trans _ _ _ hb h)⟩
    · rcases keep s hs with h | h
      · exact Or.inr ⟨s,h,Or.inr hr⟩
      · exact False.elim (forbidden s hs h hr)

  have hT : valid T := by
    constructor
    · intro a ha b hb
      rcases ha with he₁ | ⟨haS,haB⟩ <;> rcases hb with he₂ | ⟨hbS,hbB⟩
      · subst a; subst b
        exact ⟨bi.irrefl x, ri.irrefl x⟩
      · subst a
        exact ⟨fun h => hx (Or.inr ⟨b,hbS, Or.inl h⟩),
          fun h => hx (Or.inr ⟨b,hbS, Or.inr h⟩)⟩
      · subst b
        exact ⟨haB, fun h => hx (hvalid.2 a haS x h)⟩
      · exact hvalid.1 a haS b hbS
    · intro a ha b hab
      rcases ha with he | ⟨haS,_⟩
      · subst a
        apply retain
        · by_contra hb
          exact hTop b hb hab
        · intro s hs _ hbs
          exact hx (Or.inr ⟨s,hs, Or.inr (rt.trans _ _ _ hab hbs)⟩)
      · apply retain _ (hvalid.2 a haS b hab)
        intro s hs _ hbs
        exact (hvalid.1 a haS s hs).2 (rt.trans _ _ _ hab hbs)

  have downT (u : V) : u ∈ down T ↔ u ∈ T ∨ ∃ y ∈ T, B u y := by simp [down]
  have downS (u : V) : u ∈ down S ↔ u ∈ S ∨ ∃ y ∈ S, B u y := by simp [down]
  have hlt : (down S).card < (down T).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro a ha
      apply (downT a).mpr
      rcases (downS a).mp ha with h | ⟨s,hs,hb⟩
      · rcases keep a h with ha | hx
        · exact Or.inl ha
        · exact Or.inr ⟨x,Or.inl rfl,hx⟩
      · rcases keep s hs with h | h
        · exact Or.inr ⟨s,h,hb⟩
        · exact Or.inr ⟨x,Or.inl rfl,bt.trans _ _ _ hb h⟩
    · intro he
      have h : x ∈ down S := he.symm ▸ (downT x).mpr (Or.inl (Or.inl rfl))
      rcases (downS x).mp h with h | ⟨s,hs,hb⟩
      · exact hxS h
      · exact hx (Or.inr ⟨s,hs,Or.inl hb⟩)
  exact (not_lt_of_ge (hmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT⟩))) hlt



private theorem bounded_rank_order {k n r : ℕ} (H : strictOrdersBound k n)
    {V : Type} [Fintype V] (R : Fin (k+1) → V → V → Prop)
    (hirr : ∀ i, Std.Irrefl (R i)) (htr : ∀ i, IsTrans V (R i))
    (c : Fin (k+1)) (rank : V → Fin r)
    (hRank : ∀ x y, R c x y → rank x < rank y) :
    ∃ I : Fin (r*n) → Set V,
      (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, ∀ t, ¬ R t x y) ∧
      ∀ x, x ∈ (⋃ i, I i) ∨ ∃ y ∈ (⋃ i, I i), ∃ j, R j x y := by
  classical
  let V' (s : Fin r) := {v : V // rank v = s}
  let R' (s : Fin r) (j : Fin k) (x y : V' s) := R (c.succAbove j) x.val y.val
  have hf (s : Fin r) : ∃ J : Fin n → Set (V' s),
      (∀ i, ∀ x ∈ J i, ∀ y ∈ J i, ∀ j, ¬ R' s j x y) ∧
      ∀ x, x ∈ (⋃ i, J i) ∨ ∃ y ∈ (⋃ i, J i), ∃ j, R' s j x y := by
    let _ : Fintype (V' s) := Fintype.ofFinite _
    exact H (V' s) (R' s) (fun j => ⟨fun x => (hirr (c.succAbove j)).irrefl x.val⟩)
      (fun j => ⟨fun x y z => (htr (c.succAbove j)).trans x.val y.val z.val⟩)
  choose J hs hd using hf
  let idx : Fin r × Fin n ≃ Fin (r*n) := finProdFinEquiv
  let I (u : Fin (r*n)) : Set V :=
    Subtype.val '' J (idx.symm u).1 (idx.symm u).2
  refine ⟨I, ?_, ?_⟩
  · intro i x hx y hy t hxy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    by_cases he : t = c
    · subst t
      exact lt_irrefl (idx.symm i).1 (by simpa [a.property,b.property] using hRank a.val b.val hxy)
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq he
      exact hs (idx.symm i).1 (idx.symm i).2 a ha b hb j hxy
  · intro x
    let a : V' (rank x) := ⟨x,rfl⟩
    have transfer (b : V' (rank x)) (hb : b ∈ ⋃ j, J (rank x) j) : b.val ∈ ⋃ i, I i := by
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hb
      apply Set.mem_iUnion.mpr
      refine ⟨idx (rank x,j), ?_⟩
      unfold I
      rw [idx.symm_apply_apply]
      exact ⟨b,hj,rfl⟩
    obtain ha | ⟨b,hb,j,h⟩ := hd (rank x) a
    · exact Or.inl (transfer a ha)
    · exact Or.inr ⟨b.val, transfer b hb, c.succAbove j, h⟩

private theorem extend_palette {V : Type} {k n N : ℕ} {R : Fin k → V → V → Prop}
    (le : n ≤ N)
    (hr : ∃ I : Fin n → Set V,
      (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, ∀ c, ¬ R c x y) ∧
      ∀ x, x ∈ (⋃ i, I i) ∨ ∃ y ∈ (⋃ i, I i), ∃ j, R j x y) :
    ∃ I : Fin N → Set V,
      (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, ∀ c, ¬ R c x y) ∧
      ∀ x, x ∈ (⋃ i, I i) ∨ ∃ y ∈ (⋃ i, I i), ∃ j, R j x y := by
  classical
  obtain ⟨I,hs,hd⟩ := hr
  let J (j : Fin N) : Set V := if hj : j.val < n then I ⟨j.val,hj⟩ else ∅
  refine ⟨J, ?_, ?_⟩
  · intro i x hx y hy c
    by_cases hi : i.val < n
    · exact hs ⟨i.val,hi⟩ x (by simpa [J,hi] using hx) y (by simpa [J,hi] using hy) c
    · simp [J,hi] at hx
  · intro x
    have sub : (⋃ i, I i) ⊆ (⋃ j, J j) := by
      intro y hy
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
      refine Set.mem_iUnion.mpr ⟨Fin.castLE le i, ?_⟩
      simpa [J,i.isLt] using hi
    obtain hm | ⟨y,hy,c,h⟩ := hd x
    · exact Or.inl (sub hm)
    · exact Or.inr ⟨y,sub hy,c,h⟩

private theorem strict_small (k : ℕ) (h : k ≤ 2) : strictOrdersBound k 1 := by
  intro V iV R hi ht
  let bound (c : Fin 2) (x y : V) : Prop := ∃ j : Fin k, Fin.castLE h j = c ∧ R j x y
  have BI (c : Fin 2) : Std.Irrefl (bound c) :=
    ⟨fun x ⟨j,_,hx⟩ => (hi j).irrefl x hx⟩
  have BT (c : Fin 2) : IsTrans V (bound c) := by
    constructor
    intro x y z ⟨i,he,hy⟩ ⟨j,he',hz⟩
    have heq : i = j := Fin.castLE_injective _ (he.trans he'.symm)
    subst j
    exact ⟨i,he,(ht i).trans _ _ _ hy hz⟩
  obtain ⟨S,hs,hd⟩ := two_strict_orders_kernel (bound 0) (bound 1) (BI 0) (BI 1) (BT 0) (BT 1)
  refine ⟨fun _ => S, ?_, ?_⟩
  · intro _ x hx y hy c hc
    have he : Fin.castLE h c = 0 ∨ Fin.castLE h c = 1 := by
      have auxiliary : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
      exact auxiliary _
    rcases he with he | he
    · exact (hs x hx y hy).1 ⟨c,he,hc⟩
    · exact (hs x hx y hy).2 ⟨c,he,hc⟩
  · intro x
    obtain hx | ⟨y,hy,⟨c,_,h⟩ | ⟨c,_,h⟩⟩ := hd x
    · exact Or.inl (Set.mem_iUnion.mpr ⟨0,hx⟩)
    · exact Or.inr ⟨y,Set.mem_iUnion.mpr ⟨0,hy⟩,c,h⟩
    · exact Or.inr ⟨y,Set.mem_iUnion.mpr ⟨0,hy⟩,c,h⟩



private def isEssential {k : ℕ} {V : Type} (A : Fin k → V → V → Prop) : Prop :=
  (∀ i, Std.Irrefl (Relation.TransGen (A i))) ∧
  ∀ i x y, A i x y →
    (∀ j, Relation.TransGen (A j) x y → j = i) ∧
    (∀ j, ¬ Relation.TransGen (A j) y x) ∧
    (¬ ∃ z, Relation.TransGen (A i) x z ∧ Relation.TransGen (A i) z y)

private def allTall {k : ℕ} {V : Type} (A : Fin k → V → V → Prop) : Prop :=
  ∀ c, ¬ ∃ rank : V → Fin k, ∀ x y, Relation.TransGen (A c) x y → rank x < rank y

private def hasOpposite {k : ℕ} {V : Type} (A : Fin k → V → V → Prop) : Prop :=
  ∃ c d x y, Relation.TransGen (A c) x y ∧ Relation.TransGen (A d) y x

private def absorbedIn {k n : ℕ} {V : Type} (A : Fin k → V → V → Prop) : Prop :=
  ∃ I : Fin n → Set V,
    (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, ∀ c, ¬ Relation.TransGen (A c) x y) ∧
    ∀ x, x ∈ (⋃ i, I i) ∨ ∃ y ∈ (⋃ i, I i), ∃ c, Relation.TransGen (A c) x y

/-- At least three colors, all of height greater than the number of colors, and
each arc a unique cover. The transitive closures have no opposite comparisons. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ n : ℕ, ∀ (V : Type) [Fintype V] (A : Fin k → V → V → Prop),
    isEssential A → allTall A → ¬ hasOpposite A → absorbedIn (n := n) A

/-- The same essential cover presentation with each order tall. Some pair has
opposite comparisons in the transitive closures of two colors. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ n : ℕ, ∀ (V : Type) [Fintype V] (A : Fin k → V → V → Prop),
    isEssential A → allTall A → hasOpposite A → absorbedIn (n := n) A

theorem from_core_hypotheses (h1 : H1) (h2 : H2) : ∀ k, ∃ n, strictOrdersBound k n := by
  classical
  intro k
  induction k with
  | zero => exact ⟨1, strict_small 0 (by decide)⟩
  | succ k ih =>
    by_cases hsmall : k+1 ≤ 2
    · exact ⟨1, strict_small (k+1) hsmall⟩
    have hlarge : 3 ≤ k+1 := by omega
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n₁,h₁⟩ := h1 (k+1) hlarge
    obtain ⟨n₂,h₂⟩ := h2 (k+1) hlarge
    let n := (k+1)*m + n₁ + n₂
    refine ⟨n, ?_⟩
    intro V iV R hr ht
    obtain ⟨S, hsI, hsT, hsR, hsComp, hsMin⟩ := minimal_strict_order_family R hr ht
    have hs : ∃ I : Fin n → Set V,
          (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, ∀ c, ¬ S c x y) ∧
          ∀ x, x ∈ (⋃ i, I i) ∨ ∃ y ∈ (⋃ i, I i), ∃ c, S c x y := by
      by_cases short : ∃ c, ∃ rank : V → Fin (k+1), ∀ x y, S c x y → rank x < rank y
      · obtain ⟨c, rank, hRank⟩ := short
        exact extend_palette (by dsimp [n]; omega)
          (bounded_rank_order hm S hsI hsT c rank hRank)
      · let A (c : Fin (k+1)) := cover (S c)
        have eqv (c : Fin (k+1)) (x y : V) :
            Relation.TransGen (A c) x y ↔ S c x y := cover_transGen (S c) (hsI c) (hsT c) x y
        have ess : isEssential A := by
          refine ⟨fun i => ⟨fun x h => (hsI i).irrefl x ((eqv i x x).mp h)⟩, ?_⟩
          intro i x y h
          simpa only [eqv] using ⟨(hsMin i x y h.1 h.2).1, (hsMin i x y h.1 h.2).2, h.2⟩
        have tall : allTall A := by
          intro c h
          exact short ⟨c, by simpa only [eqv] using h⟩
        by_cases opposite : hasOpposite A
        · have ho := h₂ V A ess tall opposite
          have hu : ∃ I : Fin n₂ → Set V,
              (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, ∀ c, ¬ S c x y) ∧
              ∀ x, x ∈ (⋃ i, I i) ∨ ∃ y ∈ (⋃ i, I i), ∃ c, S c x y := by
            simpa only [absorbedIn, eqv] using ho
          exact extend_palette (by dsimp [n]; omega) hu
        · have ho := h₁ V A ess tall opposite
          have hu : ∃ I : Fin n₁ → Set V,
              (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, ∀ c, ¬ S c x y) ∧
              ∀ x, x ∈ (⋃ i, I i) ∨ ∃ y ∈ (⋃ i, I i), ∃ c, S c x y := by
            simpa only [absorbedIn, eqv] using ho
          exact extend_palette (by dsimp [n]; omega) hu
    obtain ⟨I,hI,hd⟩ := hs
    refine ⟨I, ?_, ?_⟩
    · intro i x hx y hy c hxy
      obtain ⟨j,h | h⟩ := (hsComp x y).mpr ⟨c,Or.inl hxy⟩
      · exact hI i x hx y hy j h
      · exact hI i y hy x hx j h
    · intro x
      obtain hx | ⟨y,hy,c,hxy⟩ := hd x
      · exact Or.inl hx
      · exact Or.inr ⟨y,hy,c,hsR c x y hxy⟩

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_monochromatoc_reachability_in_arc_colored_digraphs.main := by
  intro h1 h2
  exact of_strict_orders (from_core_hypotheses h1 h2)

end OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R2
