import OMAStatements.S_mo_19486

open scoped Polynomial
open OMA.S_mo_19486

namespace OMA.P_mo_19486

/-! ### Part 1: Line graph of `K_{n,m}` is isomorphic to `rookGraph n m` -/

private lemma rookGraph_adj_iff (n m : ℕ) (p q : Fin n × Fin m) :
    (rookGraph n m).Adj p q ↔ (p.1 ≠ q.1 ∧ p.2 = q.2) ∨ (p.2 ≠ q.2 ∧ p.1 = q.1) := by
  simp [rookGraph, SimpleGraph.boxProd_adj]

private noncomputable def rookToLineGraph (n m : ℕ) :
    rookGraph n m ≃g (completeBipartiteGraph (Fin n) (Fin m)).lineGraph := by
  let K := completeBipartiteGraph (Fin n) (Fin m)
  let f : Fin n × Fin m → K.edgeSet :=
    fun p => ⟨s(Sum.inl p.1, Sum.inr p.2), by simp [K, completeBipartiteGraph]⟩
  have hf_inj : Function.Injective f := by
    intro p q h
    have h' : s((Sum.inl p.1 : Fin n ⊕ Fin m), Sum.inr p.2) = s(Sum.inl q.1, Sum.inr q.2) :=
      congrArg Subtype.val h
    rw [Sym2.eq_iff] at h'
    rcases h' with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact nomatch h1
  have hf_surj : Function.Surjective f := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : K.Adj u v := he
      rcases u with i | j <;> rcases v with i' | j'
      · simp [K, completeBipartiteGraph] at huv
      · exact ⟨(i, j'), rfl⟩
      · refine ⟨(i', j), ?_⟩
        apply Subtype.ext
        exact Sym2.eq_swap
      · simp [K, completeBipartiteGraph] at huv
  refine
    { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
      map_rel_iff' := ?_ }
  intro p q
  change K.lineGraph.Adj (f p) (f q) ↔ (rookGraph n m).Adj p q
  rw [SimpleGraph.lineGraph_adj_iff_exists, rookGraph_adj_iff]
  have hne : f p ≠ f q ↔ p ≠ q := hf_inj.ne_iff
  rw [hne]
  constructor
  · rintro ⟨hpq, v, hv1, hv2⟩
    simp only [f, Sym2.mem_iff] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h2 | h2
    · have h1 : p.1 = q.1 := Sum.inl.inj h2
      refine Or.inr ⟨?_, h1⟩
      intro h2'
      exact hpq (Prod.ext h1 h2')
    · exact nomatch h2
    · exact nomatch h2
    · have h2' : p.2 = q.2 := Sum.inr.inj h2
      refine Or.inl ⟨?_, h2'⟩
      intro h1
      exact hpq (Prod.ext h1 h2')
  · rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
    · refine ⟨fun h => h1 (congrArg Prod.fst h), Sum.inr p.2, ?_, ?_⟩
      · simp [f]
      · simp [f, h2]
    · refine ⟨fun h => h2 (congrArg Prod.snd h), Sum.inl p.1, ?_, ?_⟩
      · simp [f]
      · simp [f, h1]

private lemma lineGraph_completeBipartite_iso_rook (n m : ℕ) :
    Nonempty ((completeBipartiteGraph (Fin n) (Fin m)).lineGraph ≃g rookGraph n m) :=
  ⟨(rookToLineGraph n m).symm⟩

/-! ### Part 2: Proper `n`-colorings of `rookGraph n n` and Latin squares -/

private def coloringEquivLatinSquare (n : ℕ) :
    ((rookGraph n n).Coloring (Fin n)) ≃ {L : Fin n → Fin n → Fin n // IsLatinSquare n L} where
  toFun c :=
    ⟨fun i j => c (i, j),
      ⟨fun i j₁ j₂ h => by
        by_contra hne
        exact c.valid ((rookGraph_adj_iff n n (i, j₁) (i, j₂)).mpr (Or.inr ⟨hne, rfl⟩)) h,
       fun j i₁ i₂ h => by
        by_contra hne
        exact c.valid ((rookGraph_adj_iff n n (i₁, j) (i₂, j)).mpr (Or.inl ⟨hne, rfl⟩)) h⟩⟩
  invFun L :=
    SimpleGraph.Coloring.mk (fun p => L.1 p.1 p.2) (by
      intro p q hpq hEq
      rw [rookGraph_adj_iff] at hpq
      rcases hpq with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · rw [h2] at hEq
        exact h1 (L.2.2 q.2 hEq)
      · rw [h1] at hEq
        exact h2 (L.2.1 q.1 hEq))
  left_inv c := by
    ext ⟨i, j⟩
    rfl
  right_inv L := by
    ext i j
    rfl

private lemma numColorings_rook_eq_latinSquares (n : ℕ) :
    numColorings (rookGraph n n) n =
      Nat.card {L : Fin n → Fin n → Fin n // IsLatinSquare n L} :=
  Nat.card_congr (coloringEquivLatinSquare n)

/-! ### Part 3: Whitney's chromatic polynomial for finite simple graphs -/

section Whitney

variable {V : Type*} [Fintype V] [DecidableEq V]

private def spanGraph (S : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (S : Set (Sym2 V))

private noncomputable def compCount (S : Finset (Sym2 V)) : ℕ :=
  Nat.card (spanGraph S).ConnectedComponent

private noncomputable def chromaticPoly (G : SimpleGraph V) [DecidableRel G.Adj] : ℤ[X] :=
  ∑ S ∈ G.edgeFinset.powerset, Polynomial.C ((-1 : ℤ) ^ S.card) * Polynomial.X ^ compCount S

private def IsMono {k : ℕ} (f : V → Fin k) (e : Sym2 V) : Prop :=
  ∀ a ∈ e, ∀ b ∈ e, f a = f b

omit [Fintype V] [DecidableEq V] in
private lemma isMono_mk {k : ℕ} (f : V → Fin k) (u v : V) :
    IsMono f s(u, v) ↔ f u = f v := by
  constructor
  · intro h
    exact h u (by simp) v (by simp)
  · intro h a ha b hb
    simp only [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact h
    · exact h.symm
    · rfl

omit [DecidableEq V] in
private lemma coloring_equiv_proper (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    Nonempty (G.Coloring (Fin k) ≃ {f : V → Fin k // ∀ e ∈ G.edgeFinset, ¬ IsMono f e}) := by
  refine ⟨⟨fun c => ⟨c, fun e he hm => ?_⟩, fun f => SimpleGraph.Coloring.mk f.1 ?_, ?_, ?_⟩⟩
  · induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      exact c.valid he ((isMono_mk c u v).mp hm)
  · intro u v huv hEq
    exact f.2 s(u, v) (SimpleGraph.mem_edgeFinset.mpr huv) ((isMono_mk f.1 u v).mpr hEq)
  · intro c
    ext v
    rfl
  · intro f
    ext v
    rfl

omit [DecidableEq V] in
private lemma spanGraph_adj_of_subset {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) (u v : V) :
    (spanGraph S).Adj u v ↔ s(u, v) ∈ S := by
  rw [spanGraph, SimpleGraph.fromEdgeSet_adj]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    have hG : G.Adj u v := SimpleGraph.mem_edgeFinset.mp (hS h)
    exact hG.ne

omit [DecidableEq V] in
private lemma mono_equiv_compFun {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) (k : ℕ) :
    Nonempty ({f : V → Fin k // ∀ e ∈ S, IsMono f e} ≃ ((spanGraph S).ConnectedComponent → Fin k)) := by
  refine ⟨⟨fun f => SimpleGraph.ConnectedComponent.lift f.1 ?_,
    fun g => ⟨fun v => g ((spanGraph S).connectedComponentMk v), ?_⟩, ?_, ?_⟩⟩
  · intro u v w _
    have hwalk : ∀ {a b : V} (p : (spanGraph S).Walk a b), f.1 a = f.1 b := by
      intro a b p
      induction p with
      | nil => rfl
      | @cons x y z hxy _ ih =>
        have hmem : s(x, y) ∈ S := (spanGraph_adj_of_subset hS x y).mp hxy
        exact ((isMono_mk f.1 x y).mp (f.2 s(x, y) hmem)).trans ih
    exact hwalk w
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [isMono_mk]
      have hadj : (spanGraph S).Adj u v := (spanGraph_adj_of_subset hS u v).mpr he
      exact congrArg g (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable)
  · intro f
    ext v
    rfl
  · intro g
    ext c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ v => rfl

private lemma indicator_inclusion_exclusion {k : ℕ} (E : Finset (Sym2 V)) (f : V → Fin k) :
    (by classical exact if ∀ e ∈ E, ¬ IsMono f e then (1 : ℤ) else 0) =
      ∑ S ∈ E.powerset, (-1 : ℤ) ^ S.card *
        (by classical exact if ∀ e ∈ S, IsMono f e then (1 : ℤ) else 0) := by
  classical
  have hprod :
      (if ∀ e ∈ E, ¬ IsMono f e then (1 : ℤ) else 0) =
        ∏ e ∈ E, (1 + (-(if IsMono f e then (1 : ℤ) else 0))) := by
    by_cases h : ∀ e ∈ E, ¬ IsMono f e
    · rw [if_pos h]
      symm
      apply Finset.prod_eq_one
      intro e he
      simp [h e he]
    · rw [if_neg h]
      push Not at h
      obtain ⟨e, he, hm⟩ := h
      symm
      apply Finset.prod_eq_zero he
      simp [hm]
  rw [hprod, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_neg]
  congr 1
  by_cases hS : ∀ e ∈ S, IsMono f e
  · rw [if_pos hS]
    apply Finset.prod_eq_one
    intro e he
    simp [hS e he]
  · rw [if_neg hS]
    push Not at hS
    obtain ⟨e, he, hnm⟩ := hS
    apply Finset.prod_eq_zero he
    simp [hnm]

private lemma eval_chromaticPoly (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (chromaticPoly G).eval (k : ℤ) = (numColorings G k : ℤ) := by
  classical
  obtain ⟨eCol⟩ := coloring_equiv_proper G k
  have hcard :
      (numColorings G k : ℤ) =
        ∑ f : V → Fin k, if ∀ e ∈ G.edgeFinset, ¬ IsMono f e then (1 : ℤ) else 0 := by
    rw [numColorings, Nat.card_congr eCol, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [Finset.sum_boole]
  rw [hcard]
  have hsum1 :
      (∑ f : V → Fin k, if ∀ e ∈ G.edgeFinset, ¬ IsMono f e then (1 : ℤ) else 0) =
        ∑ f : V → Fin k, ∑ S ∈ G.edgeFinset.powerset,
          (-1 : ℤ) ^ S.card * (if ∀ e ∈ S, IsMono f e then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun f _ => ?_
    simpa using indicator_inclusion_exclusion G.edgeFinset f
  rw [hsum1, Finset.sum_comm]
  rw [chromaticPoly, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.mem_powerset] at hS
  rw [← Finset.mul_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  congr 1
  obtain ⟨eComp⟩ := mono_equiv_compFun hS k
  have hcnt :
      (∑ f : V → Fin k, if ∀ e ∈ S, IsMono f e then (1 : ℤ) else 0) =
        (Nat.card {f : V → Fin k // ∀ e ∈ S, IsMono f e} : ℤ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [Finset.sum_boole]
  rw [hcnt, Nat.card_congr eComp, Nat.card_fun, compCount, Nat.card_fin]
  push_cast
  rfl

omit [DecidableEq V] in
private lemma compCount_empty : compCount (∅ : Finset (Sym2 V)) = Fintype.card V := by
  have hbot : spanGraph (∅ : Finset (Sym2 V)) = ⊥ := by
    ext u v
    simp [spanGraph]
  have e : V ≃ (spanGraph (∅ : Finset (Sym2 V))).ConnectedComponent := by
    refine Equiv.ofBijective (spanGraph ∅).connectedComponentMk ⟨?_, ?_⟩
    · intro u v h
      rw [SimpleGraph.ConnectedComponent.eq] at h
      obtain ⟨w⟩ := h
      rw [hbot] at w
      cases w with
      | nil => rfl
      | cons hadj _ => exact False.elim hadj
    · intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ v => exact ⟨v, rfl⟩
  rw [compCount, ← Nat.card_congr e, Nat.card_eq_fintype_card]

private lemma compCount_singleton {G : SimpleGraph V} [DecidableRel G.Adj]
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    compCount ({e} : Finset (Sym2 V)) = Fintype.card V - 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := (SimpleGraph.mem_edgeFinset.mp he).ne
    have hsub : ({s(u, v)} : Finset (Sym2 V)) ⊆ G.edgeFinset := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      exact hx ▸ he
    have hreach : ∀ a b : V, (spanGraph {s(u, v)}).Reachable a b →
        a = b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
      intro a b hr
      obtain ⟨w⟩ := hr
      induction w with
      | nil => exact Or.inl rfl
      | @cons x y z hxy _ ih =>
        have hmem : s(x, y) ∈ ({s(u, v)} : Finset (Sym2 V)) :=
          (spanGraph_adj_of_subset hsub x y).mp hxy
        rw [Finset.mem_singleton, Sym2.eq_iff] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with rfl | ⟨h1, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact False.elim (huv h1.symm)
          · exact Or.inl rfl
        · rcases ih with rfl | ⟨_, rfl⟩ | ⟨h1, rfl⟩
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inl rfl
          · exact False.elim (huv h1)
    let φ : {x : V // x ≠ u} → (spanGraph {s(u, v)}).ConnectedComponent :=
      fun x => (spanGraph {s(u, v)}).connectedComponentMk x.1
    have hbij : Function.Bijective φ := by
      constructor
      · intro x y hxy
        rw [SimpleGraph.ConnectedComponent.eq] at hxy
        rcases hreach x.1 y.1 hxy with h | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Subtype.ext h
        · exact False.elim (x.2 h1)
        · exact False.elim (y.2 h2)
      · intro c
        induction c using SimpleGraph.ConnectedComponent.ind with
        | _ x =>
          by_cases hxu : x = u
          · subst hxu
            refine ⟨⟨v, huv.symm⟩, ?_⟩
            apply SimpleGraph.ConnectedComponent.eq.mpr
            exact ((spanGraph_adj_of_subset hsub v x).mpr (by simp [Sym2.eq_swap])).reachable
          · exact ⟨⟨x, hxu⟩, rfl⟩
    have heq : compCount {s(u, v)} = Nat.card {x : V // x ≠ u} :=
      (Nat.card_congr (Equiv.ofBijective φ hbij)).symm
    have hcard : Nat.card {x : V // x ≠ u} = Fintype.card V - 1 := by
      have e' : {x : V // x ≠ u} ≃ {x : V // x ∈ (Finset.univ : Finset V).erase u} :=
        Equiv.subtypeEquivRight fun x => by simp
      rw [Nat.card_congr e', Nat.card_eq_fintype_card, Fintype.card_coe,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    rw [heq, hcard]

private lemma compCount_le_sub_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) (h2 : 2 ≤ S.card) :
    compCount S + 2 ≤ Fintype.card V := by
  have h1lt : 1 < S.card := by omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp h1lt
  revert hne he₁ he₂
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      intro he₁ he₂ hne
      have hab : a ≠ b := (SimpleGraph.mem_edgeFinset.mp (hS he₁)).ne
      have hcd : c ≠ d := (SimpleGraph.mem_edgeFinset.mp (hS he₂)).ne
      have hadj1 : (spanGraph S).Adj a b := (spanGraph_adj_of_subset hS a b).mpr he₁
      have hadj2 : (spanGraph S).Adj c d := (spanGraph_adj_of_subset hS c d).mpr he₂
      have hex : ∃ x y x' y' : V,
          x ≠ y ∧ x' ≠ x ∧ x' ≠ y ∧ y' ≠ x ∧ y' ≠ y ∧
          (spanGraph S).Adj x x' ∧ (spanGraph S).Adj y y' := by
        by_cases hac : a = c
        · subst hac
          have hbd : b ≠ d := fun h => hne (by rw [h])
          exact ⟨b, d, a, a, hbd, hab, hcd, hab, hcd, hadj1.symm, hadj2.symm⟩
        · by_cases had : a = d
          · subst had
            have hbc : b ≠ c := fun h => hne (by rw [h, Sym2.eq_swap])
            exact ⟨b, c, a, a, hbc, hab, hcd.symm, hab, hcd.symm, hadj1.symm, hadj2⟩
          · by_cases hbc : b = c
            · subst hbc
              have had' : a ≠ d := had
              exact ⟨a, d, b, b, had', hab.symm, hcd, hab.symm, hcd, hadj1, hadj2.symm⟩
            · by_cases hbd : b = d
              · subst hbd
                exact ⟨a, c, b, b, hac, hab.symm, hcd.symm, hab.symm, hcd.symm, hadj1, hadj2⟩
              · exact ⟨a, c, b, d, hac, hab.symm, hbc, Ne.symm had, hcd.symm, hadj1, hadj2⟩
      obtain ⟨x, y, x', y', hxy, hx'x, hx'y, hy'x, hy'y, hxx', hyy'⟩ := hex
      let T : Finset V := (Finset.univ.erase x).erase y
      have hcardT : T.card + 2 = Fintype.card V := by
        have hy_mem : y ∈ (Finset.univ : Finset V).erase x :=
          Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
        have h1 : T.card + 1 = ((Finset.univ : Finset V).erase x).card :=
          Finset.card_erase_add_one hy_mem
        have h2' : ((Finset.univ : Finset V).erase x).card + 1 = Fintype.card V := by
          simpa using Finset.card_erase_add_one (Finset.mem_univ x)
        omega
      let φ : {z : V // z ∈ T} → (spanGraph S).ConnectedComponent :=
        fun z => (spanGraph S).connectedComponentMk z.1
      have hsurj : Function.Surjective φ := by
        intro comp
        induction comp using SimpleGraph.ConnectedComponent.ind with
        | _ w =>
          by_cases hwx : w = x
          · subst hwx
            have hx'T : x' ∈ T :=
              Finset.mem_erase.mpr ⟨hx'y, Finset.mem_erase.mpr ⟨hx'x, Finset.mem_univ x'⟩⟩
            exact ⟨⟨x', hx'T⟩, SimpleGraph.ConnectedComponent.eq.mpr hxx'.symm.reachable⟩
          · by_cases hwy : w = y
            · subst hwy
              have hy'T : y' ∈ T :=
                Finset.mem_erase.mpr ⟨hy'y, Finset.mem_erase.mpr ⟨hy'x, Finset.mem_univ y'⟩⟩
              exact ⟨⟨y', hy'T⟩, SimpleGraph.ConnectedComponent.eq.mpr hyy'.symm.reachable⟩
            · have hwT : w ∈ T :=
                Finset.mem_erase.mpr ⟨hwy, Finset.mem_erase.mpr ⟨hwx, Finset.mem_univ w⟩⟩
              exact ⟨⟨w, hwT⟩, rfl⟩
      have hle : compCount S ≤ T.card := by
        rw [compCount]
        have hle' := Nat.card_le_card_of_surjective φ hsurj
        simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using hle'
      omega

private lemma compCount_lt_of_nonempty {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) (hne : S.Nonempty) :
    compCount S < Fintype.card V := by
  by_cases h1 : S.card = 1
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
    have he : e ∈ G.edgeFinset := hS (Finset.mem_singleton_self e)
    have hV : 0 < Fintype.card V := by
      induction e using Sym2.ind with
      | _ u v => exact Fintype.card_pos_iff.mpr ⟨u⟩
    rw [compCount_singleton he]
    omega
  · have h2 : 2 ≤ S.card := by
      have hpos : 0 < S.card := Finset.card_pos.mpr hne
      omega
    have hle := compCount_le_sub_two hS h2
    omega

private lemma chromaticPoly_coeff_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    (chromaticPoly G).coeff (Fintype.card V) = 1 := by
  rw [chromaticPoly, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (∅ : Finset (Sym2 V))]
  · simp [compCount_empty]
  · intro S hS hne
    rw [Finset.mem_powerset] at hS
    have hlt : compCount S < Fintype.card V :=
      compCount_lt_of_nonempty hS (Finset.nonempty_iff_ne_empty.mpr hne)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  · intro h
    exact False.elim (h (Finset.empty_mem_powerset _))

private lemma chromaticPoly_coeff_gt (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : Fintype.card V < d) :
    (chromaticPoly G).coeff d = 0 := by
  rw [chromaticPoly, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro S hS
  rw [Finset.mem_powerset] at hS
  have hle : compCount S ≤ Fintype.card V := by
    by_cases hne : S.Nonempty
    · exact le_of_lt (compCount_lt_of_nonempty hS hne)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, compCount_empty]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]

private lemma chromaticPoly_natDegree (G : SimpleGraph V) [DecidableRel G.Adj] :
    (chromaticPoly G).natDegree = Fintype.card V := by
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd =>
      chromaticPoly_coeff_gt G hd
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [chromaticPoly_coeff_card]
    exact one_ne_zero

private lemma chromaticPoly_monic (G : SimpleGraph V) [DecidableRel G.Adj] :
    (chromaticPoly G).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, chromaticPoly_natDegree, chromaticPoly_coeff_card]

private lemma chromaticPoly_coeff_sub_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 1 ≤ Fintype.card V) :
    (chromaticPoly G).coeff (Fintype.card V - 1) = -(G.edgeFinset.card : ℤ) := by
  rw [chromaticPoly, Polynomial.finsetSum_coeff]
  have hsplit :
      (∑ S ∈ G.edgeFinset.powerset,
        (Polynomial.C ((-1 : ℤ) ^ S.card) * Polynomial.X ^ compCount S).coeff
          (Fintype.card V - 1)) =
      ∑ S ∈ G.edgeFinset.powersetCard 1, (-1 : ℤ) := by
    rw [← Finset.sum_subset (fun S hS => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1)]
    · refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.mem_powersetCard] at hS
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hS.2
      have he : e ∈ G.edgeFinset := hS.1 (Finset.mem_singleton_self e)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, compCount_singleton he, if_pos rfl]
      simp
    · intro S hS hnot
      rw [Finset.mem_powerset] at hS
      rw [Finset.mem_powersetCard] at hnot
      have hcard_ne : S.card ≠ 1 := fun h => hnot ⟨hS, h⟩
      by_cases h0 : S = ∅
      · subst h0
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, compCount_empty, if_neg (by omega),
          mul_zero]
      · have h2 : 2 ≤ S.card := by
          have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
          omega
        have hle := compCount_le_sub_two hS h2
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  rw [hsplit, Finset.sum_const, Finset.card_powersetCard, Nat.choose_one_right, nsmul_eq_mul]
  ring

end Whitney

/-! ### Part 4: Rook's graph invariants (edge count, chromatic number) -/

private lemma rookGraph_degree (n m : ℕ) [DecidableRel (rookGraph n m).Adj]
    (hn : 1 ≤ n) (hm : 1 ≤ m) (v : Fin n × Fin m) :
    (rookGraph n m).degree v = n + m - 2 := by
  let S₁ : Finset (Fin n × Fin m) := (Finset.univ.erase v.1).image fun i => (i, v.2)
  let S₂ : Finset (Fin n × Fin m) := (Finset.univ.erase v.2).image fun j => (v.1, j)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hx1 hx2
    obtain ⟨i, hi, rfl⟩ := hx1
    obtain ⟨j, _, hj⟩ := hx2
    exact hi (congrArg Prod.fst hj).symm
  have hnb : (rookGraph n m).neighborFinset v = S₁ ∪ S₂ := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, rookGraph_adj_iff, Finset.mem_union]
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
      · exact Or.inl ⟨w.1, h1.symm, Prod.ext rfl h2⟩
      · exact Or.inr ⟨w.2, h2.symm, Prod.ext h1 rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact Or.inl ⟨hi.symm, rfl⟩
      · exact Or.inr ⟨hj.symm, rfl⟩
  have hcard1 : S₁.card = n - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      Finset.card_erase_of_mem (Finset.mem_univ v.1), Finset.card_univ, Fintype.card_fin]
  have hcard2 : S₂.card = m - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
      Finset.card_erase_of_mem (Finset.mem_univ v.2), Finset.card_univ, Fintype.card_fin]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_union_of_disjoint hdisj,
    hcard1, hcard2]
  omega

private lemma rookGraph_card_edges (n m : ℕ) [DecidableRel (rookGraph n m).Adj]
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (rookGraph n m).edgeFinset.card = n * m * (n + m - 2) / 2 := by
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (rookGraph n m)
  have hsum : (∑ v : Fin n × Fin m, (rookGraph n m).degree v) = n * m * (n + m - 2) := by
    have hdeg : ∀ v : Fin n × Fin m, (rookGraph n m).degree v = n + m - 2 :=
      rookGraph_degree n m hn hm
    simp [hdeg, Fintype.card_prod]
  rw [hsum] at hhand
  omega

private lemma rookGraph_numColorings_eq_zero {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hk : k < max n m) :
    numColorings (rookGraph n m) k = 0 := by
  have hempty : IsEmpty ((rookGraph n m).Coloring (Fin k)) := by
    refine ⟨fun c => ?_⟩
    rcases lt_max_iff.mp hk with hkn | hkm
    · let j₀ : Fin m := ⟨0, by omega⟩
      have hinj : Function.Injective (fun i : Fin n => c (i, j₀)) := by
        intro i₁ i₂ hEq
        by_contra hne
        exact c.valid ((rookGraph_adj_iff n m (i₁, j₀) (i₂, j₀)).mpr (Or.inl ⟨hne, rfl⟩)) hEq
      have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hle
      omega
    · let i₀ : Fin n := ⟨0, by omega⟩
      have hinj : Function.Injective (fun j : Fin m => c (i₀, j)) := by
        intro j₁ j₂ hEq
        by_contra hne
        exact c.valid ((rookGraph_adj_iff n m (i₀, j₁) (i₀, j₂)).mpr (Or.inr ⟨hne, rfl⟩)) hEq
      have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hle
      omega
  rw [numColorings]
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

private lemma rookGraph_numColorings_max_pos {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    0 < numColorings (rookGraph n m) (max n m) := by
  classical
  let M := max n m
  have hM : 0 < M := by omega
  let c : (rookGraph n m).Coloring (Fin M) :=
    SimpleGraph.Coloring.mk
      (fun p => ⟨(p.1.val + p.2.val) % M, Nat.mod_lt _ hM⟩)
      (by
        intro p q hpq hEq
        have hval : (p.1.val + p.2.val) % M = (q.1.val + q.2.val) % M :=
          congrArg Fin.val hEq
        rw [rookGraph_adj_iff] at hpq
        rcases hpq with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · rw [h2] at hval
          have hp1 : p.1.val < M := lt_of_lt_of_le p.1.isLt (le_max_left n m)
          have hq1 : q.1.val < M := lt_of_lt_of_le q.1.isLt (le_max_left n m)
          have hmod : p.1.val ≡ q.1.val [MOD M] :=
            Nat.ModEq.add_right_cancel' q.2.val hval
          have hpeq : p.1.val = q.1.val := by
            rw [Nat.ModEq, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hq1] at hmod
            exact hmod
          exact h1 (Fin.ext hpeq)
        · rw [h1] at hval
          have hp2 : p.2.val < M := lt_of_lt_of_le p.2.isLt (le_max_right n m)
          have hq2 : q.2.val < M := lt_of_lt_of_le q.2.isLt (le_max_right n m)
          have hmod : p.2.val ≡ q.2.val [MOD M] :=
            Nat.ModEq.add_left_cancel' q.1.val hval
          have hqeq : p.2.val = q.2.val := by
            rw [Nat.ModEq, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt hq2] at hmod
            exact hmod
          exact h2 (Fin.ext hqeq))
  obtain ⟨eCol⟩ := coloring_equiv_proper (rookGraph n m) M
  have hfin : Finite ((rookGraph n m).Coloring (Fin M)) :=
    Finite.of_equiv _ eCol.symm
  rw [numColorings]
  exact Nat.card_pos_iff.mpr ⟨⟨c⟩, hfin⟩

/-! ### Part 5: Polynomial uniqueness and interpolation (fitting) -/

private lemma poly_eq_zero_of_nat_roots {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (D : R[X]) (B : ℕ) (hdeg : ∀ d ≥ B, D.coeff d = 0)
    (hroots : ∀ k : ℕ, k < B → D.eval (k : R) = 0) :
    D = 0 := by
  classical
  by_contra hD
  have hnatDeg : D.natDegree < B := by
    by_contra hge
    push Not at hge
    exact Polynomial.leadingCoeff_ne_zero.mpr hD (hdeg D.natDegree hge)
  let s : Finset R := (Finset.range B).image (Nat.cast : ℕ → R)
  have hcard_s : s.card = B := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hsub : s.val ⊆ D.roots := by
    intro r hr
    simp only [s, Finset.mem_val, Finset.mem_image, Finset.mem_range] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    exact (Polynomial.mem_roots hD).mpr (hroots k hk)
  have hle : s.val ≤ D.roots :=
    (Multiset.le_iff_subset s.nodup).mpr hsub
  have hcard_le : B ≤ D.roots.card := by
    calc B = s.card := hcard_s.symm
      _ = s.val.card := rfl
      _ ≤ D.roots.card := Multiset.card_le_card hle
  have hroot_le := Polynomial.card_roots' D
  omega

private lemma rook_chromatic_poly_theorem (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃! P : ℤ[X],
      (∀ k : ℕ, P.eval (k : ℤ) = (numColorings (rookGraph n m) k : ℤ)) ∧
      P.Monic ∧
      P.natDegree = n * m ∧
      P.coeff (n * m - 1) = -((n * m * (n + m - 2) / 2 : ℕ) : ℤ) ∧
      (∀ k : ℕ, k < max n m → P.eval (k : ℤ) = 0) ∧
      0 < P.eval (max n m : ℤ) ∧
      (∀ Q : ℚ[X],
        Q.Monic →
        Q.natDegree = n * m →
        Q.coeff (n * m - 1) = -((n * m * (n + m - 2) / 2 : ℕ) : ℚ) →
        (∀ k : ℕ, k < max n m → Q.eval (k : ℚ) = 0) →
        (∀ k : ℕ, max n m ≤ k → k + 1 < n * m →
          Q.eval (k : ℚ) = (numColorings (rookGraph n m) k : ℚ)) →
        Q = P.map (Int.castRingHom ℚ)) := by
  classical
  let G := rookGraph n m
  let P : ℤ[X] := chromaticPoly G
  have hcardV : Fintype.card (Fin n × Fin m) = n * m := by
    simp [Fintype.card_prod]
  have hP_eval : ∀ k : ℕ, P.eval (k : ℤ) = (numColorings G k : ℤ) :=
    eval_chromaticPoly G
  have hP_monic : P.Monic := chromaticPoly_monic G
  have hP_deg : P.natDegree = n * m := by
    rw [chromaticPoly_natDegree G, hcardV]
  have hP_sub : P.coeff (n * m - 1) = -((n * m * (n + m - 2) / 2 : ℕ) : ℤ) := by
    have hV : 1 ≤ Fintype.card (Fin n × Fin m) := by
      rw [hcardV]
      exact Nat.mul_pos hn hm
    have h1 := chromaticPoly_coeff_sub_one G hV
    rw [hcardV, rookGraph_card_edges n m hn hm] at h1
    exact h1
  have hP_zero : ∀ k : ℕ, k < max n m → P.eval (k : ℤ) = 0 := by
    intro k hk
    rw [hP_eval, rookGraph_numColorings_eq_zero hn hm hk]
    rfl
  have hP_pos : 0 < P.eval (max n m : ℤ) := by
    rw [← Nat.cast_max, hP_eval]
    exact_mod_cast rookGraph_numColorings_max_pos hn hm
  have hP_fit :
      ∀ Q : ℚ[X],
        Q.Monic →
        Q.natDegree = n * m →
        Q.coeff (n * m - 1) = -((n * m * (n + m - 2) / 2 : ℕ) : ℚ) →
        (∀ k : ℕ, k < max n m → Q.eval (k : ℚ) = 0) →
        (∀ k : ℕ, max n m ≤ k → k + 1 < n * m →
          Q.eval (k : ℚ) = (numColorings G k : ℚ)) →
        Q = P.map (Int.castRingHom ℚ) := by
    intro Q hQ_monic hQ_deg hQ_sub hQ_zero hQ_small
    let Pℚ : ℚ[X] := P.map (Int.castRingHom ℚ)
    have hPℚ_monic : Pℚ.Monic := hP_monic.map (Int.castRingHom ℚ)
    have hPℚ_deg : Pℚ.natDegree = n * m := by
      rw [hP_monic.natDegree_map, hP_deg]
    have hPℚ_eval : ∀ k : ℕ, Pℚ.eval (k : ℚ) = (numColorings G k : ℚ) := by
      intro k
      have h1 : Pℚ.eval ((k : ℤ) : ℚ) = ((P.eval (k : ℤ) : ℤ) : ℚ) := by
        simp [Pℚ]
      rw [hP_eval k] at h1
      simp only [Int.cast_natCast] at h1
      exact h1
    have hPℚ_sub : Pℚ.coeff (n * m - 1) = -((n * m * (n + m - 2) / 2 : ℕ) : ℚ) := by
      rw [Polynomial.coeff_map, hP_sub, map_neg, eq_intCast, Int.cast_natCast]
    have hD_zero : Q - Pℚ = 0 := by
      by_cases h1 : n = 1 ∨ m = 1
      · have hmax : max n m = n * m := by
          rcases h1 with rfl | rfl <;> simp [hn, hm]
        apply poly_eq_zero_of_nat_roots (Q - Pℚ) (n * m)
        · intro d hd
          rw [Polynomial.coeff_sub]
          by_cases hdeq : d = n * m
          · subst hdeq
            have h1' : Q.coeff Q.natDegree = 1 := hQ_monic.leadingCoeff
            have h2' : Pℚ.coeff Pℚ.natDegree = 1 := hPℚ_monic.leadingCoeff
            rw [hQ_deg] at h1'
            rw [hPℚ_deg] at h2'
            rw [h1', h2', sub_self]
          · have hgt : n * m < d := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
        · intro k hk
          rw [Polynomial.eval_sub, hQ_zero k (hmax.symm ▸ hk), hPℚ_eval k,
            rookGraph_numColorings_eq_zero hn hm (hmax.symm ▸ hk)]
          simp
      · push Not at h1
        have hN : 2 ≤ n * m := by
          have : 2 ≤ n := by omega
          have : 2 ≤ m := by omega
          nlinarith
        apply poly_eq_zero_of_nat_roots (Q - Pℚ) (n * m - 1)
        · intro d hd
          rw [Polynomial.coeff_sub]
          by_cases hdeq1 : d = n * m - 1
          · subst hdeq1
            rw [hQ_sub, hPℚ_sub, sub_self]
          · by_cases hdeq2 : d = n * m
            · subst hdeq2
              have h1' : Q.coeff Q.natDegree = 1 := hQ_monic.leadingCoeff
              have h2' : Pℚ.coeff Pℚ.natDegree = 1 := hPℚ_monic.leadingCoeff
              rw [hQ_deg] at h1'
              rw [hPℚ_deg] at h2'
              rw [h1', h2', sub_self]
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
        · intro k hk
          rw [Polynomial.eval_sub]
          by_cases hkm : k < max n m
          · rw [hQ_zero k hkm, hPℚ_eval k, rookGraph_numColorings_eq_zero hn hm hkm]
            simp
          · push Not at hkm
            rw [hQ_small k hkm (by omega), hPℚ_eval k, sub_self]
    exact sub_eq_zero.mp hD_zero
  refine ⟨P, ⟨hP_eval, hP_monic, hP_deg, hP_sub, hP_zero, hP_pos, hP_fit⟩, ?_⟩
  intro P' hP'
  have hD : P' - P = 0 := by
    apply poly_eq_zero_of_nat_roots (P' - P) (max P'.natDegree P.natDegree + 1)
    · intro d hd
      rw [Polynomial.coeff_sub,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
    · intro k _
      rw [Polynomial.eval_sub, hP'.1 k, hP_eval k, sub_self]
  exact sub_eq_zero.mp hD

end OMA.P_mo_19486

theorem OMA.solution : type_of% @OMA.S_mo_19486.main :=
  ⟨OMA.P_mo_19486.lineGraph_completeBipartite_iso_rook,
   OMA.P_mo_19486.numColorings_rook_eq_latinSquares,
   OMA.P_mo_19486.rook_chromatic_poly_theorem⟩
