import OMAStatements.S_opg_packing_t_joins

/-!
Reduction of the T-join packing conjecture. Subdivision and private pendant bundles
convert arbitrary grafts to bipartite grafts with every vertex terminal, preserving the
cut threshold and projecting integral packings. The resulting cases distinguish the
odd K₂,₃ obstruction from the setting of Codato, Conforti and Serafini's exact
packing theorem (J. Graph Theory 22 (1996), 293–296). The exclusion in H1 is stated
using five parity-labeled connected branch sets and allows unused vertices.
-/

open Finset

namespace OMA.R_opg_packing_t_joins_R1

open OMA.S_opg_packing_t_joins

private theorem cut_pair {V E : Type} [Fintype E] (ends : E → Sym2 V)
    (X : Finset V) (e : E) (a b : V) (h : ends e = s(a, b)) :
    e ∈ cutSet ends X ↔ (a ∈ X ∧ b ∉ X) ∨ (b ∈ X ∧ a ∉ X) := by
  classical
  simp only [cutSet, mem_filter, mem_univ, true_and, h, Sym2.eq_iff]
  constructor
  · rintro ⟨x, y, hxy, hx, hy⟩
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hy⟩
  · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
    · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, ha, hb⟩
    · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, hb, ha⟩

private theorem pair_exists {V E : Type} (ends : E → Sym2 V) :
    ∃ p : E → V × V, ∀ e, ends e = s((p e).1, (p e).2) := by
  classical
  have h : ∀ e, ∃ ab : V × V, ends e = s(ab.1, ab.2) := by
    intro e
    obtain ⟨ab, hab⟩ := Sym2.mk_surjective (ends e)
    exact ⟨ab, hab.symm⟩
  exact Classical.axiomOfChoice h

private theorem join_iff {V E : Type} [DecidableEq V] (ends : E → Sym2 V)
    (T : Finset V) (S : Finset E) :
    IsTJoin ends T S ↔ ∀ v, Odd (S.filter fun e => v ∈ ends e).card ↔ v ∈ T := by
  unfold IsTJoin
  refine forall_congr' fun v => ?_
  apply Iff.of_eq
  apply congrArg (fun A : Finset E => Odd A.card ↔ v ∈ T)
  exact filter_congr_decidable S _ _

private theorem unsplit_cut_parity {V : Type} [Fintype V] [DecidableEq V]
    (T : Finset V) (Y : Finset (V ⊕ {v // v ∉ T}))
    (h : ∀ a, Sum.inl a.val ∈ Y ↔ Sum.inr a ∈ Y) :
    Odd Y.card ↔ Odd (Y.toLeft ∩ T).card := by
  classical
  have hy : Y.toRight = Y.toLeft.subtype (fun v => v ∉ T) := by
    ext a
    simpa only [mem_toRight, mem_toLeft, mem_subtype] using (h a).symm
  have hc : Y.toRight.card = (Y.toLeft \ T).card := by
    rw [hy, card_subtype]
    congr 1
    ext v
    simp
  have hp := card_toLeft_add_card_toRight (u := Y)
  have hsplit := card_inter_add_card_sdiff Y.toLeft T
  rw [Nat.odd_iff, Nat.odd_iff]
  omega

/-- Attach a private bundle of k edges at each nonterminal. All vertices of the new graph are
terminals, so a join projects by erasing the bundles. -/
private theorem make_all_terminal {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (T : Finset V) (k : ℕ)
    (color : V → Bool)
    (hb : ∀ e, ∃ a b, ends e = s(a, b) ∧ color a ≠ color b)
    (ht : Even T.card)
    (hk : ∀ X : Finset V, Odd (X ∩ T).card → k ≤ (cutSet ends X).card) :
    ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (_ : DecidableEq W)
      (newEnds : F → Sym2 W) (newColor : W → Bool) (proj : Finset F → Finset E),
      (∀ e, ∃ a b, newEnds e = s(a, b) ∧ newColor a ≠ newColor b) ∧
      Even (Fintype.card W) ∧
      (∀ Y : Finset W, Odd Y.card → k ≤ (cutSet newEnds Y).card) ∧
      (∀ S, IsTJoin newEnds Finset.univ S → IsTJoin ends T (proj S)) ∧
      (∀ S U, Disjoint S U → Disjoint (proj S) (proj U)) := by
  classical
  let A := {v : V // v ∉ T}
  let B := A × Fin k
  let newEnds : E ⊕ B → Sym2 (V ⊕ A) := fun e =>
    e.elim (fun e => (ends e).map Sum.inl)
      (fun p => s(Sum.inl p.1.val, Sum.inr p.1))
  let newColor : V ⊕ A → Bool := Sum.elim color (fun a => !color a.val)
  refine ⟨V ⊕ A, E ⊕ B, inferInstance, inferInstance, inferInstance, newEnds, newColor,
    Finset.toLeft, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (e | ⟨a, i⟩)
    · obtain ⟨u, v, he, hc⟩ := hb e
      exact ⟨Sum.inl u, Sum.inl v, by simp [newEnds, he], hc⟩
    · refine ⟨Sum.inl a.val, Sum.inr a, rfl, ?_⟩
      change color a.val ≠ !color a.val
      cases color a.val <;> decide
  · have hp := unsplit_cut_parity T (univ : Finset (V ⊕ A)) (by simp)
    rw [← Nat.not_odd_iff_even]
    intro ho
    have ho' : Odd (univ : Finset (V ⊕ A)).card := by
      rw [card_univ]
      exact ho
    apply (Nat.not_odd_iff_even.mpr ht)
    have hleft : (univ : Finset (V ⊕ A)).toLeft = univ := by
      ext v
      simp
    simpa only [hleft, univ_inter] using hp.mp ho'
  · intro Y hY
    by_cases hs : ∀ a : A, Sum.inl a.val ∈ Y ↔ Sum.inr a ∈ Y
    · have hodd := (unsplit_cut_parity T Y hs).mp hY
      apply (hk _ hodd).trans
      apply card_le_card_of_injOn Sum.inl
      · intro e he
        obtain ⟨p, hp⟩ := pair_exists ends
        have hs := (cut_pair ends Y.toLeft e _ _ (hp e)).mp he
        exact (cut_pair newEnds Y (.inl e) (.inl (p e).1) (.inl (p e).2)
          (by simp [newEnds, hp e])).mpr
          (by simpa only [mem_toLeft] using hs)
      · intro a _ b _ he
        exact Sum.inl.inj he
    · obtain ⟨a, ha⟩ := not_forall.mp hs
      have hsplit : (Sum.inl a.val ∈ Y ∧ Sum.inr a ∉ Y) ∨
          (Sum.inr a ∈ Y ∧ Sum.inl a.val ∉ Y) := by tauto
      have hle : (univ : Finset (Fin k)).card ≤ (cutSet newEnds Y).card := by
        apply card_le_card_of_injOn (fun i => Sum.inr (a, i))
        · intro i _
          exact (cut_pair newEnds Y (.inr (a,i)) _ _ rfl).mpr hsplit
        · intro i _ j _ hij
          exact congrArg Prod.snd (Sum.inr.inj hij)
      simpa using hle
  · intro S hS
    rw [join_iff] at hS ⊢
    intro v
    obtain ⟨p, hp⟩ := pair_exists ends
    have hint :
        (S.filter (fun e => Sum.inl v ∈ newEnds e)).toLeft =
          S.toLeft.filter (fun e => v ∈ ends e) := by
      ext e
      simp [newEnds, hp e, Sym2.mem_iff]
    have hcard := card_toLeft_add_card_toRight
      (u := S.filter (fun e => Sum.inl v ∈ newEnds e))
    rw [hint] at hcard
    have hodd := (hS (Sum.inl v)).2 (mem_univ _)
    by_cases hv : v ∈ T
    · have hn : (S.filter (fun e => Sum.inl v ∈ newEnds e)).toRight = ∅ := by
        ext ⟨a, i⟩
        have hne : v ≠ a.val := fun h => a.property (h ▸ hv)
        simp [newEnds, Sym2.mem_iff, hne]
      rw [hn, card_empty, Nat.add_zero] at hcard
      exact iff_of_true (by rwa [hcard]) hv
    · let a : A := ⟨v, hv⟩
      have hsame : (S.filter (fun e => Sum.inl v ∈ newEnds e)).toRight =
          (S.filter (fun e => Sum.inr a ∈ newEnds e)).toRight := by
        ext ⟨b, i⟩
        simp [newEnds, Sym2.mem_iff, a]
        intro _
        exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      have hnone : (S.filter (fun e => Sum.inr a ∈ newEnds e)).toLeft = ∅ := by
        ext e
        simp [newEnds, hp e, Sym2.mem_iff]
      have ha := (hS (Sum.inr a)).2 (mem_univ _)
      have haux := card_toLeft_add_card_toRight
        (u := S.filter (fun e => Sum.inr a ∈ newEnds e))
      rw [hnone, card_empty, Nat.zero_add] at haux
      rw [hsame] at hcard
      have hpar : Even (S.toLeft.filter (fun e => v ∈ ends e)).card := by
        rw [← hcard, Nat.odd_iff] at hodd
        rw [← haux, Nat.odd_iff] at ha
        rw [Nat.even_iff]
        omega
      exact iff_of_false (Nat.not_odd_iff_even.mpr hpar) hv
  · intro S U hu
    exact disjoint_left.mpr (fun e he hs =>
      disjoint_left.mp hu (mem_toLeft.mp he) (mem_toLeft.mp hs))

/-- Subdividing each edge yields a bipartite graft. At each new midpoint a join must use
either both halves or neither half. -/
private theorem subdivide_to_bipartite {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (T : Finset V) (k : ℕ)
    (hn : ∀ e, ¬ (ends e).IsDiag)
    (ht : Even T.card)
    (hk : ∀ X : Finset V, Odd (X ∩ T).card → k ≤ (cutSet ends X).card) :
    ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (_ : DecidableEq W)
      (newEnds : F → Sym2 W) (T' : Finset W) (color : W → Bool) (proj : Finset F → Finset E),
      (∀ e, ∃ a b, newEnds e = s(a, b) ∧ color a ≠ color b) ∧
      Even T'.card ∧
      (∀ Y : Finset W, Odd (Y ∩ T').card → k ≤ (cutSet newEnds Y).card) ∧
      (∀ S, IsTJoin newEnds T' S → IsTJoin ends T (proj S)) ∧
      (∀ S U, Disjoint S U → Disjoint (proj S) (proj U)) := by
  classical
  obtain ⟨p, hp⟩ := pair_exists ends
  have hne (e : E) : (p e).1 ≠ (p e).2 := by simpa [hp e, Sym2.mk_isDiag_iff] using hn e
  let half : E × Bool → V := fun q => if q.2 then (p q.1).2 else (p q.1).1
  let newEnds : E × Bool → Sym2 (V ⊕ E) :=
    fun q => s(Sum.inl (half q), Sum.inr q.1)
  let T' := T.map (Function.Embedding.inl : V ↪ V ⊕ E)
  let color : V ⊕ E → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let proj : Finset (E × Bool) → Finset E := fun S =>
    univ.filter (fun e => (e, false) ∈ S)
  refine ⟨V ⊕ E, E × Bool, inferInstance, inferInstance, inferInstance, newEnds, T', color,
    proj, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    exact ⟨Sum.inl (half e), Sum.inr e.1, rfl, by change false ≠ true; decide⟩
  · simpa [T'] using ht
  · intro Y hY
    have hparts : (Y.toLeft ∩ T).map (Function.Embedding.inl : V ↪ V ⊕ E) = Y ∩ T' := by
      ext w
      cases w <;> simp [T']
    rw [← hparts, card_map] at hY
    apply (hk _ hY).trans
    let pick : E → E × Bool := fun e =>
      (e, decide ((Sum.inl (p e).1 ∈ Y) ↔ (Sum.inr e ∈ Y)))
    apply card_le_card_of_injOn pick
    · intro e he
      have hc := (cut_pair ends Y.toLeft e _ _ (hp e)).mp he
      simp only [mem_toLeft] at hc
      apply (cut_pair newEnds Y (pick e) (.inl (half (pick e))) (.inr e) rfl).mpr
      by_cases hL : Sum.inl (p e).1 ∈ Y <;>
        by_cases hR : Sum.inl (p e).2 ∈ Y <;>
        by_cases hM : Sum.inr e ∈ Y <;>
        simp_all [pick, half]
    · intro a _ b _ h
      exact congrArg Prod.fst h
  · intro S hS
    rw [join_iff] at hS ⊢
    intro v
    have pair_choice (e : E) : (e, false) ∈ S ↔ (e, true) ∈ S := by
      have he := (hS (Sum.inr e)).not.mpr (by simp [T'])
      have hEven := Nat.not_odd_iff_even.mp he
      have hfilter : S.filter (fun q => Sum.inr e ∈ newEnds q) =
          ({(e, false), (e, true)} : Finset (E × Bool)).filter (fun q => q ∈ S) := by
        ext ⟨f,b⟩
        cases b <;> simp [newEnds, Sym2.mem_iff, eq_comm, and_comm]
      rw [hfilter] at hEven
      by_cases ha : (e, false) ∈ S <;> by_cases hb : (e, true) ∈ S <;>
        simp_all [Finset.filter_insert, Finset.filter_singleton]
    have any_half (e : E) (b : Bool) : (e,b) ∈ S ↔ (e,false) ∈ S := by
      cases b
      · rfl
      · exact (pair_choice e).symm
    let select : E ↪ E × Bool :=
      ⟨fun e => (e, decide (v ≠ (p e).1)), fun a b he => congrArg Prod.fst he⟩
    have half_at (e : E) (b : Bool) : Sum.inl v ∈ newEnds (e,b) ↔
        v ∈ ends e ∧ b = decide (v ≠ (p e).1) := by
      rw [hp e]
      by_cases hv : v = (p e).1
      · cases b <;> simp [newEnds, half, Sym2.mem_iff, hv, hne]
      · cases b <;> simp [newEnds, half, Sym2.mem_iff, hv]
    have hfilter : ((proj S).filter (fun e => v ∈ ends e)).map select =
        S.filter (fun q => Sum.inl v ∈ newEnds q) := by
      ext ⟨e,b⟩
      rw [mem_map, mem_filter, half_at, any_half]
      constructor
      · rintro ⟨f, hf, h⟩
        have hef : f = e := congrArg Prod.fst h
        subst f
        have hs : decide (v ≠ (p e).1) = b := congrArg Prod.snd h
        exact ⟨by simpa [proj] using (mem_filter.mp hf).1, (mem_filter.mp hf).2, hs.symm⟩
      · rintro ⟨hS, hE, hb⟩
        exact ⟨e, mem_filter.mpr ⟨by simp [proj, hS], hE⟩, Prod.ext rfl hb.symm⟩
    have hcard := congrArg Finset.card hfilter
    rw [card_map] at hcard
    rw [hcard]
    simpa [T'] using hS (Sum.inl v)
  · intro S U h
    apply disjoint_left.mpr
    intro e he hu
    exact disjoint_left.mp h (by simpa [proj] using he) (by simpa [proj] using hu)

/-- The packing problem is equivalent to its specialization to bipartite graphs in which
every vertex is a terminal. The two graph modifications preserve both the cut threshold and
the size of an integral packing. -/
theorem from_bipartite_all_terminal
    (h : ∃ c : ℕ, ∀ (W F : Type) [Fintype W] [Fintype F] [DecidableEq W]
      (ends : F → Sym2 W) (color : W → Bool),
      (∀ e, ∃ a b, ends e = s(a,b) ∧ color a ≠ color b) →
      Even (Fintype.card W) →
      ∀ k : ℕ, (∀ Y : Finset W, Odd Y.card → k ≤ (cutSet ends Y).card) →
        ∃ (m : ℕ) (S : Fin m → Finset F), (∀ i, IsTJoin ends univ (S i)) ∧
          Pairwise (fun i j => Disjoint (S i) (S j)) ∧ (2 / 3 : ℝ) * k - c ≤ m) :
    type_of% @OMA.S_opg_packing_t_joins.main := by
  classical
  obtain ⟨c, h⟩ := h
  refine ⟨c, ?_⟩
  intro V E _ _ _ ends hn T ht k hk
  obtain ⟨W,F,hW,hF,hD,subEnds,T',color,proj,hbp,he,hc,hp,hd⟩ :=
    subdivide_to_bipartite ends T k hn ht hk
  obtain ⟨X,Y,hX,hY,hD',bundleEnds,color',erase,hbp',he',hc',hp',hd'⟩ :=
    @make_all_terminal W F hW hF hD subEnds T' k color hbp he hc
  obtain ⟨m, S, hjoin, hdisj, hsize⟩ := @h X Y hX hY hD' bundleEnds color' hbp' he' k hc'
  refine ⟨m, fun i => proj (erase (S i)), ?_, ?_, hsize⟩
  · intro i
    exact hp _ (hp' _ (hjoin i))
  · intro i j hij
    exact hd _ _ (hd' _ _ (hdisj hij))


/-- Exact packing in the absence of connected branch sets for an odd K₂,₃. Any
odd K₂,₃ graft minor would give such branch sets by taking preimages under contractions. -/
def H1 : Prop :=
  ∀ (W F : Type) [Fintype W] [Fintype F] [DecidableEq W] (ends : F → Sym2 W),
    let G := SimpleGraph.fromRel (fun u v => ∃ e, ends e = s(u, v))
    (∀ e, ¬ (ends e).IsDiag) → Even (Fintype.card W) →
    (¬ ∃ B : Fin 5 → Finset W,
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, (G.induce (B i : Set W)).Connected) ∧
      (∀ i, Odd (B i).card ↔ i ≠ 1) ∧
      (∀ i j : Fin 5, (i : ℕ) < 2 → 2 ≤ (j : ℕ) →
        ∃ a ∈ B i, ∃ b ∈ B j, ∃ e, ends e = s(a, b))) →
    ∀ k : ℕ, (∀ Y : Finset W, Odd Y.card → k ≤ (cutSet ends Y).card) →
      ∃ S : Fin k → Finset F, (∀ i, IsTJoin ends univ (S i)) ∧
        Pairwise (fun i j => Disjoint (S i) (S j))

/-- Approximate packing in bipartite all-terminal graphs containing the parity
branch-set obstruction. -/
def H2 : Prop :=
  ∃ c : ℕ, ∀ (W F : Type) [Fintype W] [Fintype F] [DecidableEq W]
    (ends : F → Sym2 W) (color : W → Bool),
    let G := SimpleGraph.fromRel (fun u v => ∃ e, ends e = s(u, v))
    (∀ e, ∃ a b, ends e = s(a, b) ∧ color a ≠ color b) →
    Even (Fintype.card W) →
    (∃ B : Fin 5 → Finset W,
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, (G.induce (B i : Set W)).Connected) ∧
      (∀ i, Odd (B i).card ↔ i ≠ 1) ∧
      (∀ i j : Fin 5, (i : ℕ) < 2 → 2 ≤ (j : ℕ) →
        ∃ a ∈ B i, ∃ b ∈ B j, ∃ e, ends e = s(a, b))) →
    ∀ k : ℕ, (∀ Y : Finset W, Odd Y.card → k ≤ (cutSet ends Y).card) →
      ∃ (m : ℕ) (S : Fin m → Finset F), (∀ i, IsTJoin ends univ (S i)) ∧
        Pairwise (fun i j => Disjoint (S i) (S j)) ∧ (2 / 3 : ℝ) * k - c ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_opg_packing_t_joins.main := by
  classical
  intro h₁ h₂
  obtain ⟨c, h⟩ := h₂
  apply from_bipartite_all_terminal
  refine ⟨c, ?_⟩
  intro W F _ _ _ ends color hcolor heven k hcut
  let G := SimpleGraph.fromRel (fun u v => ∃ e, ends e = s(u, v))
  let obstruction := ∃ B : Fin 5 → Finset W,
    Pairwise (fun i j => Disjoint (B i) (B j)) ∧
    (∀ i, (G.induce (B i : Set W)).Connected) ∧
    (∀ i, Odd (B i).card ↔ i ≠ 1) ∧
    (∀ i j : Fin 5, (i : ℕ) < 2 → 2 ≤ (j : ℕ) →
      ∃ a ∈ B i, ∃ b ∈ B j, ∃ e, ends e = s(a, b))
  by_cases ho : obstruction
  · exact h W F ends color hcolor heven ho k hcut
  · have hl (e : F) : ¬ (ends e).IsDiag := by
      obtain ⟨a, b, hr, hc⟩ := hcolor e
      rw [hr, Sym2.mk_isDiag_iff]
      exact fun hab => hc (congrArg color hab)
    obtain ⟨S, hj, hd⟩ := h₁ W F ends hl heven ho k hcut
    refine ⟨k, S, hj, hd, ?_⟩
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    linarith

end OMA.R_opg_packing_t_joins_R1
