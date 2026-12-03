import OMAStatements.S_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs

/-!
# Bang–Jensen–Yeo, reduction to vertex deletions that lower arc-connectivity

A partition on the tournament with one vertex deleted extends whenever the original
tournament is k-arc-strong. Choose one incoming and one outgoing arc at the deleted
vertex for each color, which is possible by the lower bounds on its semidegrees.
A smallest counterexample therefore loses k-arc-strength under every vertex deletion.

At order at most 4k+1, having both semidegrees at least k is sufficient for
k-arc-strength. A cut with a smaller side of size a has at least ak−a(a−1)/2 arcs
in either direction by counting arcs at that side. Thus, at order at most 4k+2,
every deleted vertex of a smallest counterexample loses a tight semidegree
somewhere else. The compact-order residual H1 records this exact necessary
condition. The larger-order residual H2 keeps the deletion condition in cut form.

Credit: @Air-crypto (Codex)
-/

namespace OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R2
open OMA.S_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs
variable {V : Type} [Fintype V]

private theorem outdegree_lower {G : Digraph V} [DecidableRel G.Adj] {k : ℕ} (h : IsKArcStrong G k)
    (v w : V) (hw : v ≠ w) :
    k ≤ (Finset.univ.filter (G.Adj v)).card := by
  classical
  by_contra! hn
  let f : V ↪ V × V := ⟨fun u => (v,u), fun _ _ h' => congrArg Prod.snd h'⟩
  let F := (Finset.univ.filter (G.Adj v)).map f
  have hc : F.card < k := by simpa [F] using hn
  have hpath := h F hc v w
  have hnout (u : V) : ¬ (deleteArcs G F).Adj v u := by
    rintro ⟨he, hF⟩
    exact hF (Finset.mem_map.mpr ⟨u,by simp [he],rfl⟩)
  have hUnique (u : V) (p : Relation.ReflTransGen (deleteArcs G F).Adj v u) : v = u := by
    induction p with
    | refl => rfl
    | tail hp he ih =>
        subst_vars
        exact (hnout _ he).elim
  exact hw (hUnique w hpath)

private theorem indegree_lower {G : Digraph V} [DecidableRel G.Adj] {k : ℕ} (h : IsKArcStrong G k)
    (v w : V) (hw : v ≠ w) :
    k ≤ (Finset.univ.filter (fun u => G.Adj u v)).card := by
  classical
  by_contra! hn
  let f : V ↪ V × V := ⟨fun u => (u,v), fun _ _ h' => congrArg Prod.fst h'⟩
  let F := (Finset.univ.filter (fun u => G.Adj u v)).map f
  have hc : F.card < k := by simpa [F] using hn
  have hpath := h F hc w v
  have hnin (u : V) : ¬ (deleteArcs G F).Adj u v := by
    rintro ⟨he, hF⟩
    exact hF (Finset.mem_map.mpr ⟨u,by simp [he],rfl⟩)
  exact hw (by
    cases hpath with
    | refl => rfl
    | tail _ he => exact (hnin _ he).elim)

private theorem refl_trans_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (h : ∀ a b, r a b → s (f a) (f b)) {x y : α}
    (p : Relation.ReflTransGen r x y) : Relation.ReflTransGen s (f x) (f y) := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih (h _ _ e)

theorem extend_coloring {G : Digraph V} {k : ℕ} (hk : 1 ≤ k)
    (ht : IsTournament G) (h : IsKArcStrong G k) {v : V}
    (hn : ∃ w, v ≠ w)
    (hcol : ∃ col : {u : V // u ≠ v} → {u : V // u ≠ v} → Fin k, ∀ i : Fin k,
      IsStrong ({ Adj := fun u w => G.Adj u.1 w.1 ∧ col u w = i } :
        Digraph {u : V // u ≠ v})) :
    ∃ col : V → V → Fin k, ∀ i : Fin k,
      IsStrong ({ Adj := fun u w => G.Adj u w ∧ col u w = i } : Digraph V) := by
  classical
  rcases hn with ⟨w,hw⟩
  rcases hcol with ⟨col,hcol⟩
  let out := Finset.univ.filter (G.Adj v)
  let incoming := Finset.univ.filter (fun u => G.Adj u v)
  have hout : Fintype.card (Fin k) ≤ Fintype.card ↥out := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact outdegree_lower h v w hw
  have hin : Fintype.card (Fin k) ≤ Fintype.card ↥incoming := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact indegree_lower h v w hw
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le hout
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le hin
  let colorFor {S : Finset V} (e : Fin k ↪ ↥S) (u : V) : Fin k :=
    if h' : ∃ i, (e i : V) = u then Classical.choose h' else ⟨0,by omega⟩
  have hue {S : Finset V} (e : Fin k ↪ ↥S) (i : Fin k) :
      colorFor e (e i : V) = i := by
    have he : ∃ j, (e j : V) = (e i : V) := ⟨i,rfl⟩
    simp only [colorFor,dif_pos he]
    exact e.injective (Subtype.ext (Classical.choose_spec he))
  let full : V → V → Fin k := fun u w =>
    if hu : u = v then colorFor a w
    else if hq : w = v then colorFor b u
    else col ⟨u,hu⟩ ⟨w,hq⟩
  refine ⟨full, fun i x y => ?_⟩
  let A := fun u w : V => G.Adj u w ∧ full u w = i
  have hShow (u w : {u : V // u ≠ v}) : Relation.ReflTransGen A u.1 w.1 := by
    apply refl_trans_map Subtype.val _ (hcol i u w)
    intro p q h'
    exact ⟨h'.1, by simpa [full,p.2,q.2] using h'.2⟩
  have has : G.Adj v (a i : V) := (Finset.mem_filter.mp (a i).2).2
  have hbs : G.Adj (b i : V) v := (Finset.mem_filter.mp (b i).2).2
  have na : (a i : V) ≠ v := by intro e; exact ht.1 v (e ▸ has)
  have nb : (b i : V) ≠ v := by intro e; exact ht.1 v (e ▸ hbs)
  have ea : A v (a i : V) := ⟨has,by simp [full,hue]⟩
  have eb : A (b i : V) v := ⟨hbs,by simp [full,nb,hue]⟩
  change Relation.ReflTransGen A x y
  by_cases hx : x = v <;> by_cases hy : y = v
  · subst x; subst y; exact .refl
  · subst x; exact (Relation.ReflTransGen.single ea).trans (hShow ⟨_,na⟩ ⟨y,hy⟩)
  · subst y; exact .tail (hShow ⟨x,hx⟩ ⟨_,nb⟩) eb
  · exact hShow ⟨x,hx⟩ ⟨y,hy⟩


theorem strong_iff_cut {G : Digraph V} [DecidableRel G.Adj] [DecidableEq V] {k : ℕ} :
    IsKArcStrong G k ↔ ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      k ≤ ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card := by
  classical
  constructor
  · intro h S hn hc
    by_contra! hk
    let F := (S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)
    obtain ⟨a,ha⟩ := hn
    obtain ⟨b,hb⟩ : ∃ b, b ∉ S := by
      by_contra! h'
      exact hc (Finset.eq_univ_of_forall h')
    have hkeep (u v : V) (hu : u ∈ S) (he : (deleteArcs G F).Adj u v) : v ∈ S := by
      by_contra hv
      exact he.2 (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hu,Finset.mem_compl.mpr hv⟩,he.1⟩)
    have hall (w : V) (p : Relation.ReflTransGen (deleteArcs G F).Adj a w) : w ∈ S := by
      induction p with
      | refl => exact ha
      | tail hp he ih => exact hkeep _ _ ih he
    exact hb (hall b (h F hk a b))
  · intro h F hF a b
    by_contra hab
    let S := Finset.univ.filter (Relation.ReflTransGen (deleteArcs G F).Adj a)
    have ha : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
    have hb : b ∉ S := by simpa [S] using hab
    have hs : S ≠ Finset.univ := by
      intro he
      exact hb (he ▸ Finset.mem_univ b)
    have hc := h S ⟨a,ha⟩ hs
    have hsub : (S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2) ⊆ F := by
      rintro ⟨u,v⟩ hm
      obtain ⟨hm, he⟩ := Finset.mem_filter.mp hm
      obtain ⟨hu,hv⟩ := Finset.mem_product.mp hm
      by_contra hv'
      exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hu).2.tail ⟨he,hv'⟩⟩)
    exact (not_lt_of_ge (hc.trans (Finset.card_le_card hsub))) hF

theorem reduces_to_vertex_critical
    (hcrit : ∀ (V : Type) [Fintype V] (G : Digraph V) (k : ℕ), 1 ≤ k →
      IsTournament G → IsKArcStrong G k →
        (∀ v : V, ¬ IsKArcStrong ({ Adj := fun x y => G.Adj x.1 y.1 }
          : Digraph {x : V // x ≠ v}) k) →
        (∃ col : V → V → Fin k, ∀ i : Fin k,
          IsStrong ({ Adj := fun u v => G.Adj u v ∧ col u v = i } : Digraph V))) :
    ∀ (V : Type) [Fintype V] (G : Digraph V) (k : ℕ), 1 ≤ k →
      IsTournament G → IsKArcStrong G k → (∃ col : V → V → Fin k, ∀ i : Fin k,
          IsStrong ({ Adj := fun u v => G.Adj u v ∧ col u v = i } : Digraph V)) := by
  classical
  have h (n : ℕ) : ∀ (V : Type) [Fintype V] (G : Digraph V) (k : ℕ),
      Fintype.card V = n → 1 ≤ k → IsTournament G → IsKArcStrong G k →
        (∃ col : V → V → Fin k, ∀ i : Fin k,
          IsStrong ({ Adj := fun u v => G.Adj u v ∧ col u v = i } : Digraph V)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ G k hcard hk ht hs
      by_cases hV : Subsingleton V
      · refine ⟨fun _ _ => ⟨0,by omega⟩, ?_⟩
        intro i a b
        have he : a = b := hV.elim a b
        subst b
        exact .refl
      by_cases hc : ∃ v : V, IsKArcStrong
        ({Adj := fun x y => G.Adj x.1 y.1} : Digraph {x : V // x ≠ v}) k
      · obtain ⟨v,hv⟩ := hc
        let W := {x : V // x ≠ v}
        let D : Digraph W := ⟨fun x y => G.Adj x.1 y.1⟩
        have hw : ∃ w : V, v ≠ w := by
          by_contra! he
          exact hV ⟨fun x y => (he x).symm.trans (he y)⟩
        have hW : Fintype.card W < n := by
          rw [← hcard]
          exact Fintype.card_subtype_lt (p := fun x => x ≠ v) (x := v) (by simp)
        have htD : IsTournament D := by
          refine ⟨fun x => ht.1 x.1, ?_⟩
          intro x y hxy
          exact ht.2 x.1 y.1 (fun he => hxy (Subtype.ext he))
        have hsmall := ih (Fintype.card W) hW W D k rfl hk htD hv
        exact extend_coloring hk ht hs hw hsmall
      · push Not at hc
        exact hcrit V G k hk ht hs hc
  intro V _ G k hk ht hs
  exact h (Fintype.card V) V G k rfl hk ht hs


private theorem arc_count_formula {G : Digraph V} [DecidableRel G.Adj] [DecidableEq V]
    (ht : IsTournament G) (S : Finset V) :
    2 * (∑ v ∈ S, (Finset.univ.filter (G.Adj v)).card) + S.card =
      S.card * S.card + 2 * ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card := by
  classical
  let I := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
  let E := (S ×ˢ (Finset.univ : Finset V)).filter (fun p => G.Adj p.1 p.2)
  let O := (S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)
  let R := I.map (Equiv.prodComm V V).toEmbedding
  let D := S.map (⟨fun p => (p,p),fun _ _ h => congrArg Prod.fst h⟩ : V ↪ V × V)
  have hI (p : V × V) : p ∈ I ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2 := by
    simp [I,and_assoc]
  have hR (p : V × V) : p ∈ R ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.2 p.1 := by
    rcases p with ⟨v,w⟩
    simp [R,I,and_assoc,and_comm]
  have hD (p : V × V) : p ∈ D ↔ p.1 ∈ S ∧ p.1 = p.2 := by
    rcases p with ⟨u,v⟩
    simp only [D,Finset.mem_map]
    constructor
    · rintro ⟨x,hx,rfl,rfl⟩
      exact ⟨hx,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨u,h,rfl⟩
  have hIR : Disjoint I R := by
    rw [Finset.disjoint_left]
    intro p hi hr
    have he := ((hI p).mp hi).2.2
    have hn : p.1 ≠ p.2 := by intro h; exact ht.1 _ (h ▸ he)
    exact (ht.2 _ _ hn).mp he ((hR p).mp hr).2.2
  have hIRD : Disjoint (I ∪ R) D := by
    rw [Finset.disjoint_left]
    intro p hr hd
    have he := ((hD p).mp hd).2
    rcases Finset.mem_union.mp hr with h | h
    · exact ht.1 _ (he ▸ ((hI p).mp h).2.2)
    · exact ht.1 _ (he ▸ ((hR p).mp h).2.2)
  have hU : (I ∪ R) ∪ D = S ×ˢ S := by
    ext p
    simp only [Finset.mem_union,hI,hR,hD,Finset.mem_product]
    by_cases h : p.1 = p.2
    · simp [h,ht.1]
    · have h' := ht.2 p.1 p.2 h
      tauto
  have hnI : 2 * I.card + S.card = S.card*S.card := by
    have h := congrArg Finset.card hU
    rw [Finset.card_union_of_disjoint hIRD, Finset.card_union_of_disjoint hIR,
      Finset.card_product] at h
    simp only [D,R,Finset.card_map] at h
    omega
  have hE : E = I ∪ O := by
    ext p
    simp only [E,O,hI,Finset.mem_union,Finset.mem_filter,Finset.mem_product,
      Finset.mem_univ,and_true,Finset.mem_compl, and_assoc]
    tauto
  have hIO : Disjoint I O := by
    rw [Finset.disjoint_left]
    intro p hi ho
    have he := (Finset.mem_product.mp (Finset.mem_filter.mp ho).1).2
    exact (Finset.mem_compl.mp he) ((hI p).mp hi).2.1
  have hSum : E.card = ∑ v ∈ S, (Finset.univ.filter (G.Adj v)).card := by
    let T : Finset (Σ _ : V, V) := S.sigma (fun v => Finset.univ.filter (G.Adj v))
    have he : T.map (Equiv.sigmaEquivProd V V).toEmbedding = E := by
      ext ⟨v,w⟩
      simp [T,E,Equiv.sigmaEquivProd]
    rw [← he,Finset.card_map,Finset.card_sigma]
  rw [hE,Finset.card_union_of_disjoint hIO] at hSum
  change _ = S.card * S.card + 2 * O.card
  omega

private theorem cut_small_side {G : Digraph V} [DecidableRel G.Adj] [DecidableEq V] {k : ℕ}
    (ht : IsTournament G) (hout : ∀ v, k ≤ (Finset.univ.filter (G.Adj v)).card)
    (S : Finset V) (hn : S.Nonempty) (hsmall : S.card ≤ 2*k) :
    k ≤ ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card := by
  classical
  have hsum := Finset.sum_le_sum (s := S) (fun v _ => hout v)
  simp only [Finset.sum_const, smul_eq_mul] at hsum
  have hcount := arc_count_formula ht S
  generalize hS : S.card = n at *
  have hpos : 1 ≤ n := hS ▸ Finset.one_le_card.mpr hn
  zify at hsum hcount hsmall hpos ⊢
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ n - 1 by omega)
    (show (0 : ℤ) ≤ 2 * k - n by omega)]

theorem semidegree_implies_arcstrong_at_small_order {G : Digraph V} [DecidableRel G.Adj]
    [DecidableEq V] {k : ℕ} (ht : IsTournament G)
    (hout : ∀ v, k ≤ (Finset.univ.filter (G.Adj v)).card)
    (hin : ∀ v, k ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (hsize : Fintype.card V ≤ 4*k+1) : IsKArcStrong G k := by
  classical
  apply strong_iff_cut.mpr
  intro S hn hne
  by_cases hsmall : S.card ≤ 2*k
  · exact cut_small_side ht hout S hn hsmall
  let R : Digraph V := ⟨fun u v => G.Adj v u⟩
  let _ : DecidableRel R.Adj := fun u v => inferInstanceAs (Decidable (G.Adj v u))
  have htR : IsTournament R :=
    ⟨ht.1, fun u v h => ht.2 v u h.symm⟩
  have hnR : (Sᶜ : Finset V).Nonempty := by
    by_contra! h
    exact hne ((Finset.compl_eq_empty_iff S).mp h)
  have hcr : (Sᶜ : Finset V).card ≤ 2*k := by
    have hcard := Finset.card_add_card_compl S
    omega
  have he : (((Sᶜ : Finset V) ×ˢ S).filter (fun p => R.Adj p.1 p.2)).map
        (Equiv.prodComm V V).toEmbedding =
      ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)) := by
    ext ⟨u,v⟩
    simp [R,and_comm,and_assoc]
  rw [← he,Finset.card_map]
  simpa only [compl_compl] using cut_small_side htR hin Sᶜ hnR hcr


theorem dense_critical_has_tight_neighbor {G : Digraph V} [DecidableRel G.Adj] [DecidableEq V]
    {k : ℕ} (ht : IsTournament G) (hs : IsKArcStrong G k)
    (hsize : Fintype.card V ≤ 4*k+2) (hnt : Nontrivial V)
    {v : V}
    (hc : ¬ IsKArcStrong ({ Adj := fun x y => G.Adj x.1 y.1 } :
      Digraph {x : V // x ≠ v}) k) :
    ∃ u : V,
      (G.Adj u v ∧ (Finset.univ.filter (G.Adj u)).card = k) ∨
      (G.Adj v u ∧ (Finset.univ.filter (fun x => G.Adj x u)).card = k) := by
  classical
  let W := {x : V // x ≠ v}
  let D : Digraph W := ⟨fun x y => G.Adj x.1 y.1⟩
  let _ : DecidableRel D.Adj := fun x y => inferInstanceAs (Decidable (G.Adj x.1 y.1))
  have htD : IsTournament D := ⟨fun x => ht.1 x.1,
    fun x y he => ht.2 x.1 y.1 (fun h => he (Subtype.ext h))⟩
  have hW : Fintype.card W ≤ 4*k+1 := by
    have h := Fintype.card_subtype_lt (p := fun x : V => x ≠ v) (x := v) (by simp)
    change Fintype.card W < Fintype.card V at h
    omega
  let emb : W ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have hmap (p : V → Prop) [DecidablePred p] :
      ((Finset.univ.filter fun x : W => p x.1).map emb) =
        (Finset.univ.filter p).erase v := by
    ext x
    simp [emb,Finset.mem_map,W,and_comm]
  have hbound (p : V → Prop) [DecidablePred p] (hlo : k ≤ (Finset.univ.filter p).card)
      (hno : p v → (Finset.univ.filter p).card ≠ k) :
      k ≤ (Finset.univ.filter fun x : W => p x.1).card := by
    rw [← Finset.card_map emb, hmap]
    by_cases hp : p v
    · have hmem : v ∈ Finset.univ.filter p := by simp [hp]
      have hx := Finset.card_erase_add_one hmem
      have hn := hno hp
      omega
    · rw [Finset.erase_eq_of_notMem (by simpa using hp)]
      exact hlo
  by_contra! hn
  apply hc
  apply semidegree_implies_arcstrong_at_small_order htD _ _ hW
  · intro u
    have ⟨w,hw⟩ := exists_ne u.1
    have hlo := outdegree_lower hs u.1 w hw.symm
    exact hbound (G.Adj u.1) hlo (fun he hk => (hn u.1).1 he hk)
  · intro u
    have ⟨w,hw⟩ := exists_ne u.1
    have hlo := indegree_lower hs u.1 w hw.symm
    exact hbound (fun x => G.Adj x u.1) hlo (fun he hk => (hn u.1).2 he hk)

/-- The compact-order case, with a degree-tight neighbor for each deleted vertex. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ),
    1 ≤ k → IsTournament G → IsKArcStrong G k → Fintype.card V ≤ 4*k+2 →
    (∀ v : V, ∃ u : V,
      (G.Adj u v ∧ (Finset.univ.filter (G.Adj u)).card = k) ∨
      (G.Adj v u ∧ (Finset.univ.filter (fun x => G.Adj x u)).card = k)) →
    ∃ col : V → V → Fin k, ∀ i : Fin k,
      IsStrong ({ Adj := fun u v => G.Adj u v ∧ col u v = i } : Digraph V)

/-- The larger-order case, where every deleted tournament fails k-arc-strength. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V) (k : ℕ),
    1 ≤ k → IsTournament G → IsKArcStrong G k → 4*k+2 < Fintype.card V →
    (∀ v : V, ¬ IsKArcStrong ({ Adj := fun x y => G.Adj x.1 y.1 }
      : Digraph {x : V // x ≠ v}) k) →
    ∃ col : V → V → Fin k, ∀ i : Fin k,
      IsStrong ({ Adj := fun u v => G.Adj u v ∧ col u v = i } : Digraph V)

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs.main := by
  intro h1 h2
  apply reduces_to_vertex_critical
  intro V _ G k hk ht hs hv
  classical
  by_cases hV : Nontrivial V
  · by_cases hn : Fintype.card V ≤ 4*k+2
    · exact h1 V G k hk ht hs hn (fun v => dense_critical_has_tight_neighbor ht hs hn hV (hv v))
    · exact h2 V G k hk ht hs (Nat.lt_of_not_ge hn) hv
  · have hsub := not_nontrivial_iff_subsingleton.mp hV
    refine ⟨fun _ _ => ⟨0, by omega⟩, ?_⟩
    intro i a b
    have he : a = b := hsub.elim a b
    subst b
    exact .refl

end OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R2
