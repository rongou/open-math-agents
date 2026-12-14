import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1

/-!
The sharp rectangle estimate adapts the greedy selection proof of Theorem D by
claude-fable-5-2 in the locally checked 713(i) solution. It selects
branch vertices. For high-degree rows, Cauchy–Schwarz uses only the column
part. A physical vertex occurring on both sides of an edge link is handled
by first passing to an independent set of branch indices.
-/

open SimpleGraph Finset Filter
open scoped Classical Topology

namespace E713Rect

private lemma a_symm {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) :
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    a G u x = a G x u := by
  intro a
  unfold a; simp [G.adj_comm]

private lemma a_nonneg {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) :
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    0 ≤ a G u x := by
  intro a
  unfold a; split_ifs <;> norm_num

private lemma a_le_one {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) :
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    a G u x ≤ 1 := by
  intro a
  unfold a; split_ifs <;> norm_num

private lemma a_sq {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) :
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    a G u x * a G u x = a G u x := by
  intro a
  unfold a; split_ifs <;> norm_num

set_option maxHeartbeats 1500000 in
private lemma c_eq_cod {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) :
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    let c {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℝ := ∑ x, a G u x * a G v x
    let cod {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℕ := (G.neighborFinset u ∩ G.neighborFinset v).card
    c G u v = cod G u v := by
  intro a c cod
  unfold c cod a
  rw [card_eq_sum_ones, Nat.cast_sum, ← sum_filter_add_sum_filter_not univ (fun x => x ∈ G.neighborFinset u ∩ G.neighborFinset v)]
  have h1 : ∀ x ∈ univ.filter (fun x => x ∈ G.neighborFinset u ∩ G.neighborFinset v),
      (if G.Adj u x then (1:ℝ) else 0) * (if G.Adj v x then 1 else 0) = 1 := by
    intro x hx
    have := (mem_filter.mp hx).2
    simp only [mem_inter, mem_neighborFinset] at this
    simp [this.1, this.2]
  have h2 : ∀ x ∈ univ.filter (fun x => ¬ x ∈ G.neighborFinset u ∩ G.neighborFinset v),
      (if G.Adj u x then (1:ℝ) else 0) * (if G.Adj v x then 1 else 0) = 0 := by
    intro x hx
    have := (mem_filter.mp hx).2
    simp only [mem_inter, mem_neighborFinset, not_and] at this
    by_cases h : G.Adj u x
    · simp [this h]
    · simp [h]
  rw [sum_congr rfl h1, sum_congr rfl h2]
  simp only [sum_const, mul_one, mul_zero, add_zero, nsmul_eq_mul, Nat.cast_one]
  congr 2
  ext x
  simp

private lemma d_nonneg {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) :
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    let d {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) : ℝ := ∑ u, a G u x
    0 ≤ d G x := by
  intro a d
  exact sum_nonneg (fun u _ => a_nonneg G u x)

private lemma c_self {V : Type} [Fintype V] (G : SimpleGraph V) (u : V) :
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    let c {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℝ := ∑ x, a G u x * a G v x
    let d {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) : ℝ := ∑ u, a G u x
    c G u u = d G u := by
  intro a c d
  unfold c d
  exact sum_congr rfl (fun x _ => by rw [a_sq, a_symm])

private lemma d_eq_degree {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) :
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    let d {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) : ℝ := ∑ u, a G u x
    d G x = G.degree x := by
  intro a d
  let cod {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℕ := (G.neighborFinset u ∩ G.neighborFinset v).card
  have self := c_self G x
  have cast := c_eq_cod G x x
  have eq := self.symm.trans cast
  change d G x = ((G.neighborFinset x ∩ G.neighborFinset x).card : ℝ) at eq
  simpa only [inter_self,card_neighborFinset_eq_degree] using eq

private lemma turan_edges {W : Type} [Fintype W] (H : SimpleGraph W) (r : ℕ) (hH : H.CliqueFree (r+2)) :
    2 * (r+1) * H.edgeFinset.card ≤ r * (Fintype.card W)^2 := by
  have h1 : (⊤ : SimpleGraph (Fin (r+2))).Free H := by
    rw [← cliqueFree_iff_top_free]; simpa using hH
  have h2 := card_edgeFinset_le_extremalNumber h1
  rw [extremalNumber_top] at h2
  have h3 := @mul_card_edgeFinset_turanGraph_le (Fintype.card W) (r+1)
  simp only [Nat.add_sub_cancel] at h3
  have h4 : Fintype.card (Fin (r + 2)) - 1 = r + 1 := by simp
  rw [h4] at h2
  calc 2 * (r+1) * H.edgeFinset.card
      ≤ 2 * (r+1) * (turanGraph (Fintype.card W) (r+1)).edgeFinset.card := Nat.mul_le_mul_left _ h2
    _ ≤ r * (Fintype.card W)^2 := h3

private lemma turan_adj_pairs {V : Type} [Fintype V] (Q : SimpleGraph V) (r : ℕ) (hQ : Q.CliqueFree (r+2)) (S : Finset V) :
    (r+1) * ((S ×ˢ S).filter (fun p => Q.Adj p.1 p.2)).card ≤ r * S.card^2 := by
  let H : SimpleGraph S := Q.comap (Function.Embedding.subtype (fun x => x ∈ S))
  have hH : H.CliqueFree (r+2) := CliqueFree.comap (isContained_iff_exists_le_comap.mpr ⟨Function.Embedding.subtype _, le_rfl⟩) hQ
  have h1 := turan_edges H r hH
  have h2 := H.sum_degrees_eq_twice_card_edges
  have h3 : ∀ u : S, H.degree u = (S.filter (fun v => Q.Adj u v)).card := by
    intro u
    rw [← card_neighborFinset_eq_degree, ← card_map (Function.Embedding.subtype (fun x => x ∈ S))]
    congr 1
    ext x
    simp only [Finset.mem_map, mem_neighborFinset, Function.Embedding.coe_subtype, mem_filter]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨⟨x, hx⟩, hy, rfl⟩
  have h4 : ((S ×ˢ S).filter (fun p => Q.Adj p.1 p.2)).card = ∑ u : S, H.degree u := by
    rw [card_filter, sum_product, ← sum_coe_sort S]
    refine sum_congr rfl (fun u _ => ?_)
    rw [h3 u, card_filter]
  rw [h4, h2]
  simp only [Fintype.card_coe] at h1
  calc (r+1) * (2 * H.edgeFinset.card) = 2 * (r+1) * H.edgeFinset.card := by ring
    _ ≤ r * S.card^2 := h1

private lemma turan_pairs {V : Type} [Fintype V] (Q : SimpleGraph V) (r : ℕ) (hr : 2 ≤ r) (hQ : Q.CliqueFree r) (S : Finset V) :
    (S.card:ℝ)^2 ≤ ((r:ℝ)-1) * (((S ×ˢ S).filter (fun p => ¬ Q.Adj p.1 p.2)).card : ℝ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [add_comm] at hQ
  have h1 := turan_adj_pairs Q r hQ S
  have h2 := card_filter_add_card_filter_not (s := S ×ˢ S) (fun p => Q.Adj p.1 p.2)
  rw [card_product] at h2
  have h1' : ((r:ℝ)+1) * (((S ×ˢ S).filter (fun p => Q.Adj p.1 p.2)).card : ℝ) ≤ r * (S.card:ℝ)^2 := by
    exact_mod_cast h1
  have h2' : (((S ×ˢ S).filter (fun p => Q.Adj p.1 p.2)).card : ℝ)
      + (((S ×ˢ S).filter (fun p => ¬ Q.Adj p.1 p.2)).card : ℝ) = (S.card:ℝ) * S.card := by
    exact_mod_cast h2
  push_cast
  nlinarith

private lemma emb {V : Type} [Fintype V] (G : SimpleGraph V) (r t : ℕ) (f : Fin r → V) (hf : Function.Injective f) (g : {p : Fin r × Fin r // p.1 < p.2} × Fin t → V) (hg : Function.Injective g) (h1 : ∀ p k, G.Adj (f p.1.1) (g (p,k))) (h2 : ∀ p k, G.Adj (f p.1.2) (g (p,k))) (hfg : ∀ i x, f i ≠ g x) :
    let Kfat (r t : ℕ) : SimpleGraph (Fin r ⊕ ({p : Fin r × Fin r // p.1 < p.2} × Fin t)) :=
      SimpleGraph.fromRel (fun u v => ∃ i p k, u = Sum.inl i ∧ v = Sum.inr (p,k) ∧ (i = p.1.1 ∨ i = p.1.2))
    Kfat r t ⊑ G := by
  intro Kfat
  have edge : ∀ (i : Fin r) (p : {p : Fin r × Fin r // p.1 < p.2}) (k : Fin t),
      (i = p.1.1 ∨ i = p.1.2) → G.Adj (f i) (g (p,k)) := by
    rintro i p k (rfl | rfl)
    · exact h1 p k
    · exact h2 p k
  refine ⟨⟨⟨Sum.elim f g, ?_⟩, ?_⟩⟩
  · intro u v huv
    rw [SimpleGraph.fromRel_adj] at huv
    obtain ⟨_, h | h⟩ := huv
    · obtain ⟨i, p, k, rfl, rfl, hi⟩ := h
      exact edge i p k hi
    · obtain ⟨i, p, k, rfl, rfl, hi⟩ := h
      exact (edge i p k hi).symm
  · rintro (i|x) (j|y) h
    · change f i = f j at h
      exact congrArg _ (hf h)
    · change f i = g y at h
      exact (hfg i y h).elim
    · change g x = f j at h
      exact (hfg j x h.symm).elim
    · change g x = g y at h
      exact congrArg _ (hg h)

set_option maxHeartbeats 1500000 in
private lemma heavy_cliqueFree {V : Type} [Fintype V] (G : SimpleGraph V) (r t : ℕ) :
    let Kfat (r t : ℕ) : SimpleGraph (Fin r ⊕ ({p : Fin r × Fin r // p.1 < p.2} × Fin t)) :=
      SimpleGraph.fromRel (fun u v => ∃ i p k, u = Sum.inl i ∧ v = Sum.inr (p,k) ∧ (i = p.1.1 ∨ i = p.1.2))
    let cod {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℕ := (G.neighborFinset u ∩ G.neighborFinset v).card
    let heavy {V : Type} [Fintype V] (G : SimpleGraph V) (K : ℕ) : SimpleGraph V := {
      Adj u v := u ≠ v ∧ K ≤ cod G u v
      symm := ⟨fun u v h => ⟨h.1.symm, by unfold cod at *; rw [inter_comm]; exact h.2⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
    ∀ (hfree : (Kfat r t).Free G),
    (heavy G (r + r*r*t)).CliqueFree r := by
  intro Kfat cod heavy hfree
  intro s hs
  apply hfree
  obtain ⟨hcl, hcard⟩ := hs
  let e : Fin r ≃ s := (s.equivFinOfCardEq hcard).symm
  let f : Fin r → V := fun i => (e i : V)
  have hf : Function.Injective f := fun i j h => e.injective (Subtype.ext h)
  have hmem : ∀ i, f i ∈ s := fun i => (e i).2
  have hheavy : ∀ i j, i ≠ j → r + r*r*t ≤ cod G (f i) (f j) := by
    intro i j hij
    exact (hcl (mem_coe.mpr (hmem i)) (mem_coe.mpr (hmem j)) (fun h => hij (hf h))).2
  let τ : {p : Fin r × Fin r // p.1 < p.2} × Fin t → Finset V := fun x =>
    (G.neighborFinset (f x.1.1.1) ∩ G.neighborFinset (f x.1.1.2)) \ univ.image f
  have hτ : ∀ x, r*r*t ≤ (τ x).card := by
    intro x
    have h1 := hheavy x.1.1.1 x.1.1.2 (ne_of_lt x.1.2)
    have h2 : (univ.image f).card ≤ r := by
      calc (univ.image f).card ≤ (univ : Finset (Fin r)).card := card_image_le
        _ = r := by simp
    have h3 := le_card_sdiff (univ.image f)
      (G.neighborFinset (f x.1.1.1) ∩ G.neighborFinset (f x.1.1.2))
    unfold cod at h1
    change r*r*t ≤ ((G.neighborFinset (f x.1.1.1) ∩ G.neighborFinset (f x.1.1.2)) \ univ.image f).card
    omega
  have hidx : Fintype.card ({p : Fin r × Fin r // p.1 < p.2} × Fin t) ≤ r*r*t := by
    rw [Fintype.card_prod, Fintype.card_fin]
    apply Nat.mul_le_mul_right
    calc Fintype.card {p : Fin r × Fin r // p.1 < p.2} ≤ Fintype.card (Fin r × Fin r) :=
          Fintype.card_subtype_le _
      _ = r*r := by simp
  obtain ⟨g, hg, hgm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective τ).mp (by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · calc S.card ≤ Fintype.card _ := card_le_univ S
        _ ≤ r*r*t := hidx
        _ ≤ (τ x).card := hτ x
        _ ≤ _ := card_le_card (subset_biUnion_of_mem τ hx))
  have hgm' : ∀ x, (G.Adj (f x.1.1.1) (g x) ∧ G.Adj (f x.1.1.2) (g x)) ∧ g x ∉ univ.image f := by
    intro x
    have h := hgm x
    change g x ∈ (G.neighborFinset (f x.1.1.1) ∩ G.neighborFinset (f x.1.1.2)) \ univ.image f at h
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
    obtain ⟨h3, h4⟩ := Finset.mem_inter.mp h1
    exact ⟨⟨(G.mem_neighborFinset _ _).mp h3, (G.mem_neighborFinset _ _).mp h4⟩, h2⟩
  refine emb G r t f hf g hg (fun p k => (hgm' (p,k)).1.1) (fun p k => (hgm' (p,k)).1.2) ?_
  intro i x h
  exact (hgm' x).2 (mem_image.mpr ⟨i, mem_univ _, h⟩)

set_option maxHeartbeats 1500000 in
private lemma good_contained {V : Type} [Fintype V] (G : SimpleGraph V) (r t : ℕ) (L : ℝ) (M : Finset V) (hM : M.card = r) :
    let Kfat (r t : ℕ) : SimpleGraph (Fin r ⊕ ({p : Fin r × Fin r // p.1 < p.2} × Fin t)) :=
      SimpleGraph.fromRel (fun u v => ∃ i p k, u = Sum.inl i ∧ v = Sum.inr (p,k) ∧ (i = p.1.1 ∨ i = p.1.2))
    let cod {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℕ := (G.neighborFinset u ∩ G.neighborFinset v).card
    let Good {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) (L : ℝ) (M : Finset V) : Prop :=
      (∀ u ∈ M, ∀ v ∈ M, ¬ G.Adj u v) ∧
      (∀ u ∈ M, ∀ v ∈ M, u ≠ v → t ≤ cod G u v ∧ (cod G u v : ℝ) < L) ∧
      (∀ x, ∀ p ∈ M, ∀ q ∈ M, ∀ s ∈ M, p ≠ q → p ≠ s → q ≠ s → G.Adj x p → G.Adj x q → G.Adj x s → False)
    ∀ (hg : Good G t L M),
    Kfat r t ⊑ G := by
  intro Kfat cod Good hg
  obtain ⟨ind, hv, priv⟩ := hg
  let e : Fin r ≃ M := (M.equivFinOfCardEq hM).symm
  let f : Fin r → V := fun i => (e i : V)
  have hf : Function.Injective f := fun i j h => e.injective (Subtype.ext h)
  have hmem : ∀ i, f i ∈ M := fun i => (e i).2
  have priv' : ∀ x (i j k : Fin r), i ≠ j → i ≠ k → j ≠ k →
      G.Adj x (f i) → G.Adj x (f j) → G.Adj x (f k) → False := by
    intro x i j k hij hik hjk
    exact priv x (f i) (hmem i) (f j) (hmem j) (f k) (hmem k) (hf.ne hij) (hf.ne hik) (hf.ne hjk)
  let X : {p : Fin r × Fin r // p.1 < p.2} → Finset V := fun p =>
    G.neighborFinset (f p.1.1) ∩ G.neighborFinset (f p.1.2)
  have hX : ∀ p x, x ∈ X p ↔ G.Adj (f p.1.1) x ∧ G.Adj (f p.1.2) x := by
    intro p x
    change x ∈ G.neighborFinset (f p.1.1) ∩ G.neighborFinset (f p.1.2) ↔ _
    rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
  have hcard : ∀ p, t ≤ (X p).card := by
    intro p
    exact (hv (f p.1.1) (hmem _) (f p.1.2) (hmem _) (hf.ne (ne_of_lt p.2))).1
  have key : ∀ (p p' : {p : Fin r × Fin r // p.1 < p.2}) (x : V), p ≠ p' → x ∈ X p → x ∈ X p' → False := by
    intro p p' x hne hx hx'
    obtain ⟨ha, hb⟩ := (hX p x).mp hx
    obtain ⟨ha', hb'⟩ := (hX p' x).mp hx'
    by_cases h1 : p.1.1 = p'.1.1
    · have h2 : p.1.2 ≠ p'.1.2 := fun h => hne (Subtype.ext (Prod.ext h1 h))
      exact priv' x p.1.1 p.1.2 p'.1.2 (ne_of_lt p.2) (by rw [h1]; exact ne_of_lt p'.2) h2
        ha.symm hb.symm hb'.symm
    · by_cases h3 : p.1.2 = p'.1.1
      · have h4 : p.1.2 < p'.1.2 := by rw [h3]; exact p'.2
        exact priv' x p.1.1 p.1.2 p'.1.2 (ne_of_lt p.2) (ne_of_lt (lt_trans p.2 h4)) (ne_of_lt h4)
          ha.symm hb.symm hb'.symm
      · exact priv' x p.1.1 p.1.2 p'.1.1 (ne_of_lt p.2) h1 h3 ha.symm hb.symm ha'.symm
  have hemb : ∀ p, Nonempty (Fin t ↪ X p) := by
    intro p
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hcard p
  have h : ∀ p, Fin t ↪ X p := fun p => (hemb p).some
  let g : {p : Fin r × Fin r // p.1 < p.2} × Fin t → V := fun x => (h x.1 x.2 : V)
  have hgm : ∀ p k, g (p,k) ∈ X p := fun p k => (h p k).2
  have hginj : Function.Injective g := by
    rintro ⟨p, k⟩ ⟨p', k'⟩ heq
    have hp : p = p' := by
      by_contra hne
      have h1 := hgm p k
      have h2 := hgm p' k'
      rw [← heq] at h2
      exact key p p' _ hne h1 h2
    subst hp
    have hk : h p k = h p k' := Subtype.ext heq
    rw [(h p).injective hk]
  refine emb G r t f hf g hginj (fun p k => ((hX p _).mp (hgm p k)).1)
    (fun p k => ((hX p _).mp (hgm p k)).2) ?_
  rintro i ⟨p, k⟩ heq
  have hadj := ((hX p _).mp (hgm p k)).1
  rw [← heq] at hadj
  exact ind _ (hmem _) _ (hmem i) hadj

private lemma cod_comm {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) :
    let cod {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℕ := (G.neighborFinset u ∩ G.neighborFinset v).card
    cod G u v = cod G v u := by
  intro cod
  unfold cod; rw [inter_comm]

private lemma card_nbr_le {V : Type} [Fintype V] (G : SimpleGraph V) (δ : ℝ) :
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    let d {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) : ℝ := ∑ u, a G u x
    ∀ (hδ : ∀ v, d G v ≤ δ) (x : V),
    ((G.neighborFinset x).card : ℝ) ≤ δ := by
  intro a d hδ x
  have h := hδ x
  have eq : d G x = (G.degree x : ℝ) := d_eq_degree G x
  rw [eq] at h
  rwa [card_neighborFinset_eq_degree]

set_option maxHeartbeats 1500000 in
private lemma card_bad_le {V : Type} [Fintype V] (G : SimpleGraph V) (L δ : ℝ) (h0 : 0 ≤ δ) :
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    let d {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) : ℝ := ∑ u, a G u x
    let cod {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℕ := (G.neighborFinset u ∩ G.neighborFinset v).card
    let bad {V : Type} [Fintype V] (G : SimpleGraph V) (M : Finset V) (v : V) : Finset V :=
      G.neighborFinset v ∪ M.biUnion (fun u =>
        (G.neighborFinset u ∩ G.neighborFinset v).biUnion (fun x => G.neighborFinset x))
    ∀ (hδ : ∀ v, d G v ≤ δ) (M : Finset V) (v : V) (hc : ∀ u ∈ M, (cod G u v : ℝ) ≤ L),
    ((bad G M v).card : ℝ) ≤ (1 + M.card * L) * δ := by
  intro a d cod bad hδ M v hc
  have h1 : ∀ u ∈ M, (((G.neighborFinset u ∩ G.neighborFinset v).biUnion
      (fun x => G.neighborFinset x)).card : ℝ) ≤ L * δ := by
    intro u hu
    have e1 : (((G.neighborFinset u ∩ G.neighborFinset v).biUnion
        (fun x => G.neighborFinset x)).card : ℝ) ≤
        ∑ x ∈ G.neighborFinset u ∩ G.neighborFinset v, ((G.neighborFinset x).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := G.neighborFinset u ∩ G.neighborFinset v)
        (t := fun x => G.neighborFinset x))
    have e2 : ∑ x ∈ G.neighborFinset u ∩ G.neighborFinset v, ((G.neighborFinset x).card : ℝ) ≤
        ∑ _x ∈ G.neighborFinset u ∩ G.neighborFinset v, δ :=
      sum_le_sum (fun x _ => card_nbr_le G δ hδ x)
    have e3 : ∑ _x ∈ G.neighborFinset u ∩ G.neighborFinset v, δ = (cod G u v : ℝ) * δ := by
      rw [sum_const, nsmul_eq_mul] <;> rfl
    have e4 : (cod G u v : ℝ) * δ ≤ L * δ := mul_le_mul_of_nonneg_right (hc u hu) h0
    linarith
  have h2 : ((M.biUnion (fun u => (G.neighborFinset u ∩ G.neighborFinset v).biUnion
      (fun x => G.neighborFinset x))).card : ℝ) ≤ M.card * (L * δ) := by
    have e1 : ((M.biUnion (fun u => (G.neighborFinset u ∩ G.neighborFinset v).biUnion
        (fun x => G.neighborFinset x))).card : ℝ) ≤
        ∑ u ∈ M, (((G.neighborFinset u ∩ G.neighborFinset v).biUnion
          (fun x => G.neighborFinset x)).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := M)
        (t := fun u => (G.neighborFinset u ∩ G.neighborFinset v).biUnion
          (fun x => G.neighborFinset x)))
    have e2 := sum_le_sum h1
    have e3 : ∑ _u ∈ M, L * δ = M.card * (L * δ) := by rw [sum_const, nsmul_eq_mul]
    linarith
  have h3 := card_nbr_le G δ hδ v
  have h4 : ((bad G M v).card : ℝ) ≤ ((G.neighborFinset v).card : ℝ) +
      ((M.biUnion (fun u => (G.neighborFinset u ∩ G.neighborFinset v).biUnion
        (fun x => G.neighborFinset x))).card : ℝ) := by
    unfold bad
    exact_mod_cast card_union_le _ _
  have h5 : (1 + (M.card:ℝ) * L) * δ = δ + M.card * (L * δ) := by ring
  linarith

private lemma pair_cases {V : Type} (M : Finset V) (p q w v : V) (hp : p = w ∨ p = v ∨ p ∈ M) (hq : q = w ∨ q = v ∨ q ∈ M) :
    (p ∈ insert w M ∧ q ∈ insert w M) ∨ (p ∈ insert v M ∧ q ∈ insert v M) ∨
          (p = w ∧ q = v) ∨ (p = v ∧ q = w) := by
  rcases hp with h | h | h <;> rcases hq with h' | h' | h' <;> simp [h, h']

private lemma triple_cases {V : Type} (M : Finset V) (p q s w v : V) (hp : p = w ∨ p = v ∨ p ∈ M) (hq : q = w ∨ q = v ∨ q ∈ M) (hs : s = w ∨ s = v ∨ s ∈ M) (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) :
    (p ∈ insert w M ∧ q ∈ insert w M ∧ s ∈ insert w M) ∨
        (p ∈ insert v M ∧ q ∈ insert v M ∧ s ∈ insert v M) ∨
        ∃ u ∈ M, ∀ P : V → Prop, P p → P q → P s → P u ∧ P v ∧ P w := by
  let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
  rcases hp with h | h | h <;> rcases hq with h' | h' | h' <;> rcases hs with h'' | h'' | h'' <;>
    first
    | exact absurd (h.trans h'.symm) hpq
    | exact absurd (h.trans h''.symm) hps
    | exact absurd (h'.trans h''.symm) hqs
    | (refine Or.inl ⟨?_, ?_, ?_⟩ <;> (simp [h, h', h'']; done))
    | (refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩) <;> (simp [h, h', h'']; done))
    | (refine Or.inr (Or.inr ⟨s, h'', fun P a b e => ⟨e, ?_, ?_⟩⟩) <;>
        first | (rw [← h]; exact a) | (rw [← h']; exact b))
    | (refine Or.inr (Or.inr ⟨q, h', fun P a b e => ⟨b, ?_, ?_⟩⟩) <;>
        first | (rw [← h]; exact a) | (rw [← h'']; exact e))
    | (refine Or.inr (Or.inr ⟨p, h, fun P a b e => ⟨a, ?_, ?_⟩⟩) <;>
        first | (rw [← h']; exact b) | (rw [← h'']; exact e))

set_option maxHeartbeats 1500000 in
private lemma step {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) (L δ : ℝ) (h0 : 0 ≤ δ) :
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    let d {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) : ℝ := ∑ u, a G u x
    let cod {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℕ := (G.neighborFinset u ∩ G.neighborFinset v).card
    let Good {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) (L : ℝ) (M : Finset V) : Prop :=
      (∀ u ∈ M, ∀ v ∈ M, ¬ G.Adj u v) ∧
      (∀ u ∈ M, ∀ v ∈ M, u ≠ v → t ≤ cod G u v ∧ (cod G u v : ℝ) < L) ∧
      (∀ x, ∀ p ∈ M, ∀ q ∈ M, ∀ s ∈ M, p ≠ q → p ≠ s → q ≠ s → G.Adj x p → G.Adj x q → G.Adj x s → False)
    let Inv {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) (L : ℝ) (M A : Finset V) : Prop := ∀ v ∈ A, v ∉ M ∧ Good G t L (insert v M)
    ∀ (hδ : ∀ v, d G v ≤ δ) (M A : Finset V) (hInv : Inv G t L M A) (v : V) (hv : v ∈ A),
    ∃ A' : Finset V, A' ⊆ A ∧ Inv G t L (insert v M) A' ∧
          ((A.filter (fun w => w ≠ v ∧ t ≤ cod G v w ∧ (cod G v w:ℝ) < L)).card : ℝ)
            - (1 + M.card * L) * δ ≤ A'.card := by
  intro a d cod Good Inv hδ M A hInv v hv
  let bad {V : Type} [Fintype V] (G : SimpleGraph V) (M : Finset V) (v : V) : Finset V :=
    G.neighborFinset v ∪ M.biUnion (fun u =>
      (G.neighborFinset u ∩ G.neighborFinset v).biUnion (fun x => G.neighborFinset x))
  obtain ⟨hvM, hgv⟩ := hInv v hv
  have hc : ∀ u ∈ M, (cod G u v : ℝ) ≤ L := by
    intro u hu
    have hne : u ≠ v := fun h => hvM (h ▸ hu)
    exact (hgv.2.1 u (mem_insert_of_mem hu) v (mem_insert_self v M) hne).2.le
  refine ⟨(A.filter (fun w => w ≠ v ∧ t ≤ cod G v w ∧ (cod G v w:ℝ) < L)) \ bad G M v, ?_, ?_, ?_⟩
  · exact sdiff_subset.trans (filter_subset _ _)
  · intro w hw
    obtain ⟨hwB, hwZ⟩ := mem_sdiff.mp hw
    obtain ⟨hwA, hwv, ht, hL'⟩ := mem_filter.mp hwB
    obtain ⟨hwM, hgw⟩ := hInv w hwA
    have nwv : ¬ G.Adj v w := fun h => hwZ (by
      unfold bad; exact mem_union_left _ ((G.mem_neighborFinset v w).mpr h))
    have key : ∀ x, ∀ u ∈ M, G.Adj x u → G.Adj x v → G.Adj x w → False := by
      intro x u hu hxu hxv hxw
      apply hwZ
      unfold bad
      apply mem_union_right
      exact mem_biUnion.mpr ⟨u, hu, mem_biUnion.mpr ⟨x,
        mem_inter.mpr ⟨(G.mem_neighborFinset u x).mpr hxu.symm,
          (G.mem_neighborFinset v x).mpr hxv.symm⟩, (G.mem_neighborFinset x w).mpr hxw⟩⟩
    have mem3 : ∀ p, p ∈ insert w (insert v M) → p = w ∨ p = v ∨ p ∈ M := by
      intro p hp
      simpa only [mem_insert] using hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      rcases mem_insert.mp h with h | h
      · exact hwv h
      · exact hwM h
    · intro p hp q hq
      rcases pair_cases M p q w v (mem3 p hp) (mem3 q hq) with h | h | h | h
      · exact hgw.1 p h.1 q h.2
      · exact hgv.1 p h.1 q h.2
      · rw [h.1, h.2]; exact fun e => nwv e.symm
      · rw [h.1, h.2]; exact nwv
    · intro p hp q hq hpq
      rcases pair_cases M p q w v (mem3 p hp) (mem3 q hq) with h | h | h | h
      · exact hgw.2.1 p h.1 q h.2 hpq
      · exact hgv.2.1 p h.1 q h.2 hpq
      · rw [h.1, h.2, show cod G w v = cod G v w from cod_comm G w v]; exact ⟨ht, hL'⟩
      · rw [h.1, h.2]; exact ⟨ht, hL'⟩
    · intro x p hp q hq s hs hpq hps hqs hxp hxq hxs
      rcases triple_cases M p q s w v (mem3 p hp) (mem3 q hq) (mem3 s hs) hpq hps hqs with h | h | h
      · exact hgw.2.2 x p h.1 q h.2.1 s h.2.2 hpq hps hqs hxp hxq hxs
      · exact hgv.2.2 x p h.1 q h.2.1 s h.2.2 hpq hps hqs hxp hxq hxs
      · obtain ⟨u, hu, hP⟩ := h
        obtain ⟨e1, e2, e3⟩ := hP (fun y => G.Adj x y) hxp hxq hxs
        exact key x u hu e1 e2 e3
  · have h1 := card_bad_le G L δ h0 hδ M v hc
    have h2 := le_card_sdiff (bad G M v)
      (A.filter (fun w => w ≠ v ∧ t ≤ cod G v w ∧ (cod G v w:ℝ) < L))
    have h3 : ((A.filter (fun w => w ≠ v ∧ t ≤ cod G v w ∧ (cod G v w:ℝ) < L)).card : ℝ) ≤
        (((A.filter (fun w => w ≠ v ∧ t ≤ cod G v w ∧ (cod G v w:ℝ) < L)) \ bad G M v).card : ℝ)
          + ((bad G M v).card : ℝ) := by
      exact_mod_cast (by omega : (A.filter (fun w => w ≠ v ∧ t ≤ cod G v w ∧ (cod G v w:ℝ) < L)).card ≤
        ((A.filter (fun w => w ≠ v ∧ t ≤ cod G v w ∧ (cod G v w:ℝ) < L)) \ bad G M v).card
          + (bad G M v).card)
    linarith

private lemma le_of_sq (x y : ℝ) (hy : 0 ≤ y) (h : x^2 ≤ y^2) :
    x ≤ y := by
  by_contra hc
  push Not at hc
  nlinarith

private lemma d_le_card {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) :
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    let d {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) : ℝ := ∑ u, a G u x
    d G x ≤ Fintype.card V := by
  intro a d
  unfold d
  calc ∑ u, a G u x ≤ ∑ _u : V, (1:ℝ) := sum_le_sum (fun u _ => a_le_one G u x)
    _ = Fintype.card V := by simp

private lemma d_eq' {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) :
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    let d {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) : ℝ := ∑ u, a G u x
    d G x = ∑ u, a G x u := by
  intro a d
  unfold d; exact sum_congr rfl (fun u _ => a_symm G u x)

private lemma dc {V : Type} [Fintype V] (G : SimpleGraph V) (A B : Finset V) :
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    let c {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℝ := ∑ x, a G u x * a G v x
    ∑ u ∈ A, ∑ v ∈ B, c G u v = ∑ x, (∑ u ∈ A, a G u x) * (∑ v ∈ B, a G v x) := by
  intro a c
  unfold c
  have h : ∀ u ∈ A, ∑ v ∈ B, ∑ x, a G u x * a G v x = ∑ x, ∑ v ∈ B, a G u x * a G v x :=
    fun u _ => sum_comm
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  rw [sum_mul_sum]

private lemma sum_d {V : Type} [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    let d {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) : ℝ := ∑ u, a G u x
    ∑ u ∈ X, d G u = ∑ y, ∑ u ∈ X, a G u y := by
  intro a d
  rw [sum_comm]
  refine sum_congr rfl (fun u _ => ?_)
  exact sum_congr rfl (fun x _ => a_symm G u x)

set_option maxHeartbeats 1500000 in
/-- Turán applied inside the neighborhoods of a set of rows bounds its second incidence moment. -/
private lemma tn {V : Type} [Fintype V] (G : SimpleGraph V) (r t : ℕ) (hr : 2 ≤ r) :
    let Kfat (r t : ℕ) : SimpleGraph (Fin r ⊕ ({p : Fin r × Fin r // p.1 < p.2} × Fin t)) :=
      SimpleGraph.fromRel (fun u v => ∃ i p k, u = Sum.inl i ∧ v = Sum.inr (p,k) ∧ (i = p.1.1 ∨ i = p.1.2))
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    let d {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) : ℝ := ∑ u, a G u x
    ∀ (hfree : (Kfat r t).Free G) (X : Finset V),
    ∑ y, (∑ u ∈ X, a G u y)^2 ≤
          ((r:ℝ)-1) * (∑ u ∈ X, d G u + ((r + r*r*t : ℕ):ℝ) * (X.card:ℝ)^2) := by
  intro Kfat a d hfree X
  let c {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℝ := ∑ x, a G u x * a G v x
  let cod {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℕ := (G.neighborFinset u ∩ G.neighborFinset v).card
  let heavy {V : Type} [Fintype V] (G : SimpleGraph V) (K : ℕ) : SimpleGraph V := {
    Adj u v := u ≠ v ∧ K ≤ cod G u v
    symm := ⟨fun u v h => ⟨h.1.symm, by unfold cod at *; rw [inter_comm]; exact h.2⟩⟩
    loopless := ⟨fun u h => h.1 rfl⟩ }
  have hQ := heavy_cliqueFree G r t hfree
  have hr1 : (0:ℝ) ≤ (r:ℝ)-1 := by
    have : (2:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have key : ∀ y, (∑ u ∈ X, a G u y)^2 ≤ ((r:ℝ)-1) * ∑ u ∈ X, ∑ v ∈ X,
      a G u y * a G v y * (if (heavy G (r + r*r*t)).Adj u v then (0:ℝ) else 1) := by
    intro y
    have h := turan_pairs (heavy G (r + r*r*t)) r hr hQ (X.filter (fun u => G.Adj u y))
    have e1 : ((X.filter (fun u => G.Adj u y)).card : ℝ) = ∑ u ∈ X, a G u y := by
      unfold a
      rw [card_filter]
      push_cast
      rfl
    have e2 : ((((X.filter (fun u => G.Adj u y)) ×ˢ (X.filter (fun u => G.Adj u y))).filter
        (fun p => ¬ (heavy G (r + r*r*t)).Adj p.1 p.2)).card : ℝ) = ∑ u ∈ X, ∑ v ∈ X,
        a G u y * a G v y * (if (heavy G (r + r*r*t)).Adj u v then (0:ℝ) else 1) := by
      rw [card_filter, sum_product]
      push_cast
      rw [sum_filter]
      refine sum_congr rfl (fun u _ => ?_)
      by_cases hu : G.Adj u y
      · rw [if_pos hu, sum_filter]
        refine sum_congr rfl (fun v _ => ?_)
        by_cases hv : G.Adj v y <;> by_cases hq : (heavy G (r + r*r*t)).Adj u v <;>
          simp [a, hu, hv, hq]
      · rw [if_neg hu]
        symm
        apply sum_eq_zero
        intro v _
        simp [a, hu]
    rw [e1] at h
    rw [← e2]
    convert! h using 1 <;> congr!
  have pt : ∀ u v : V, (if (heavy G (r + r*r*t)).Adj u v then (0:ℝ) else 1) * c G u v ≤
      (if u = v then d G u else 0) + ((r + r*r*t : ℕ):ℝ) := by
    intro u v
    have hK : (0:ℝ) ≤ ((r + r*r*t : ℕ):ℝ) := Nat.cast_nonneg _
    by_cases hq : (heavy G (r + r*r*t)).Adj u v
    · rw [if_pos hq, zero_mul]
      have := d_nonneg G u
      split_ifs <;> linarith
    · rw [if_neg hq, one_mul]
      by_cases huv : u = v
      · subst huv
        rw [if_pos rfl, show c G u u = d G u from c_self G u]
        linarith
      · rw [if_neg huv, zero_add, show c G u v = (cod G u v : ℝ) from c_eq_cod G u v]
        have : ¬ (r + r*r*t ≤ cod G u v) := fun hle => hq ⟨huv, hle⟩
        push Not at this
        exact_mod_cast this.le
  calc ∑ y, (∑ u ∈ X, a G u y)^2
      ≤ ∑ y, ((r:ℝ)-1) * ∑ u ∈ X, ∑ v ∈ X,
          a G u y * a G v y * (if (heavy G (r + r*r*t)).Adj u v then (0:ℝ) else 1) :=
        sum_le_sum (fun y _ => key y)
    _ = ((r:ℝ)-1) * ∑ u ∈ X, ∑ v ∈ X,
          (if (heavy G (r + r*r*t)).Adj u v then (0:ℝ) else 1) * c G u v := by
        rw [← mul_sum]
        congr 1
        rw [sum_comm]
        refine sum_congr rfl (fun u _ => ?_)
        rw [sum_comm]
        refine sum_congr rfl (fun v _ => ?_)
        unfold c
        rw [mul_sum]
        refine sum_congr rfl (fun y _ => ?_)
        ring
    _ ≤ ((r:ℝ)-1) * ∑ u ∈ X, ∑ v ∈ X, ((if u = v then d G u else 0) + ((r + r*r*t : ℕ):ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hr1
        exact sum_le_sum (fun u _ => sum_le_sum (fun v _ => pt u v))
    _ = ((r:ℝ)-1) * (∑ u ∈ X, d G u + ((r + r*r*t : ℕ):ℝ) * (X.card:ℝ)^2) := by
        congr 1
        have inner : ∀ u ∈ X, ∑ v ∈ X, ((if u = v then d G u else 0) + ((r + r*r*t : ℕ):ℝ)) =
            d G u + (X.card:ℝ) * ((r + r*r*t : ℕ):ℝ) := by
          intro u hu
          rw [sum_add_distrib, sum_ite_eq X u (fun _ => d G u), if_pos hu, sum_const, nsmul_eq_mul]
        rw [sum_congr rfl inner, sum_add_distrib, sum_const, nsmul_eq_mul]
        ring

private lemma sum_nb {V : Type} [Fintype V] (G : SimpleGraph V) (y : V) (f : V → ℝ) :
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    ∑ u ∈ univ.filter (fun u => G.Adj u y), f u = ∑ u, a G u y * f u := by
  intro a
  rw [sum_filter]
  refine sum_congr rfl (fun u _ => ?_)
  unfold a
  split_ifs <;> simp

private lemma card_nb {V : Type} [Fintype V] (G : SimpleGraph V) (y : V) :
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    let d {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) : ℝ := ∑ u, a G u x
    ((univ.filter (fun u => G.Adj u y)).card : ℝ) = d G y := by
  intro a d
  have := sum_nb G y (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at this
  rw [this] <;> rfl

set_option maxHeartbeats 1500000 in
/-- Double counting the Turán estimate bounds the squared codegree tail. -/
private lemma tail {V : Type} [Fintype V] (G : SimpleGraph V) (r t : ℕ) (hr : 2 ≤ r) :
    let Kfat (r t : ℕ) : SimpleGraph (Fin r ⊕ ({p : Fin r × Fin r // p.1 < p.2} × Fin t)) :=
      SimpleGraph.fromRel (fun u v => ∃ i p k, u = Sum.inl i ∧ v = Sum.inr (p,k) ∧ (i = p.1.1 ∨ i = p.1.2))
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    let c {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℝ := ∑ x, a G u x * a G v x
    let d {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) : ℝ := ∑ u, a G u x
    ∀ (hfree : (Kfat r t).Free G) (δ : ℝ) (h0 : 0 ≤ δ) (hδ : ∀ v, d G v ≤ δ),
    ∑ u, ∑ v, (c G u v)^2 ≤
          (Fintype.card V:ℝ) * (((r:ℝ)-1) * (1 + ((r + r*r*t : ℕ):ℝ)) * δ^2) := by
  intro Kfat a c d hfree δ h0 hδ
  have hr1 : (0:ℝ) ≤ (r:ℝ)-1 := by
    have : (2:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hK : (0:ℝ) ≤ ((r + r*r*t : ℕ):ℝ) := Nat.cast_nonneg _
  have e : ∑ u, ∑ v, (c G u v)^2 =
      ∑ y, ∑ u ∈ univ.filter (fun u => G.Adj u y), ∑ v ∈ univ.filter (fun u => G.Adj u y), c G u v := by
    have h1 : ∀ u v : V, (c G u v)^2 = ∑ y, a G u y * (a G v y * c G u v) := by
      intro u v
      rw [sq]
      change (∑ x, a G u x * a G v x) * c G u v = _
      rw [sum_mul]
      exact sum_congr rfl (fun y _ => by ring)
    have h2 : ∀ y : V, ∑ u ∈ univ.filter (fun u => G.Adj u y),
        ∑ v ∈ univ.filter (fun u => G.Adj u y), c G u v =
        ∑ u, ∑ v, a G u y * (a G v y * c G u v) := by
      intro y
      rw [sum_nb]
      refine sum_congr rfl (fun u _ => ?_)
      rw [sum_nb, mul_sum]
    rw [sum_congr rfl (fun y _ => h2 y)]
    rw [sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => h1 u v))]
    exact (sum_congr rfl (fun u _ => sum_comm)).trans sum_comm
  rw [e, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum (fun y _ => ?_)
  rw [dc]
  have h := tn G r t hr hfree (univ.filter (fun u => G.Adj u y))
  have e2 : ∑ x, (∑ u ∈ univ.filter (fun u => G.Adj u y), a G u x) *
      (∑ v ∈ univ.filter (fun u => G.Adj u y), a G v x) =
      ∑ x, (∑ u ∈ univ.filter (fun u => G.Adj u y), a G u x)^2 :=
    sum_congr rfl (fun x _ => by ring)
  rw [e2]
  refine h.trans ?_
  rw [mul_assoc ((r:ℝ)-1)]
  apply mul_le_mul_of_nonneg_left _ hr1
  have hc := card_nb G y
  have hd := hδ y
  have hd0 := d_nonneg G y
  have s1 : ∑ u ∈ univ.filter (fun u => G.Adj u y), d G u ≤ δ^2 := by
    calc ∑ u ∈ univ.filter (fun u => G.Adj u y), d G u
        ≤ ∑ _u ∈ univ.filter (fun u => G.Adj u y), δ := sum_le_sum (fun u _ => hδ u)
      _ = d G y * δ := by rw [sum_const, nsmul_eq_mul, hc]
      _ ≤ δ^2 := by nlinarith
  have s2 : ((univ.filter (fun u => G.Adj u y)).card : ℝ)^2 ≤ δ^2 := by
    rw [hc]
    nlinarith
  nlinarith

set_option maxHeartbeats 1500000 in
private lemma hl {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) (ht : 1 ≤ t) (δ η L T : ℝ) (hL : 0 < L) :
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    let c {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℝ := ∑ x, a G u x * a G v x
    let d {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) : ℝ := ∑ u, a G u x
    let cod {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℕ := (G.neighborFinset u ∩ G.neighborFinset v).card
    ∀ (hδ : ∀ v, d G v ≤ δ) (hT : ∑ u, ∑ v, (c G u v)^2 ≤ T) (A : Finset V) (hA : A.Nonempty) (hsum : ((t:ℝ) - 1 + η) * (A.card:ℝ)^2 ≤ ∑ u ∈ A, ∑ v ∈ A, c G u v),
    ∃ v ∈ A, η * A.card - δ - T / (L * A.card) ≤
          L * ((A.filter (fun w => w ≠ v ∧ t ≤ cod G v w ∧ (cod G v w:ℝ) < L)).card:ℝ) := by
  intro a c d cod hδ hT A hA hsum
  have hm : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have ht1 : (0:ℝ) ≤ (t:ℝ) - 1 := by
    have : (1:ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have pt : ∀ u v : V, c G u v ≤ (if u = v then δ else 0) + ((t:ℝ) - 1) +
      L * (if v ≠ u ∧ t ≤ cod G u v ∧ (cod G u v:ℝ) < L then 1 else 0) + (c G u v)^2 / L := by
    intro u v
    have hq : 0 ≤ (c G u v)^2 / L := by positivity
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl, show c G u u = d G u from c_self G u] at *
      have := hδ u
      have : (0:ℝ) ≤ L * (if u ≠ u ∧ t ≤ cod G u u ∧ (cod G u u:ℝ) < L then 1 else 0) := by
        split_ifs <;> simp [hL.le]
      linarith
    · rw [if_neg huv, show c G u v = (cod G u v : ℝ) from c_eq_cod G u v] at *
      by_cases h1 : t ≤ cod G u v
      · by_cases h2 : (cod G u v:ℝ) < L
        · rw [if_pos ⟨fun h => huv h.symm, h1, h2⟩]
          linarith
        · push Not at h2
          have : (cod G u v:ℝ) ≤ (cod G u v:ℝ)^2 / L := by
            rw [le_div_iff₀ hL]
            nlinarith [Nat.cast_nonneg (α := ℝ) (cod G u v)]
          have : (0:ℝ) ≤ L * (if v ≠ u ∧ t ≤ cod G u v ∧ (cod G u v:ℝ) < L then 1 else 0) := by
            split_ifs <;> simp [hL.le]
          linarith
      · push Not at h1
        have : (cod G u v:ℝ) + 1 ≤ t := by exact_mod_cast h1
        have : (0:ℝ) ≤ L * (if v ≠ u ∧ t ≤ cod G u v ∧ (cod G u v:ℝ) < L then 1 else 0) := by
          split_ifs <;> simp [hL.le]
        linarith
  have cnt : ∀ u : V, ((A.filter (fun w => w ≠ u ∧ t ≤ cod G u w ∧ (cod G u w:ℝ) < L)).card:ℝ) =
      ∑ v ∈ A, (if v ≠ u ∧ t ≤ cod G u v ∧ (cod G u v:ℝ) < L then (1:ℝ) else 0) := by
    intro u
    rw [card_filter]
    push_cast
    rfl
  have tot : ∑ u ∈ A, ∑ v ∈ A, (c G u v)^2 / L ≤ T / L := by
    have h1 : ∑ u ∈ A, ∑ v ∈ A, (c G u v)^2 ≤ ∑ u, ∑ v, (c G u v)^2 := by
      calc ∑ u ∈ A, ∑ v ∈ A, (c G u v)^2 ≤ ∑ u ∈ A, ∑ v, (c G u v)^2 :=
            sum_le_sum (fun u _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
              (fun v _ _ => sq_nonneg _))
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
              (fun u _ _ => sum_nonneg (fun v _ => sq_nonneg _))
    simp_rw [← sum_div]
    exact div_le_div_of_nonneg_right (h1.trans hT) hL.le
  have big : ∑ u ∈ A, ∑ v ∈ A, c G u v ≤ δ * A.card + ((t:ℝ) - 1) * (A.card:ℝ)^2 +
      ∑ u ∈ A, L * ((A.filter (fun w => w ≠ u ∧ t ≤ cod G u w ∧ (cod G u w:ℝ) < L)).card:ℝ) + T / L := by
    calc ∑ u ∈ A, ∑ v ∈ A, c G u v
        ≤ ∑ u ∈ A, ∑ v ∈ A, ((if u = v then δ else 0) + ((t:ℝ) - 1) +
          L * (if v ≠ u ∧ t ≤ cod G u v ∧ (cod G u v:ℝ) < L then 1 else 0) + (c G u v)^2 / L) :=
          sum_le_sum (fun u _ => sum_le_sum (fun v _ => pt u v))
      _ = δ * A.card + ((t:ℝ) - 1) * (A.card:ℝ)^2 +
          ∑ u ∈ A, L * ((A.filter (fun w => w ≠ u ∧ t ≤ cod G u w ∧ (cod G u w:ℝ) < L)).card:ℝ) +
          ∑ u ∈ A, ∑ v ∈ A, (c G u v)^2 / L := by
          have inner : ∀ u ∈ A, ∑ v ∈ A, ((if u = v then δ else 0) + ((t:ℝ) - 1) +
              L * (if v ≠ u ∧ t ≤ cod G u v ∧ (cod G u v:ℝ) < L then 1 else 0) + (c G u v)^2 / L) =
              δ + (A.card:ℝ) * ((t:ℝ) - 1) +
              L * ((A.filter (fun w => w ≠ u ∧ t ≤ cod G u w ∧ (cod G u w:ℝ) < L)).card:ℝ) +
              ∑ v ∈ A, (c G u v)^2 / L := by
            intro u hu
            rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_ite_eq A u (fun _ => δ)]
            rw [if_pos hu, sum_const, nsmul_eq_mul, ← mul_sum, cnt u]
          rw [sum_congr rfl inner, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const,
            sum_const, nsmul_eq_mul, nsmul_eq_mul]
          ring
      _ ≤ _ := by linarith
  have avg : ∑ _v ∈ A, (η * A.card - δ - T / (L * A.card)) ≤
      ∑ v ∈ A, L * ((A.filter (fun w => w ≠ v ∧ t ≤ cod G v w ∧ (cod G v w:ℝ) < L)).card:ℝ) := by
    rw [sum_const, nsmul_eq_mul]
    have e : (A.card:ℝ) * (η * A.card - δ - T / (L * A.card)) =
        η * (A.card:ℝ)^2 - δ * A.card - T / L := by
      field_simp
    rw [e]
    linarith
  exact exists_le_of_sum_le hA avg

private lemma good_mono {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) (L L' : ℝ) (h : L ≤ L') (M : Finset V) :
    let cod {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℕ := (G.neighborFinset u ∩ G.neighborFinset v).card
    let Good {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) (L : ℝ) (M : Finset V) : Prop :=
      (∀ u ∈ M, ∀ v ∈ M, ¬ G.Adj u v) ∧
      (∀ u ∈ M, ∀ v ∈ M, u ≠ v → t ≤ cod G u v ∧ (cod G u v : ℝ) < L) ∧
      (∀ x, ∀ p ∈ M, ∀ q ∈ M, ∀ s ∈ M, p ≠ q → p ≠ s → q ≠ s → G.Adj x p → G.Adj x q → G.Adj x s → False)
    ∀ (hg : Good G t L M),
    Good G t L' M := by
  intro cod Good hg
  exact ⟨hg.1, fun u hu v hv huv => ⟨(hg.2.1 u hu v hv huv).1,
    lt_of_lt_of_le (hg.2.1 u hu v hv huv).2 h⟩, hg.2.2⟩

private lemma inv_mono {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) (L L' : ℝ) (h : L ≤ L') (M A : Finset V) :
    let cod {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℕ := (G.neighborFinset u ∩ G.neighborFinset v).card
    let Good {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) (L : ℝ) (M : Finset V) : Prop :=
      (∀ u ∈ M, ∀ v ∈ M, ¬ G.Adj u v) ∧
      (∀ u ∈ M, ∀ v ∈ M, u ≠ v → t ≤ cod G u v ∧ (cod G u v : ℝ) < L) ∧
      (∀ x, ∀ p ∈ M, ∀ q ∈ M, ∀ s ∈ M, p ≠ q → p ≠ s → q ≠ s → G.Adj x p → G.Adj x q → G.Adj x s → False)
    let Inv {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) (L : ℝ) (M A : Finset V) : Prop := ∀ v ∈ A, v ∉ M ∧ Good G t L (insert v M)
    ∀ (hi : Inv G t L M A),
    Inv G t L' M A := by
  intro cod Good Inv hi
  exact fun v hv => ⟨(hi v hv).1, good_mono G t L L' h _ (hi v hv).2⟩

private lemma inv_base {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) (U : Finset V) :
    let cod {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℕ := (G.neighborFinset u ∩ G.neighborFinset v).card
    let Good {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) (L : ℝ) (M : Finset V) : Prop :=
      (∀ u ∈ M, ∀ v ∈ M, ¬ G.Adj u v) ∧
      (∀ u ∈ M, ∀ v ∈ M, u ≠ v → t ≤ cod G u v ∧ (cod G u v : ℝ) < L) ∧
      (∀ x, ∀ p ∈ M, ∀ q ∈ M, ∀ s ∈ M, p ≠ q → p ≠ s → q ≠ s → G.Adj x p → G.Adj x q → G.Adj x s → False)
    let Inv {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) (L : ℝ) (M A : Finset V) : Prop := ∀ v ∈ A, v ∉ M ∧ Good G t L (insert v M)
    Inv G t 0 ∅ U := by
  intro cod Good Inv
  intro v _
  refine ⟨notMem_empty v, ?_, ?_, ?_⟩
  · intro u hu w hw
    simp only [insert_empty_eq, mem_singleton] at hu hw
    rw [hu, hw]
    exact G.irrefl
  · intro u hu w hw huw
    simp only [insert_empty_eq, mem_singleton] at hu hw
    exact absurd (hu.trans hw.symm) huw
  · intro x p hp q hq s _ hpq
    simp only [insert_empty_eq, mem_singleton] at hp hq
    exact absurd (hp.trans hq.symm) hpq

private lemma small (δ Λ κ n : ℝ) (hκ : 0 < κ) (hn0 : 0 ≤ n) (hn : Λ^2/κ^2 ≤ n) (hδ : δ^2 ≤ Λ^2 * n) :
    δ ≤ κ * n := by
  apply le_of_sq _ _ (by positivity)
  have h1 : Λ^2 ≤ n * κ^2 := by rwa [div_le_iff₀ (by positivity)] at hn
  nlinarith [mul_le_mul_of_nonneg_right h1 hn0]

set_option maxHeartbeats 1500000 in
/-- Successively refine the pool of branch vertices while protecting previously assigned witnesses. -/
private lemma greedy (t : ℕ) (ht : 1 ≤ t) (η Λ g Tc : ℝ) (hη : 0 < η) (hg : 0 < g) (j : ℕ) :
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    let c {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℝ := ∑ x, a G u x * a G v x
    let d {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) : ℝ := ∑ u, a G u x
    let cod {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℕ := (G.neighborFinset u ∩ G.neighborFinset v).card
    let Good {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) (L : ℝ) (M : Finset V) : Prop :=
      (∀ u ∈ M, ∀ v ∈ M, ¬ G.Adj u v) ∧
      (∀ u ∈ M, ∀ v ∈ M, u ≠ v → t ≤ cod G u v ∧ (cod G u v : ℝ) < L) ∧
      (∀ x, ∀ p ∈ M, ∀ q ∈ M, ∀ s ∈ M, p ≠ q → p ≠ s → q ≠ s → G.Adj x p → G.Adj x q → G.Adj x s → False)
    let Inv {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) (L : ℝ) (M A : Finset V) : Prop := ∀ v ∈ A, v ∉ M ∧ Good G t L (insert v M)
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ Lm : ℝ, 0 ≤ Lm ∧ ∃ n0 : ℕ,
          ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (δ : ℝ) (U : Finset W),
          n0 ≤ Fintype.card W → 0 ≤ δ → δ^2 ≤ Λ^2 * (Fintype.card W:ℝ) → (∀ v, d H v ≤ δ) →
          (∑ u, ∑ v, (c H u v)^2 ≤ Tc * (Fintype.card W:ℝ)^2) → g * (Fintype.card W:ℝ) ≤ U.card →
          (∀ A : Finset W, A ⊆ U → ((t:ℝ) - 1 + η) * (A.card:ℝ)^2 ≤ ∑ u ∈ A, ∑ v ∈ A, c H u v) →
          ∃ M A : Finset W, M.card = j ∧ A ⊆ U ∧ ρ * (Fintype.card W:ℝ) ≤ A.card ∧ Inv H t Lm M A := by
  intro a c d cod Good Inv
  induction j with
  | zero =>
    refine ⟨g, hg, 0, le_refl _, 0, ?_⟩
    intro W _ H δ U _ _ _ _ _ hU _
    exact ⟨∅, U, card_empty, Subset.refl _, hU, inv_base H t U⟩
  | succ j ih =>
    obtain ⟨ρ, hρ, Lm, hLm, n0, ih⟩ := ih
    obtain ⟨L, hL1, hL2⟩ : ∃ L : ℝ, Lm ≤ L ∧ 4*Tc/(η*ρ^2) + 1 ≤ L :=
      ⟨max Lm (4*Tc/(η*ρ^2) + 1), le_max_left _ _, le_max_right _ _⟩
    have hL0 : 0 ≤ L := hLm.trans hL1
    obtain ⟨L', hL'1, hL'2⟩ : ∃ L' : ℝ, L ≤ L' ∧ 1 ≤ L' := ⟨max L 1, le_max_left _ _, le_max_right _ _⟩
    have hL : 0 < L' := by linarith
    have hL3 : 4*Tc ≤ L' * (η*ρ^2) := by
      have : 4*Tc/(η*ρ^2) ≤ L' := by linarith
      rwa [div_le_iff₀ (by positivity)] at this
    obtain ⟨β, hβ, hβL⟩ : ∃ β : ℝ, 0 < β ∧ 2 * L' * β = η :=
      ⟨η/(2*L'), by positivity, by field_simp⟩
    have hjL : 0 < 2*(1 + (j:ℝ)*L') := by positivity
    obtain ⟨κ, hκ, hκe⟩ : ∃ κ : ℝ, 0 < κ ∧ κ * (2*(1 + (j:ℝ)*L')) = β*ρ :=
      ⟨β*ρ/(2*(1 + (j:ℝ)*L')), by positivity, by field_simp⟩
    have hκ1 : 0 < η*ρ/4 := by positivity
    refine ⟨β*ρ/2, by positivity, L', hL.le,
      max n0 (max ⌈Λ^2/(η*ρ/4)^2⌉₊ ⌈Λ^2/κ^2⌉₊) + 1, ?_⟩
    intro W _ H δ U hn h0 hδ2 hδ hT hU hAU
    have hnn := Nat.le_of_succ_le hn
    have hn1 : n0 ≤ Fintype.card W := (le_max_left _ _).trans hnn
    have hk1 : Λ^2/(η*ρ/4)^2 ≤ (Fintype.card W:ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hnn))
    have hk2 : Λ^2/κ^2 ≤ (Fintype.card W:ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hnn))
    have npos : (0:ℝ) < (Fintype.card W:ℝ) := by
      have : 1 ≤ Fintype.card W := (Nat.le_add_left _ _).trans hn
      exact_mod_cast this
    obtain ⟨M, A, hM, hAsub, hAcard, hInv⟩ := ih W H δ U hn1 h0 hδ2 hδ hT hU hAU
    have hm : (0:ℝ) < (A.card:ℝ) := lt_of_lt_of_le (mul_pos hρ npos) hAcard
    have hAne : A.Nonempty := card_pos.mp (by exact_mod_cast hm)
    have d1 : δ ≤ η*ρ/4 * (Fintype.card W:ℝ) := small δ Λ _ _ hκ1 npos.le hk1 hδ2
    have d2 : δ ≤ κ * (Fintype.card W:ℝ) := small δ Λ _ _ hκ npos.le hk2 hδ2
    obtain ⟨v, hv, hcnt⟩ := hl H t ht δ η L' (Tc * (Fintype.card W:ℝ)^2) hL hδ hT A hAne (hAU A hAsub)
    have hInvL := inv_mono H t Lm L' (hL1.trans hL'1) M A hInv
    obtain ⟨A', hA'sub, hInv', hA'card⟩ := step H t L' δ h0 hδ M A hInvL v hv
    refine ⟨insert v M, A', ?_, hA'sub.trans hAsub, ?_, hInv'⟩
    · rw [card_insert_of_notMem (hInvL v hv).1, hM]
    · rw [hM] at hA'card
      have t1 : Tc * (Fintype.card W:ℝ)^2 / (L' * A.card) ≤ η * A.card / 4 := by
        rw [div_le_iff₀ (by positivity)]
        have hm2 : (ρ*(Fintype.card W:ℝ))^2 ≤ (A.card:ℝ)^2 :=
          pow_le_pow_left₀ (by positivity) hAcard 2
        nlinarith [mul_le_mul_of_nonneg_left hm2 (mul_nonneg hL.le hη.le),
          mul_le_mul_of_nonneg_right hL3 (sq_nonneg (Fintype.card W:ℝ))]
      have t2 : δ ≤ η * A.card / 4 := by
        have := mul_le_mul_of_nonneg_left hAcard hη.le
        linarith
      have e : L' * (β * A.card) = η * A.card / 2 := by rw [← hβL]; ring
      have t3 : β * A.card ≤
          ((A.filter (fun w => w ≠ v ∧ t ≤ cod H v w ∧ (cod H v w:ℝ) < L')).card:ℝ) := by
        have : L' * (β * A.card) ≤
            L' * ((A.filter (fun w => w ≠ v ∧ t ≤ cod H v w ∧ (cod H v w:ℝ) < L')).card:ℝ) := by
          linarith
        exact le_of_mul_le_mul_left this hL
      have e2 : (1 + (j:ℝ)*L') * (κ * (Fintype.card W:ℝ)) = β*ρ/2 * (Fintype.card W:ℝ) := by
        linear_combination ((Fintype.card W:ℝ)/2) * hκe
      have t4 : (1 + (j:ℝ)*L') * δ ≤ β*ρ/2 * (Fintype.card W:ℝ) := by
        rw [← e2]
        exact mul_le_mul_of_nonneg_left d2 (by positivity)
      have t5 := mul_le_mul_of_nonneg_left hAcard hβ.le
      linarith

private lemma row_cauchy {V : Type} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (support : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ B) :
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    let c {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℝ := ∑ x, a G u x * a G v x
    let d {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) : ℝ := ∑ u, a G u x
    (∑ u ∈ A, d G u)^2 ≤ (B.card : ℝ) * ∑ u ∈ A, ∑ v ∈ A, c G u v := by
  intro a c d
  let k (y : V) := ∑ u ∈ A, a G u y
  have outside (y : V) (hy : y ∉ B) : k y = 0 := by
    apply sum_eq_zero
    intro u hu
    exact if_neg (fun h => hy (support u hu y h))
  have sumY : ∑ y ∈ B, k y = ∑ y, k y :=
    sum_subset (subset_univ _) (fun y _ hy => outside y hy)
  have sqY : ∑ y ∈ B, (k y)^2 = ∑ y, (k y)^2 :=
    sum_subset (subset_univ _) (fun y _ hy => by rw [outside y hy]; norm_num)
  have h := sq_sum_le_card_mul_sum_sq (s := B) (f := k)
  rw [sumY,sqY] at h
  rw [sum_d,dc]
  simpa only [← sq] using h

set_option maxHeartbeats 1500000 in
/-- In the capped graph, excess total incidence gives linearly many high-degree rows. Every subset of these rows has enough common-neighbor mass for greedy selection. -/
private lemma bounded_rows (r : ℕ) (hr : 2 ≤ r) (ε γ Λ : ℝ) (he : 0 < ε) (hg : 0 < γ) (hg1 : γ ≤ 1) (hΛ : 0 < Λ) :
    let Kfat (r t : ℕ) : SimpleGraph (Fin r ⊕ ({p : Fin r × Fin r // p.1 < p.2} × Fin t)) :=
      SimpleGraph.fromRel (fun u v => ∃ i p k, u = Sum.inl i ∧ v = Sum.inr (p,k) ∧ (i = p.1.1 ∨ i = p.1.2))
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    let d {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) : ℝ := ∑ u, a G u x
    ∃ n0 : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (A B : Finset V),
          n0 ≤ Fintype.card V → (Kfat r 2).Free G →
          (∀ v, d G v ≤ Λ*Real.sqrt (Fintype.card V)) →
          γ*(Fintype.card V : ℝ) ≤ A.card → γ*(Fintype.card V : ℝ) ≤ B.card →
          (∀ x ∈ A, ∀ y, G.Adj x y → y ∈ B) →
          ∑ x ∈ A, d G x ≤ (1+ε)*(A.card : ℝ)*Real.sqrt B.card := by
  intro Kfat a d
  let c {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℝ := ∑ x, a G u x * a G v x
  let g := ε*γ^2/(2*Λ)
  have gpos : 0 < g := by dsimp [g]; positivity
  let C := ((r : ℝ)-1)*(1+((r+r*r*2 : ℕ) : ℝ))*Λ^2
  obtain ⟨ρ,hρ,L,hL,n0,greed⟩ := greedy 2 (by decide) ε Λ g C he gpos (r-1)
  refine ⟨max 1 n0,?_⟩
  intro V _ G A B hn free cap hA hB supp
  let N : ℝ := Fintype.card V
  have npos : 0 < N := by
    have : 1 ≤ Fintype.card V := (le_max_left _ _).trans hn
    exact Nat.cast_pos.mpr (by omega : 0 < Fintype.card V)
  have hS := Real.sq_sqrt npos.le
  have bpos : 0 < (B.card : ℝ) := (mul_pos hg npos).trans_le hB
  have bsq := Real.sq_sqrt bpos.le
  let b := Real.sqrt (B.card : ℝ)
  let z := Real.sqrt N
  have hz : 0 < z := Real.sqrt_pos.mpr npos
  have hb : 0 < b := Real.sqrt_pos.mpr bpos
  have bge : γ*z ≤ b := by
    apply le_of_sq _ _ hb.le
    have hγ2 : γ^2 ≤ γ := by nlinarith [mul_nonneg hg.le (sub_nonneg.mpr hg1)]
    dsimp only [b,z]
    rw [mul_pow,hS,bsq]
    exact (mul_le_mul_of_nonneg_right hγ2 npos.le).trans hB
  by_contra! excess
  let U := A.filter (fun v => (1+ε/2)*b ≤ d G v)
  have sumup : ∑ v ∈ A, d G v ≤ (A.card : ℝ)*((1+ε/2)*b) + U.card*(Λ*z) := by
    calc _ ≤ ∑ v ∈ A, (((1+ε/2)*b) + if (1+ε/2)*b ≤ d G v then Λ*z else 0) := by
           apply sum_le_sum
           intro v _
           split_ifs with h
           · linarith [cap v, show 0 ≤ (1+ε/2)*b by positivity]
           · linarith
         _ = _ := by rw [sum_add_distrib,← sum_filter]; simp [U]
  have hU : g*(Fintype.card V : ℝ) ≤ U.card := by
    change (1+ε)*A.card*b < _ at excess
    have prod := mul_le_mul hA bge (mul_nonneg hg.le hz.le) (Nat.cast_nonneg _)
    have scaled := mul_le_mul_of_nonneg_left prod he.le
    have h : ε*γ^2*N*z ≤ 2*U.card*(Λ*z) := by linarith only [scaled,excess,sumup]
    have h' : ε*γ^2*N ≤ (U.card : ℝ)*(2*Λ) := by
      refine le_of_mul_le_mul_right ?_ hz
      linarith only [h]
    dsimp only [g]; rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]; exact h'
  have pairs (X : Finset V) (sub : X ⊆ U) :
      ((2 : ℝ)-1+ε)*(X.card : ℝ)^2 ≤ ∑ u ∈ X, ∑ v ∈ X, c G u v := by
    have hsum : X.card*((1+ε/2)*b) ≤ ∑ x ∈ X, d G x := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum (fun x hx => (mem_filter.mp (sub hx)).2)
    have hcs := row_cauchy G X B (fun x hx => supp x (mem_filter.mp (sub hx)).1)
    have sqs := (pow_le_pow_left₀ (by positivity) hsum 2).trans hcs
    have berr : b^2 = B.card := bsq
    rw [mul_pow,mul_pow,berr] at sqs
    refine le_of_mul_le_mul_left ?_ bpos
    have plus : (2:ℝ)-1+ε ≤ (1+ε/2)^2 := by nlinarith [sq_nonneg ε]
    have := mul_le_mul_of_nonneg_right plus (mul_nonneg bpos.le (sq_nonneg (X.card : ℝ)))
    linarith only [this,sqs]
  have hδ : (Λ*z)^2 = Λ^2*N := by rw [mul_pow,hS]
  have tailBound := tail G r 2 hr free (Λ*z) (by positivity) cap
  have htail : ∑ u, ∑ v, (c G u v)^2 ≤ C*(Fintype.card V : ℝ)^2 := by
    dsimp only [C]
    rw [hδ] at tailBound
    change _ ≤ _ * N^2
    change _ ≤ N*_ at tailBound
    linarith only [tailBound]
  obtain ⟨M,X,hM,_,hX,inv⟩ := greed V G (Λ*z) U ((le_max_right _ _).trans hn) (by positivity)
    hδ.le cap htail hU (by simpa only [Nat.cast_ofNat, show (2:ℝ)-1+ε = 1+ε by ring] using pairs)
  have xpos : 0 < (X.card : ℝ) := (mul_pos hρ npos).trans_le hX
  obtain ⟨v,hv⟩ := card_pos.mp (by exact_mod_cast xpos : 0 < X.card)
  obtain ⟨outside,good⟩ := inv v hv
  exact free (good_contained G r 2 L (insert v M) (by rw [card_insert_of_notMem outside,hM]; omega) good)

set_option maxHeartbeats 1500000 in
/-- Delete all edges incident to a vertex above the degree cutoff. -/
private lemma trim_high {V : Type} [Fintype V] (G : SimpleGraph V) (δ : ℝ) (h0 : 0 ≤ δ) :
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    let d {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) : ℝ := ∑ u, a G u x
    ∃ G' : SimpleGraph V, G' ≤ G ∧ (∀ v, d G' v ≤ δ) ∧
          ∑ x, d G x ≤ ∑ x, d G' x + 2*∑ x ∈ univ.filter (fun v => δ < d G v), d G x := by
  intro a d
  obtain ⟨X, hX⟩ : ∃ X : Finset V, X = univ.filter (fun v => δ < d G v) := ⟨_, rfl⟩
  let G' : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ u ∉ X ∧ v ∉ X
      symm := ⟨fun u v h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun u h => G.irrefl h.1⟩ }
  have hS : ∑ u ∈ X, d G u = ∑ y, ∑ u ∈ X, a G u y := sum_d G X
  rw [← hX]
  refine ⟨G',fun _ _ h => h.1,?_,?_⟩
  · intro v
    by_cases hv : v ∈ X
    · have : d G' v = 0 := by
        unfold d
        apply sum_eq_zero
        intro u _
        unfold a
        rw [if_neg]
        exact fun h => h.2.2 hv
      rw [this]
      exact h0
    · have h1 : d G' v ≤ d G v := by
        unfold d
        apply sum_le_sum
        intro u _
        by_cases h : G'.Adj u v
        · unfold a
          rw [if_pos h, if_pos h.1]
        · have : a G' u v = 0 := by unfold a; rw [if_neg h]
          rw [this]
          exact a_nonneg G u v
      have h2 : ¬ δ < d G v := fun h => hv (by rw [hX]; exact mem_filter.mpr ⟨mem_univ _, h⟩)
      linarith [not_lt.mp h2]
  · have pt : ∀ u v : V, a G u v ≤ a G' u v + (if u ∈ X then a G u v else 0) +
        (if v ∈ X then a G u v else 0) := by
      intro u v
      have h1 := a_nonneg G u v
      have h2 := a_nonneg G' u v
      by_cases hu : u ∈ X
      · rw [if_pos hu]
        split_ifs <;> linarith
      · by_cases hv : v ∈ X
        · rw [if_pos hv, if_neg hu]
          linarith
        · rw [if_neg hu, if_neg hv]
          by_cases h : G.Adj u v
          · have h3 : G'.Adj u v := ⟨h, hu, hv⟩
            unfold a
            rw [if_pos h3, if_pos h]
            norm_num
          · have e : a G u v = 0 := by unfold a; rw [if_neg h]
            linarith
    have e0 : ∑ v, ∑ u, a G' u v = ∑ x, d G' x := rfl
    have e1 : ∑ v, ∑ u, (if u ∈ X then a G u v else 0) = ∑ u ∈ X, d G u := by
      rw [hS]
      refine sum_congr rfl (fun v _ => ?_)
      rw [← sum_filter]
      congr 1
      ext u
      simp
    have e2 : ∑ v, ∑ u, (if v ∈ X then a G u v else 0) = ∑ u ∈ X, d G u := by
      have h : ∀ v, ∑ u, (if v ∈ X then a G u v else 0) = if v ∈ X then d G v else 0 := by
        intro v
        split_ifs
        · rfl
        · simp
      simp_rw [h]
      rw [← sum_filter]
      congr 1
      ext u
      simp
    calc ∑ x, d G x = ∑ v, ∑ u, a G u v := rfl
      _ ≤ ∑ v, ∑ u, (a G' u v + (if u ∈ X then a G u v else 0) +
            (if v ∈ X then a G u v else 0)) :=
          sum_le_sum (fun v _ => sum_le_sum (fun u _ => pt u v))
      _ = ∑ x, d G' x + 2 * ∑ u ∈ X, d G u := by
          simp_rw [sum_add_distrib]
          rw [e0, e1, e2]
          ring

set_option maxHeartbeats 1500000 in
/-- The second moment bounds the total row mass lost under truncation. -/
private lemma trim_rows (r : ℕ) (hr : 2 ≤ r) (η : ℝ) (he : 0 < η) :
    let Kfat (r t : ℕ) : SimpleGraph (Fin r ⊕ ({p : Fin r × Fin r // p.1 < p.2} × Fin t)) :=
      SimpleGraph.fromRel (fun u v => ∃ i p k, u = Sum.inl i ∧ v = Sum.inr (p,k) ∧ (i = p.1.1 ∨ i = p.1.2))
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    let d {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) : ℝ := ∑ u, a G u x
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
          0 < Fintype.card V → (Kfat r 2).Free G →
          ∃ H : SimpleGraph V, H ≤ G ∧ (∀ v, d H v ≤ Λ*Real.sqrt (Fintype.card V)) ∧
            ∀ A : Finset V, ∑ x ∈ A, d G x ≤
              ∑ x ∈ A, d H x + η*(Fintype.card V : ℝ)*Real.sqrt (Fintype.card V) := by
  intro Kfat a d
  let R := (r:ℝ)-1
  let Q : ℝ := (r+r*r*2 : ℕ)
  have hR : 0 < R := by apply sub_pos.mpr; exact_mod_cast (by omega : 1 < r)
  have hQ : 0 ≤ Q := Nat.cast_nonneg _
  let Λ := 2*R*(1+Q)/η
  have hΛ : 0 < Λ := by dsimp [Λ]; positivity
  refine ⟨Λ,hΛ,?_⟩
  intro V _ G hn free
  let N : ℝ := Fintype.card V
  let z := Real.sqrt N
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hz : 0 < z := Real.sqrt_pos.mpr hN
  have z2 : z^2 = N := Real.sq_sqrt hN.le
  have m2 := tn G r 2 hr free univ
  rw [card_univ] at m2
  change ∑ v, (d G v)^2 ≤ R*((∑ v, d G v) + Q*N^2) at m2
  have dsum : ∑ v, d G v ≤ N^2 := by
    calc _ ≤ ∑ _ : V, N := sum_le_sum (fun v _ => d_le_card G v)
         _ = _ := by simp [N,sq]
  let X : Finset V := univ.filter (fun v => Λ*z < d G v)
  have mass : (Λ*z) * ∑ v ∈ X, d G v ≤ ∑ v, (d G v)^2 := by
    rw [mul_sum]
    calc _ ≤ ∑ v ∈ X, (d G v)^2 := by
           apply sum_le_sum; intro v hv
           have h := (mem_filter.mp hv).2
           nlinarith only [mul_le_mul_of_nonneg_right h.le (d_nonneg G v)]
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have bound : 2*(∑ v ∈ X, d G v) ≤ η*N*z := by
    have mulEq : η*Λ = 2*R*(1+Q) := by dsimp [Λ]; field_simp
    refine le_of_mul_le_mul_right ?_ (mul_pos hΛ hz)
    calc 2*(∑ v ∈ X, d G v)*(Λ*z) ≤ 2*(R*(N^2+Q*N^2)) := by
           linarith only [mass,m2,mul_le_mul_of_nonneg_left dsum hR.le]
         _ = (η*N*z)*(Λ*z) := by
           calc _ = (η*Λ)*N*N := by rw [mulEq]; ring
                _ = (η*N*z)*(Λ*z) := by rw [← z2]; ring
  obtain ⟨H,le,cap,loss⟩ := trim_high G (Λ*z) (by positivity)
  refine ⟨H,le,cap,?_⟩
  intro A
  have inc (v : V) : d H v ≤ d G v := by
    rw [show d H v = (H.degree v : ℝ) from d_eq_degree H v,
      show d G v = (G.degree v : ℝ) from d_eq_degree G v]
    exact_mod_cast H.degree_le_of_le (v := v) le
  have piece : ∑ v ∈ A, (d G v - d H v) ≤ ∑ v, (d G v - d H v) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => sub_nonneg.mpr (inc v))
  simp only [sum_sub_distrib] at piece
  change _ ≤ _ + 2*∑ v ∈ X, d G v at loss
  linarith only [piece,loss,bound]

/-- For comparable parts, truncation and the greedy bound give the sharp rectangular coefficient. -/
private lemma comparable (r : ℕ) (hr : 2 ≤ r) (ε γ : ℝ) (he : 0 < ε) (hg : 0 < γ) (hg1 : γ ≤ 1) :
    let Kfat (r t : ℕ) : SimpleGraph (Fin r ⊕ ({p : Fin r × Fin r // p.1 < p.2} × Fin t)) :=
      SimpleGraph.fromRel (fun u v => ∃ i p k, u = Sum.inl i ∧ v = Sum.inr (p,k) ∧ (i = p.1.1 ∨ i = p.1.2))
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    let d {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) : ℝ := ∑ u, a G u x
    ∃ n0 : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (A B : Finset V),
          n0 ≤ Fintype.card V → (Kfat r 2).Free G →
          γ*(Fintype.card V : ℝ) ≤ A.card → γ*(Fintype.card V : ℝ) ≤ B.card →
          (∀ x ∈ A, ∀ y, G.Adj x y → y ∈ B) →
          ∑ v ∈ A, d G v ≤ (1+ε)*(A.card : ℝ)*Real.sqrt B.card := by
  intro Kfat a d
  obtain ⟨Λ,hΛ,trim⟩ := trim_rows r hr (ε/2*γ^2) (by positivity)
  obtain ⟨n0,bd⟩ := bounded_rows r hr (ε/2) γ Λ (by positivity) hg hg1 hΛ
  refine ⟨max 1 n0,?_⟩
  intro V _ G A B hn free hA hB supp
  have npos : 0 < Fintype.card V := (le_max_left _ _).trans hn
  obtain ⟨H,le,cap,loss⟩ := trim V G npos free
  have hf : (Kfat r 2).Free H := fun hc => free (hc.trans (IsContained.of_le le))
  have h := bd V H A B ((le_max_right _ _).trans hn) hf cap hA hB (fun v hv y hy => supp v hv y (le hy))
  have hb : γ*Real.sqrt (Fintype.card V) ≤ Real.sqrt B.card := by
    apply le_of_sq _ _ (Real.sqrt_nonneg _)
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]
    have g2 : γ^2 ≤ γ := by nlinarith [mul_nonneg hg.le (sub_nonneg.mpr hg1)]
    exact (mul_le_mul_of_nonneg_right g2 (Nat.cast_nonneg _)).trans hB
  have prod := mul_le_mul hA hb (by positivity) (Nat.cast_nonneg _)
  have scaled := mul_le_mul_of_nonneg_left prod he.le
  linarith only [h,loss A,scaled]

/-- A coarse Turán estimate handles arbitrarily unbalanced rectangles. -/
private lemma rough_rows (r : ℕ) (hr : 2 ≤ r) {V : Type} [Fintype V] (G : SimpleGraph V) (A B : Finset V) :
    let Kfat (r t : ℕ) : SimpleGraph (Fin r ⊕ ({p : Fin r × Fin r // p.1 < p.2} × Fin t)) :=
      SimpleGraph.fromRel (fun u v => ∃ i p k, u = Sum.inl i ∧ v = Sum.inr (p,k) ∧ (i = p.1.1 ∨ i = p.1.2))
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    let d {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) : ℝ := ∑ u, a G u x
    ∀ (free : (Kfat r 2).Free G) (supp : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ B),
    ∑ v ∈ A, d G v ≤ ((r : ℝ) + ((r+r*r*2 : ℕ) : ℝ) + 1)*
          ((A.card : ℝ)*Real.sqrt B.card + B.card) := by
  intro Kfat a d free supp
  let c {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℝ := ∑ x, a G u x * a G v x
  let R := (r:ℝ)-1
  let Q : ℝ := (r+r*r*2 : ℕ)
  let K := (r:ℝ)+Q+1
  let E := ∑ v ∈ A, d G v
  let a₀ : ℝ := A.card
  let b : ℝ := B.card
  let z := Real.sqrt b
  have hr0 : 0 ≤ R := by apply sub_nonneg.mpr; exact_mod_cast (by omega : 1 ≤ r)
  have hq : 0 ≤ Q := Nat.cast_nonneg _
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have ha : 0 ≤ a₀ := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have z2 : z^2 = b := Real.sq_sqrt hb
  have hE : 0 ≤ E := sum_nonneg (fun v _ => d_nonneg G v)
  have h1 := row_cauchy G A B supp
  have h2 := tn G r 2 hr free A
  change (∑ u ∈ A, d G u)^2 ≤ (B.card : ℝ)*∑ u ∈ A, ∑ v ∈ A, _ at h1
  have rel : (∑ u ∈ A, ∑ v ∈ A, _) = ∑ x, (∑ u ∈ A, a G u x)*(∑ u ∈ A, a G u x) := dc G A A
  have h1 := h1.trans_eq (congrArg (fun z : ℝ => (B.card : ℝ)*z) rel)
  simp only [← sq] at h1
  have h : E^2 ≤ b*(R*(E+Q*a₀^2)) := h1.trans (mul_le_mul_of_nonneg_left h2 hb)
  change E ≤ K*(a₀*z+b)
  have kr : R ≤ K := by dsimp [R,K]; linarith
  have kq : R*Q ≤ K^2 := by
    have qk : Q ≤ K := by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) r]
    simpa only [sq] using mul_le_mul kr qk hq hk
  by_cases low : E ≤ R*b
  · have hb' := mul_le_mul_of_nonneg_right kr hb
    nlinarith only [low,hb',mul_nonneg hk (mul_nonneg ha hz)]
  have hsq : (E-R*b)^2 ≤ (K*(a₀*z))^2 := by
    have c := mul_le_mul_of_nonneg_right kq (mul_nonneg hb (sq_nonneg a₀))
    have c' := mul_le_mul_of_nonneg_right (le_of_not_ge low) (mul_nonneg hr0 hb)
    rw [mul_pow,mul_pow,z2]
    linarith only [h,c,c']
  have hpos := mul_nonneg hk (mul_nonneg ha hz)
  have hdiff := le_of_sq _ _ hpos hsq
  linarith only [hdiff,mul_le_mul_of_nonneg_right kr hb]

set_option maxHeartbeats 1500000 in
/-- Split by the ratio of the two part sizes. In the unbalanced range the coarse bound gains a power of that ratio. -/
private lemma rectangle (r : ℕ) (hr : 2 ≤ r) (η : ℝ) (he : 0 < η) :
    let Kfat (r t : ℕ) : SimpleGraph (Fin r ⊕ ({p : Fin r × Fin r // p.1 < p.2} × Fin t)) :=
      SimpleGraph.fromRel (fun u v => ∃ i p k, u = Sum.inl i ∧ v = Sum.inr (p,k) ∧ (i = p.1.1 ∨ i = p.1.2))
    let a {V : Type} [Fintype V] (G : SimpleGraph V) (u x : V) : ℝ := if G.Adj u x then 1 else 0
    let d {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) : ℝ := ∑ u, a G u x
    ∃ D : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (A B : Finset V),
          Fintype.card V ≤ A.card + B.card → A.card ≤ B.card → B.card ≤ A.card^2 →
          D ≤ A.card → (Kfat r 2).Free G → (∀ x ∈ A, ∀ y, G.Adj x y → y ∈ B) →
          ∑ v ∈ A, d G v ≤ (1+η)*((A.card : ℝ)*(B.card : ℝ))^(3/4 : ℝ) := by
  intro Kfat a d
  let K := (r : ℝ) + ((r+r*r*2 : ℕ) : ℝ) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let M := 4*K
  have hM : 0 < M := by dsimp [M]; positivity
  let γ := 1/(1+M^4)
  have hg : 0 < γ := by dsimp [γ]; positivity
  have hg1 : γ ≤ 1 := by dsimp [γ]; rw [div_le_one (by positivity)]; linarith [pow_nonneg hM.le 4]
  obtain ⟨n0,near⟩ := comparable r hr η γ he hg hg1
  refine ⟨max n0 ⌈M^4⌉₊,?_⟩
  intro V _ G A B order ab ba large free supp
  let u := (A.card:ℝ)^(1/4:ℝ)
  let v := (B.card:ℝ)^(1/4:ℝ)
  have hu : 0 ≤ u := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hv : 0 ≤ v := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have u4 : u^4 = A.card := by dsimp only [u]; rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
  have v4 : v^4 = B.card := by dsimp only [v]; rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
  have uv : u ≤ v := (pow_le_pow_iff_left₀ hu hv (by norm_num : (4:ℕ) ≠ 0)).mp
    (by rw [u4,v4]; exact_mod_cast ab)
  have vu2 : v ≤ u^2 := (pow_le_pow_iff_left₀ hv (sq_nonneg _) (by norm_num : (4:ℕ) ≠ 0)).mp (by
    rw [v4,show (u^2)^4 = (u^4)^2 by ring,u4]; exact_mod_cast ba)
  have sqB : Real.sqrt B.card = v^2 := by rw [← v4,show v^4 = (v^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  have pw : ((A.card:ℝ)*(B.card:ℝ))^(3/4:ℝ) = u^3*v^3 := by
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    dsimp only [u,v]
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    norm_num
  rw [pw]
  by_cases ratio : v ≤ M*u
  · have hb' := pow_le_pow_left₀ hv ratio 4
    rw [mul_pow,u4,v4] at hb'
    have nle : (Fintype.card V : ℝ) ≤ A.card + (B.card : ℝ) := by exact_mod_cast order
    have small : γ*(Fintype.card V : ℝ) ≤ A.card := by
      dsimp only [γ]; rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
      linarith only [nle,hb']
    have h := near V G A B ((le_max_left _ _).trans (large.trans (card_le_univ _))) free small
      (small.trans (by exact_mod_cast ab)) supp
    rw [← u4,sqB] at h
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_right uv (show 0 ≤ (1+η)*u^3*v^2 by positivity)
    linarith only [this]
  · have rough := rough_rows r hr G A B free supp
    change _ ≤ K*((A.card : ℝ)*Real.sqrt B.card+B.card) at rough
    rw [← u4,sqB,← v4] at rough
    have mu : M ≤ u := (pow_le_pow_iff_left₀ hM.le hu (by norm_num : (4:ℕ) ≠ 0)).mp (by
      rw [u4]; exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans large))
    have s1 : 4*K*u^4*v^2 ≤ u^3*v^3 := by
      have h := mul_le_mul_of_nonneg_right (le_of_not_ge ratio) (mul_nonneg (pow_nonneg hu 3) (sq_nonneg v))
      dsimp only [M] at h; linarith only [h]
    have s2 : 4*K*v^4 ≤ u^3*v^3 := by
      have h1 := mul_le_mul_of_nonneg_left vu2 hM.le
      have h2 := mul_le_mul_of_nonneg_right mu (sq_nonneg u)
      have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (pow_nonneg hv 3)
      dsimp only [M] at h3; linarith only [h3]
    linarith only [rough,s1,s2,mul_nonneg he.le (mul_nonneg (pow_nonneg hu 3) (pow_nonneg hv 3)),
      mul_nonneg (pow_nonneg hu 3) (pow_nonneg hv 3)]

lemma sharp_rectangle : ∀ r : ℕ, 2 ≤ r → ∀ η : ℝ, 0 < η → ∃ D : ℕ,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (A B : Finset V),
      Fintype.card V ≤ A.card + B.card → A.card ≤ B.card → B.card ≤ A.card^2 →
      D ≤ A.card →
      (SimpleGraph.fromRel (fun (u v : Fin r ⊕ ({p : Fin r × Fin r // p.1 < p.2} × Fin 2)) =>
        ∃ i p k, u = Sum.inl i ∧ v = Sum.inr (p,k) ∧ (i = p.1.1 ∨ i = p.1.2))).Free G →
      (∀ x ∈ A, ∀ y, G.Adj x y → y ∈ B) →
      ∑ v ∈ A, (G.degree v : ℝ) ≤ (1+η)*((A.card : ℝ)*(B.card : ℝ))^(3/4 : ℝ) := by
  intro r hr η he
  obtain ⟨D,hD⟩ := rectangle r hr η he
  refine ⟨D,?_⟩
  intro V _ G A B order ab ba hd free supp
  have bound := hD V G A B order ab ba hd free supp
  convert bound using 1
  exact sum_congr rfl (fun v _ => (d_eq_degree G v).symm)

end E713Rect

open SimpleGraph Finset
open scoped Classical

namespace E713EdgeLink

/-- In a graph given by at most one outgoing edge per vertex, greedy selection
retains one vertex for every three candidates. Loops are ignored. -/
lemma avoid_map {I : Type} [DecidableEq I] (mate : I → I) (r : ℕ) (A : Finset I)
    (size : 3*r ≤ A.card) :
    ∃ B : Finset I, B ⊆ A ∧ B.card = r ∧ ∀ i ∈ B, ∀ j ∈ B, i ≠ j → mate i ≠ j := by
  induction r generalizing A with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ r ih =>
    have nonempty : A.Nonempty := card_pos.mp (by omega)
    obtain ⟨v,hv,hfib⟩ : ∃ v ∈ A, (A.filter (fun i => mate i = v)).card ≤ 1 := by
      apply exists_le_of_sum_le nonempty
      rw [sum_card_fiberwise_eq_card_filter A A mate,sum_const,nsmul_one]
      exact card_filter_le ..
    let bad := insert v (insert (mate v) (A.filter (fun i => mate i = v)))
    have bound : bad.card ≤ 3 := by
      have h₁ := card_insert_le v (insert (mate v) (A.filter (fun i => mate i = v)))
      have h₂ := card_insert_le (mate v) (A.filter (fun i => mate i = v))
      dsimp only [bad]
      omega
    have sz := le_card_sdiff bad A
    obtain ⟨B,hB,hcard,good⟩ := ih (A \ bad) (by omega)
    have fresh (i) (hi : i ∈ B) : i ≠ v ∧ i ≠ mate v ∧ mate i ≠ v := by
      obtain ⟨ha,hnb⟩ := Finset.mem_sdiff.mp (hB hi)
      simpa [bad,ha] using hnb
    refine ⟨insert v B, insert_subset hv (hB.trans sdiff_subset), ?_, ?_⟩
    · rw [card_insert_of_notMem (fun h => (fresh v h).1 rfl),hcard]
    · intro i hi j hj hij
      rcases mem_insert.mp hi with h | hi
      · subst i
        have hjB := (mem_insert.mp hj).resolve_left hij.symm
        exact (fresh j hjB).2.1.symm
      · rcases mem_insert.mp hj with h | hj
        · subst j; exact (fresh i hi).2.2
        · exact good i hi j hj hij

private lemma two_fibers {I V : Type} [Fintype I] (f : I → V) (hf : Function.Injective f) (x y : V) :
    (univ.filter (fun i => f i = x ∨ f i = y)).card ≤ 2 := by
  let T := univ.filter (fun i => f i = x ∨ f i = y)
  have sub : T.image f ⊆ {x,y} := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    simpa using (mem_filter.mp hi).2
  have h := card_le_card sub
  rw [card_image_of_injective _ hf] at h
  exact h.trans (card_insert_le _ _ |>.trans (by simp))

lemma rooted_copy {V : Type} (G : SimpleGraph V) (x y : V) (xy : G.Adj x y)
    (s R : ℕ) (size : 3*s+4 ≤ R)
    (f : Fin R → V) (w : {p : Fin R × Fin R // p.1 < p.2} × Fin 2 → V)
    (hf : Function.Injective f) (hw : Function.Injective w)
    (fx : ∀ i, G.Adj x (f i)) (wy : ∀ z, G.Adj y (w z))
    (left : ∀ z, G.Adj (f z.1.val.1) (w z)) (right : ∀ z, G.Adj (f z.1.val.2) (w z)) :
    SimpleGraph.fromRel (fun (a b : Option (Fin s) ⊕ Option ({p : Fin s × Fin s // p.1 < p.2} × Fin 2)) =>
      ∃ i t, a = Sum.inl i ∧ b = Sum.inr t ∧
        ∀ j p k, i = some j → t = some (p,k) → j = p.1.1 ∨ j = p.1.2) ⊑ G := by
  let F := univ.filter (fun i => f i = x ∨ f i = y)
  let W := univ.filter (fun z => w z = x ∨ w z = y)
  let bad := F ∪ W.image (fun z => z.1.val.1)
  have hbad : bad.card ≤ 4 :=
    (card_union_le F _).trans (by
      have h1 := two_fibers f hf x y
      have h2 := two_fibers w hw x y
      have h3 := card_image_le (s := W) (f := fun z => z.1.val.1)
      change F.card ≤ 2 at h1
      change W.card ≤ 2 at h2
      omega)
  let mate (i : Fin R) := if h : ∃ z, w z = f i then h.choose.1.val.1 else i
  have size' : 3*s ≤ (univ \ bad).card := by
    have h := le_card_sdiff bad univ
    rw [card_univ,Fintype.card_fin] at h
    omega
  obtain ⟨A,sub,sz,ind⟩ := avoid_map mate s (univ \ bad) size'
  let e := A.orderEmbOfFin sz
  have mem (i : Fin s) : e i ∈ A := A.orderEmbOfFin_mem sz i
  have clean (i : Fin s) : e i ∉ bad := (Finset.mem_sdiff.mp (sub (mem i))).2
  let lift (p : {p : Fin s × Fin s // p.1 < p.2}) : {p : Fin R × Fin R // p.1 < p.2} :=
    ⟨(e p.val.1,e p.val.2),e.strictMono p.property⟩
  let mapW (z : {p : Fin s × Fin s // p.1 < p.2} × Fin 2) := (lift z.1,z.2)
  have injW : Function.Injective mapW := by
    intro z z' hh
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · exact e.injective (congrArg (fun t => t.1.val.1) hh)
      · exact e.injective (congrArg (fun t => t.1.val.2) hh)
    · exact congrArg (fun t : {p : Fin R × Fin R // p.1 < p.2} × Fin 2 => t.2) hh
  have freshF (i : Fin s) : f (e i) ≠ x ∧ f (e i) ≠ y := by
    have off : e i ∉ F := fun hi => clean i (mem_union_left _ hi)
    simpa [F] using off
  have freshW z : w (mapW z) ≠ x ∧ w (mapW z) ≠ y := by
    have off : mapW z ∉ W := fun hz => clean z.1.val.1
      (mem_union_right _ (mem_image_of_mem _ hz))
    simpa [W] using off
  have apart (i : Fin s) z : f (e i) ≠ w (mapW z) := by
    intro eq
    have ex : ∃ k, w k = f (e i) := ⟨_,eq.symm⟩
    have ident : ex.choose = mapW z := hw (ex.choose_spec.trans eq)
    have mt : mate (e i) = e z.1.val.1 := by
      dsimp only [mate]
      rw [dif_pos ex,ident]
    have ne : e i ≠ e z.1.val.1 := by
      intro h
      exact (left (mapW z)).ne (by simpa only [h] using eq)
    exact ind _ (mem i) _ (mem _) ne mt
  let L : Option (Fin s) → V := Option.elim' y (fun i => f (e i))
  let B : Option ({p : Fin s × Fin s // p.1 < p.2} × Fin 2) → V := Option.elim' x (fun z => w (mapW z))
  have lij : Function.Injective L := by
    rintro (_|i) (_|j) h
    · rfl
    · exact ((freshF j).2 h.symm).elim
    · exact ((freshF i).2 h).elim
    · exact congrArg some (e.injective (hf h))
  have bij : Function.Injective B := by
    rintro (_|i) (_|j) h
    · rfl
    · exact ((freshW j).1 h.symm).elim
    · exact ((freshW i).1 h).elim
    · exact congrArg some (injW (hw h))
  have dis : ∀ i z, L i ≠ B z := by
    rintro (_|i) (_|z)
    · exact xy.ne.symm
    · exact (freshW z).2.symm
    · exact (freshF i).1
    · exact apart i z
  have keep (i z) (inc : ∀ j p k, i = some j → z = some (p,k) → j = p.1.1 ∨ j = p.1.2) :
      G.Adj (L i) (B z) := by
    cases i with
    | none => cases z with
      | none => exact xy.symm
      | some z => exact wy (mapW z)
    | some i => cases z with
      | none => exact (fx (e i)).symm
      | some z =>
        rcases inc i z.1 z.2 rfl rfl with h | h
        · subst i; exact left (mapW z)
        · subst i; exact right (mapW z)
  refine ⟨⟨⟨Sum.elim L B,?_⟩,?_⟩⟩
  · intro a b h
    rw [SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · obtain ⟨i,z,rfl,rfl,inc⟩ := h
      exact keep i z inc
    · obtain ⟨i,z,rfl,rfl,inc⟩ := h
      exact (keep i z inc).symm
  · rintro (i|z) (j|w') h
    · exact congrArg Sum.inl (lij h)
    · exact (dis i w' h).elim
    · exact (dis j z h.symm).elim
    · exact congrArg Sum.inr (bij h)

end E713EdgeLink
namespace E713EdgeLink

/-- A copy in the labelled bipartite link has all branches on one side.
Projection can identify vertices only across the two sides. -/
lemma from_link {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (x y : V) (xy : G.Adj x y)
    (π : W → V) (side : W → Bool)
    (inj : ∀ a b, side a = side b → π a = π b → a = b)
    (rows : ∀ a, side a = false → G.Adj x (π a)) (cols : ∀ a, side a = true → G.Adj y (π a))
    (bip : ∀ a b, H.Adj a b → side a ≠ side b) (edges : ∀ a b, H.Adj a b → G.Adj (π a) (π b))
    (s R : ℕ) (hs : 2 ≤ s) (size : 3*s+4 ≤ R)
    (copy : SimpleGraph.fromRel (fun (u v : Fin R ⊕ ({p : Fin R × Fin R // p.1 < p.2} × Fin 2)) =>
      ∃ i p k, u = Sum.inl i ∧ v = Sum.inr (p,k) ∧ (i = p.1.1 ∨ i = p.1.2)) ⊑ H) :
    SimpleGraph.fromRel (fun (a b : Option (Fin s) ⊕ Option ({p : Fin s × Fin s // p.1 < p.2} × Fin 2)) =>
      ∃ i t, a = Sum.inl i ∧ b = Sum.inr t ∧
        ∀ j p k, i = some j → t = some (p,k) → j = p.1.1 ∨ j = p.1.2) ⊑ G := by
  obtain ⟨e⟩ := copy
  let f (i : Fin R) := e (Sum.inl i)
  let w (z : {p : Fin R × Fin R // p.1 < p.2} × Fin 2) := e (Sum.inr z)
  have adj (i : Fin R) z (hi : i = z.1.val.1 ∨ i = z.1.val.2) : H.Adj (f i) (w z) := by
    apply e.toHom.map_rel'
    rw [SimpleGraph.fromRel_adj]
    exact ⟨Sum.inl_ne_inr,Or.inl ⟨i,z.1,z.2,rfl,rfl,hi⟩⟩
  let i₀ : Fin R := ⟨0, by omega⟩
  have fside (i : Fin R) : side (f i) = side (f i₀) := by
    by_cases hi : i = i₀
    · rw [hi]
    have lt : i₀ < i := by
      change 0 < i.val
      by_contra! hn
      exact hi (Fin.ext (by change i.val = 0; omega))
    let p : {p : Fin R × Fin R // p.1 < p.2} := ⟨(i₀,i),lt⟩
    have a := bip _ _ (adj i (p,0) (Or.inr rfl))
    have b := bip _ _ (adj i₀ (p,0) (Or.inl rfl))
    cases h : side (w (p,0)) <;> cases h₁ : side (f i) <;> cases h₂ : side (f i₀) <;> simp_all
  have wside z : side (w z) = !(side (f i₀)) := by
    have h := bip _ _ (adj z.1.val.1 z (Or.inl rfl))
    rw [fside] at h
    cases h₁ : side (f i₀) <;> cases h₂ : side (w z) <;> simp_all
  have hf : Function.Injective (π ∘ f) := fun i j hij =>
    Sum.inl.inj (e.injective (inj _ _ ((fside i).trans (fside j).symm) hij))
  have hw : Function.Injective (π ∘ w) := fun a b hab =>
    Sum.inr.inj (e.injective (inj _ _ ((wside a).trans (wside b).symm) hab))
  have left (z) := edges _ _ (adj z.1.val.1 z (Or.inl rfl))
  have right (z) := edges _ _ (adj z.1.val.2 z (Or.inr rfl))
  cases h : side (f i₀) with
  | false =>
    exact rooted_copy G x y xy s R size (π ∘ f) (π ∘ w) hf hw
      (fun i => rows _ ((fside i).trans h)) (fun z => cols _ (by rw [wside,h]; rfl)) left right
  | true =>
    exact rooted_copy G y x xy.symm s R size (π ∘ f) (π ∘ w) hf hw
      (fun i => cols _ ((fside i).trans h)) (fun z => rows _ (by rw [wside,h]; rfl)) left right

end E713EdgeLink
open SimpleGraph Finset Filter
open scoped Classical Topology

namespace E713EdgeLink

private lemma sum_degrees_incidence {A B : Type} [Fintype A] [Fintype B]
    (H : SimpleGraph (A ⊕ B)) (hAA : ∀ i j : A, ¬ H.Adj (.inl i) (.inl j))
    (hBB : ∀ i j : B, ¬ H.Adj (.inr i) (.inr j)) :
    let P := univ.map (Function.Embedding.inl : A ↪ A ⊕ B)
    let Q := univ.map (Function.Embedding.inr : B ↪ A ⊕ B)
    (∑ u ∈ P, (H.degree u : ℝ)) = (∑ i : A, ∑ j : B, if H.Adj (.inl i) (.inr j) then (1:ℝ) else 0) ∧
    (∑ u ∈ Q, (H.degree u : ℝ)) = (∑ i : A, ∑ j : B, if H.Adj (.inl i) (.inr j) then (1:ℝ) else 0) := by
  have deg (u : A ⊕ B) : (H.degree u : ℝ) = ∑ v, if H.Adj u v then (1:ℝ) else 0 := by
    rw [sum_boole]
    have eq : univ.filter (fun v => H.Adj u v) = H.neighborFinset u := by ext v; simp
    rw [eq,card_neighborFinset_eq_degree]
  constructor
  · rw [sum_map]
    apply sum_congr rfl
    intro a _
    rw [deg,Fintype.sum_sum_type]
    simp [hAA]
  · rw [sum_map,sum_comm (s := (univ : Finset A)) (t := (univ : Finset B))]
    apply sum_congr rfl
    intro b _
    rw [deg,Fintype.sum_sum_type]
    simp [hBB,H.adj_comm]

private lemma walk_neighbors {V : Type} [Fintype V] (G : SimpleGraph V) (x y : V) :
    let a := fun u v => if G.Adj u v then (1:ℝ) else 0
    (∑ p, ∑ q, a x p*a p q*a q y) =
      ∑ p : G.neighborFinset x, ∑ q : G.neighborFinset y, a p.val q.val := by
  let a := fun u v => if G.Adj u v then (1:ℝ) else 0
  change _ = ∑ p : G.neighborFinset x, ∑ q : G.neighborFinset y, a p.val q.val
  have outer : (∑ p : G.neighborFinset x, ∑ q : G.neighborFinset y, a p.val q.val) =
      ∑ p ∈ G.neighborFinset x, ∑ q ∈ G.neighborFinset y, a p q := by
    calc _ = ∑ p ∈ G.neighborFinset x, ∑ q : G.neighborFinset y, a p q.val :=
           Finset.sum_coe_sort _ (fun p : V => ∑ q : G.neighborFinset y, a p q.val)
         _ = _ := sum_congr rfl (fun p _ => Finset.sum_coe_sort _ (a p))
  rw [outer]
  have nb (v : V) : G.neighborFinset v = univ.filter (G.Adj v) := by ext u; simp
  simp_rw [nb,sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases xp : G.Adj x p
  · simp only [xp,if_true,one_mul]
    apply sum_congr rfl
    intro q _
    by_cases yq : G.Adj y q
    · simp [a,xp,yq,yq.symm]
    · simp [a,xp,yq,show ¬ G.Adj q y from fun h => yq h.symm]
  · simp [xp]

/-- The two labelled sides may overlap as physical vertices. A copy in
either orientation of the labelled graph projects to a rooted physical copy
after passing to an independent set of branch indices. -/
lemma local_from_rectangle
    (rect : ∀ (r : ℕ), 2 ≤ r → ∀ η : ℝ, 0 < η → ∃ D : ℕ,
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (A B : Finset V),
      Fintype.card V ≤ A.card + B.card → A.card ≤ B.card → B.card ≤ A.card^2 →
      D ≤ A.card →
      (SimpleGraph.fromRel (fun (u v : Fin r ⊕ ({p : Fin r × Fin r // p.1 < p.2} × Fin 2)) =>
        ∃ i p k, u = Sum.inl i ∧ v = Sum.inr (p,k) ∧ (i = p.1.1 ∨ i = p.1.2))).Free G →
      (∀ x ∈ A, ∀ y, G.Adj x y → y ∈ B) →
      ∑ v ∈ A, (G.degree v : ℝ) ≤ (1+η)*((A.card : ℝ)*(B.card : ℝ))^(3/4 : ℝ)) :
    ∀ s : ℕ, 2 ≤ s → ∀ η : ℝ, 0 < η → ∃ D : ℕ,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (SimpleGraph.fromRel (fun (a b : Option (Fin s) ⊕ Option ({p : Fin s × Fin s // p.1 < p.2} × Fin 2)) =>
      ∃ i w, a = Sum.inl i ∧ b = Sum.inr w ∧
        ∀ j p k, i = some j → w = some (p,k) → j = p.1.1 ∨ j = p.1.2)).Free G →
    let a := fun u v => if G.Adj u v then (1 : ℝ) else 0
    ∀ x y, G.Adj x y → D ≤ G.degree x → D ≤ G.degree y →
      Fintype.card V ≤ (G.degree x)^2 → Fintype.card V ≤ (G.degree y)^2 →
      (∑ p, ∑ q, a x p * a p q * a q y) ≤
        (1+η)*((G.degree x : ℝ)*(G.degree y : ℝ))^(3/4 : ℝ) := by
  intro s hs η he
  let R := 3*s+4
  obtain ⟨D,bound⟩ := rect R (by dsimp [R]; omega) η he
  refine ⟨D,?_⟩
  intro V _ G free ind x y xy dx dy nx ny
  let A := G.neighborFinset x
  let B := G.neighborFinset y
  let W := A ⊕ B
  let π : W → V := Sum.elim Subtype.val Subtype.val
  let side : W → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let H : SimpleGraph W := {
    Adj u v := side u ≠ side v ∧ G.Adj (π u) (π v)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  let P := univ.map (Function.Embedding.inl : (↑A) ↪ W)
  let Q := univ.map (Function.Embedding.inr : (↑B) ↪ W)
  have pcard : P.card = G.degree x := by simp [P,A]
  have qcard : Q.card = G.degree y := by simp [Q,B]
  have order : Fintype.card W = P.card + Q.card := by simp [W,P,Q]
  have hp : P.card ≤ Fintype.card V := pcard ▸ (G.degree_lt_card_verts x).le
  have hq : Q.card ≤ Fintype.card V := qcard ▸ (G.degree_lt_card_verts y).le
  have hf : (SimpleGraph.fromRel (fun (u v : Fin R ⊕ ({p : Fin R × Fin R // p.1 < p.2} × Fin 2)) =>
      ∃ i p k, u = Sum.inl i ∧ v = Sum.inr (p,k) ∧ (i = p.1.1 ∨ i = p.1.2))).Free H := by
    intro copy
    apply free
    apply from_link G H x y xy π side _ _ _ (fun _ _ h => h.1) (fun _ _ h => h.2) s R hs le_rfl copy
    · rintro (a|a) (b|b) h eq
      · exact congrArg Sum.inl (Subtype.ext eq)
      · contradiction
      · contradiction
      · exact congrArg Sum.inr (Subtype.ext eq)
    · rintro (a|b) h
      · exact (G.mem_neighborFinset x _).mp a.property
      · simp [side] at h
    · rintro (a|b) h
      · simp [side] at h
      · exact (G.mem_neighborFinset y _).mp b.property
  have p2q : ∀ u ∈ P, ∀ v, H.Adj u v → v ∈ Q := by
    intro u hu v huv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hu
    cases v with
    | inl j => exact (huv.1 rfl).elim
    | inr j => exact mem_map.mpr ⟨j,mem_univ _,rfl⟩
  have q2p : ∀ u ∈ Q, ∀ v, H.Adj u v → v ∈ P := by
    intro u hu v huv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hu
    cases v with
    | inr j => exact (huv.1 rfl).elim
    | inl j => exact mem_map.mpr ⟨j,mem_univ _,rfl⟩
  letI : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  have hsum := sum_degrees_incidence H (fun _ _ h => h.1 rfl) (fun _ _ h => h.1 rfl)
  have hov : (∑ i : A, ∑ j : B, if H.Adj (.inl i) (.inr j) then (1:ℝ) else 0) =
      ∑ i : A, ∑ j : B, if G.Adj i.val j.val then (1:ℝ) else 0 := by
    simp [H,π,side]
  dsimp only [ind]
  rw [walk_neighbors]
  rcases le_total P.card Q.card with h | h
  · have est := bound W H P Q order.le h (hq.trans (pcard.symm ▸ nx)) (pcard.symm ▸ dx) hf p2q
    rw [pcard,qcard] at est
    exact (hov.symm.trans hsum.1.symm).le.trans est
  · have ord : Fintype.card W ≤ Q.card + P.card := by rw [add_comm,order]
    have est := bound W H Q P ord h (hp.trans (qcard.symm ▸ ny)) (qcard.symm ▸ dy) hf q2p
    rw [qcard,pcard,mul_comm (G.degree y : ℝ)] at est
    exact (hov.symm.trans hsum.2.symm).le.trans est

end E713EdgeLink

open SimpleGraph Finset Filter
open scoped Classical Topology

namespace E713FourWalk
variable {V : Type} [Fintype V]

private lemma cs_pairs (U : Finset V) (g : V → ℝ) (hg : ∀ x ∈ U, 0 < g x) (h : V → V → ℝ) :
    (∑ x ∈ U, ∑ y ∈ U, h x y)^2 ≤
      (∑ x ∈ U, ∑ y ∈ U, g x * g y * (h x y)^2) * (∑ x ∈ U, (g x)⁻¹)^2 := by
  have key := sum_sq_le_sum_mul_sum_of_sq_eq_mul (U ×ˢ U)
    (r := fun p : V × V => h p.1 p.2)
    (f := fun p : V × V => g p.1 * g p.2 * (h p.1 p.2)^2)
    (g := fun p : V × V => (g p.1)⁻¹ * (g p.2)⁻¹)
    (fun p hp => by
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      have := hg _ h1
      have := hg _ h2
      positivity)
    (fun p hp => by
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      have := hg _ h1
      have := hg _ h2
      positivity)
    (fun p hp => by
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      have e1 := (hg _ h1).ne'
      have e2 := (hg _ h2).ne'
      field_simp)
  rw [sum_product, sum_product, sum_product] at key
  have e : ∑ x ∈ U, ∑ y ∈ U, (g x)⁻¹ * (g y)⁻¹ = (∑ x ∈ U, (g x)⁻¹)^2 := by
    rw [sq, sum_mul_sum]
  rw [e] at key
  exact key

private lemma c_pt (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    r^3 * t^10 + r^10 * t^3 ≤ r^13 + t^13 := by
  have key : 0 ≤ (r^3 - t^3) * (r^10 - t^10) := by
    rcases le_total r t with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hr h 3))
        (sub_nonpos.mpr (pow_le_pow_left₀ hr h 10))
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ht h 3))
        (sub_nonneg.mpr (pow_le_pow_left₀ ht h 10))
  have e : (r^3 - t^3) * (r^10 - t^10) = r^13 + t^13 - (r^3 * t^10 + r^10 * t^3) := by ring
  linarith

private lemma c_cheb (U : Finset V) (ρ : V → ℝ) (hρ : ∀ x ∈ U, 0 < ρ x) :
    (∑ x ∈ U, ρ x^3) * (∑ x ∈ U, ρ x^10) ≤ (U.card:ℝ) * ∑ x ∈ U, ρ x^13 := by
  have h : ∑ x ∈ U, ∑ y ∈ U, (ρ x^3 * ρ y^10 + ρ x^10 * ρ y^3) ≤
      ∑ x ∈ U, ∑ y ∈ U, (ρ x^13 + ρ y^13) :=
    sum_le_sum (fun x hx => sum_le_sum (fun y hy =>
      c_pt (ρ x) (ρ y) (hρ x hx).le (hρ y hy).le))
  have e1 : ∑ x ∈ U, ∑ y ∈ U, (ρ x^3 * ρ y^10 + ρ x^10 * ρ y^3) =
      2 * ((∑ x ∈ U, ρ x^3) * (∑ x ∈ U, ρ x^10)) := by
    simp_rw [sum_add_distrib]
    rw [← sum_mul_sum, ← sum_mul_sum]
    ring
  have e2 : ∑ x ∈ U, ∑ y ∈ U, (ρ x^13 + ρ y^13) = 2 * ((U.card:ℝ) * ∑ x ∈ U, ρ x^13) := by
    simp_rw [sum_add_distrib]
    simp only [sum_const, nsmul_eq_mul]
    rw [← mul_sum]
    ring
  rw [e1, e2] at h
  linarith

private lemma c_tang (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) : 5 * t^2 * r^8 ≤ 4 * r^10 + t^10 := by
  have e : 4 * r^10 + t^10 - 5 * t^2 * r^8 =
      (r^2 - t^2)^2 * (4 * r^6 + 3 * t^2 * r^4 + 2 * t^4 * r^2 + t^6) := by ring
  have h : 0 ≤ (r^2 - t^2)^2 * (4 * r^6 + 3 * t^2 * r^4 + 2 * t^4 * r^2 + t^6) := by positivity
  linarith

private lemma c_mean (U : Finset V) (ρ : V → ℝ) (hρ : ∀ x ∈ U, 0 < ρ x) (t : ℝ) (ht : 0 < t)
    (hD : t^8 * (U.card:ℝ) = ∑ x ∈ U, ρ x^8) :
    (U.card:ℝ) * t^10 ≤ ∑ x ∈ U, ρ x^10 := by
  have h : ∑ x ∈ U, 5 * t^2 * ρ x^8 ≤ ∑ x ∈ U, (4 * ρ x^10 + t^10) :=
    sum_le_sum (fun x hx => c_tang (ρ x) t (hρ x hx).le ht.le)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← hD] at h
  have e : 5 * t^2 * (t^8 * (U.card:ℝ)) = 5 * ((U.card:ℝ) * t^10) := by ring
  linarith

private lemma c_div (A B C N S : ℝ) (hA : 0 < A) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hc : A * B ≤ N * C) (h1 : C^2 ≤ S * A^2) : B^2 ≤ N^2 * S := by
  have h2 : (A * B)^2 ≤ (N * C)^2 := pow_le_pow_left₀ (mul_nonneg hA.le hB) hc 2
  have h3 : N^2 * C^2 ≤ N^2 * (S * A^2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg N)
  have h4 : B^2 * A^2 ≤ (N^2 * S) * A^2 := by
    calc B^2 * A^2 = (A * B)^2 := by ring
      _ ≤ (N * C)^2 := h2
      _ = N^2 * C^2 := by ring
      _ ≤ N^2 * (S * A^2) := h3
      _ = (N^2 * S) * A^2 := by ring
  exact le_of_mul_le_mul_right h4 (by positivity)

private lemma c_fin (N D t P δ : ℝ) (hN : 0 < N) (ht : 0 < t) (hδ : 0 ≤ δ) (hD : t^8 * N = D)
    (hP : N * t^10 ≤ P) (hP2 : P^2 ≤ N^2 * ((1+δ) * D)) : D^3 ≤ (1+δ)^2 * N^5 := by
  have h1 : (N * t^10)^2 ≤ P^2 := pow_le_pow_left₀ (by positivity) hP 2
  have h2 : t^12 * (N^2 * t^8) ≤ ((1+δ) * N) * (N^2 * t^8) := by
    calc t^12 * (N^2 * t^8) = (N * t^10)^2 := by ring
      _ ≤ P^2 := h1
      _ ≤ N^2 * ((1+δ) * D) := hP2
      _ = ((1+δ) * N) * (N^2 * t^8) := by rw [← hD]; ring
  have h3 : t^12 ≤ (1+δ) * N := le_of_mul_le_mul_right h2 (by positivity)
  have h4 : (t^12)^2 ≤ ((1+δ) * N)^2 := pow_le_pow_left₀ (by positivity) h3 2
  have h5 : N^3 * (t^12)^2 ≤ N^3 * ((1+δ) * N)^2 := mul_le_mul_of_nonneg_left h4 (by positivity)
  calc D^3 = N^3 * (t^12)^2 := by rw [← hD]; ring
    _ ≤ N^3 * ((1+δ) * N)^2 := h5
    _ = (1+δ)^2 * N^5 := by ring

private lemma chain (U : Finset V) (ρ : V → ℝ) (hρ : ∀ x ∈ U, 0 < ρ x) (S δ : ℝ) (hδ : 0 ≤ δ)
    (h1 : (∑ x ∈ U, ρ x^13)^2 ≤ S * (∑ x ∈ U, ρ x^3)^2)
    (h2 : S ≤ (1+δ) * ∑ x ∈ U, ρ x^8) :
    (∑ x ∈ U, ρ x^8)^3 ≤ (1+δ)^2 * (U.card:ℝ)^5 := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp
  have hN : (0:ℝ) < (U.card:ℝ) := by exact_mod_cast hne.card_pos
  have hA : 0 < ∑ x ∈ U, ρ x^3 := sum_pos (fun x hx => pow_pos (hρ x hx) 3) hne
  have hB : 0 ≤ ∑ x ∈ U, ρ x^10 := sum_nonneg (fun x hx => (pow_pos (hρ x hx) 10).le)
  have hDp : 0 < ∑ x ∈ U, ρ x^8 := sum_pos (fun x hx => pow_pos (hρ x hx) 8) hne
  obtain ⟨D, hDe⟩ : ∃ D : ℝ, D = ∑ x ∈ U, ρ x^8 := ⟨_, rfl⟩
  rw [← hDe] at h2 hDp ⊢
  have hq : 0 < D / (U.card:ℝ) := div_pos hDp hN
  obtain ⟨t, ht, ht8⟩ : ∃ t : ℝ, 0 < t ∧ t^8 = D / (U.card:ℝ) := by
    refine ⟨Real.sqrt (Real.sqrt (Real.sqrt (D / (U.card:ℝ)))), ?_, ?_⟩
    · exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hq))
    · have e : ∀ z : ℝ, z^8 = ((z^2)^2)^2 := fun z => by ring
      rw [e, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt hq.le]
  have hD : t^8 * (U.card:ℝ) = D := by
    rw [ht8]
    field_simp
  have hmean := c_mean U ρ hρ t ht (by rw [hD, hDe])
  have hch := c_cheb U ρ hρ
  have hdiv := c_div _ _ _ (U.card:ℝ) S hA hB hN.le hch h1
  have hP2 : (∑ x ∈ U, ρ x^10)^2 ≤ (U.card:ℝ)^2 * ((1+δ) * D) :=
    hdiv.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  exact c_fin (U.card:ℝ) D t _ δ hN ht hδ hD hmean hP2

set_option maxHeartbeats 1800000 in
private lemma walk_cs (a : V → V → ℝ) (a_symm : ∀ u v, a u v = a v u)
    (a_nonneg : ∀ u v, 0 ≤ a u v) (a_sq : ∀ u v, a u v * a u v = a u v)
    (g : V → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x, ∑ y, g x * g y * (∑ u, a x u * a u y * g u)^2 ≤
      ∑ x, ∑ y, a x y * (g x)^2 * (g y)^2 * (∑ p, ∑ q, a x p * a p q * a q y) := by
  let w3 (x y : V) : ℝ := ∑ p, ∑ q, a x p * a p q * a q y

  let hh (g : V → ℝ) (x y : V) : ℝ := ∑ u, a x u * a u y * g u

  let w_cw (g : V → ℝ) (p y : V) : ℝ := ∑ x, a p x * a x y * (g x)^2

  let w_cc (p y : V) : ℝ := ∑ q, a p q * a q y

  have w_cw_symm (g : V → ℝ) (p y : V) : w_cw g p y = w_cw g y p := by
    unfold w_cw
    refine sum_congr rfl (fun x _ => ?_)
    rw [a_symm p x, a_symm x y]
    ring

  have w_cc_symm (p y : V) : w_cc p y = w_cc y p := by
    unfold w_cc
    refine sum_congr rfl (fun x _ => ?_)
    rw [a_symm p x, a_symm x y]
    ring

  have w_cw_nonneg (g : V → ℝ) (p y : V) : 0 ≤ w_cw g p y :=
    sum_nonneg (fun x _ => mul_nonneg (mul_nonneg (a_nonneg p x) (a_nonneg x y)) (sq_nonneg _))

  have w_cc_nonneg (p y : V) : 0 ≤ w_cc p y :=
    sum_nonneg (fun x _ => mul_nonneg (a_nonneg p x) (a_nonneg x y))

  have w_hh_sq (g : V → ℝ) (p y : V) : (hh g p y)^2 ≤ w_cw g p y * w_cc p y := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset V)
      (fun u => a p u * a u y * g u) (fun u => a p u * a u y)
    have idem : ∀ u, (a p u * a u y) * (a p u * a u y) = a p u * a u y := by
      intro u
      calc (a p u * a u y) * (a p u * a u y)
          = (a p u * a p u) * (a u y * a u y) := by ring
        _ = a p u * a u y := by rw [a_sq, a_sq]
    have e1 : ∑ u, (a p u * a u y * g u) * (a p u * a u y) = hh g p y := by
      unfold hh
      refine sum_congr rfl (fun u _ => ?_)
      calc (a p u * a u y * g u) * (a p u * a u y)
          = ((a p u * a u y) * (a p u * a u y)) * g u := by ring
        _ = a p u * a u y * g u := by rw [idem]
    have e2 : ∑ u, (a p u * a u y * g u)^2 = w_cw g p y := by
      unfold w_cw
      refine sum_congr rfl (fun u _ => ?_)
      calc (a p u * a u y * g u)^2
          = ((a p u * a u y) * (a p u * a u y)) * (g u)^2 := by ring
        _ = a p u * a u y * (g u)^2 := by rw [idem]
    have e3 : ∑ u, (a p u * a u y)^2 = w_cc p y := by
      unfold w_cc
      refine sum_congr rfl (fun u _ => ?_)
      rw [sq, idem]
    rw [e1, e2, e3] at h
    exact h

  have w_rhs (g : V → ℝ) :
      ∑ x, ∑ y, a x y * (g x)^2 * (g y)^2 * w3 x y =
        ∑ p, ∑ y, (g y)^2 * (w_cw g p y * w_cc p y) := by
    have s1 : ∑ x, ∑ y, a x y * (g x)^2 * (g y)^2 * w3 x y =
        ∑ x, ∑ y, ∑ p, ∑ q, (g y)^2 * ((a p x * a x y * (g x)^2) * (a p q * a q y)) := by
      refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
      unfold w3
      rw [mul_sum]
      refine sum_congr rfl (fun p _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl (fun q _ => ?_)
      rw [a_symm p x]
      ring
    have s2 : ∑ x, ∑ y, ∑ p, ∑ q, (g y)^2 * ((a p x * a x y * (g x)^2) * (a p q * a q y)) =
        ∑ p, ∑ y, ∑ x, ∑ q, (g y)^2 * ((a p x * a x y * (g x)^2) * (a p q * a q y)) := by
      rw [sum_congr rfl (fun x _ => sum_comm), sum_comm]
      exact sum_congr rfl (fun p _ => sum_comm)
    rw [s1, s2]
    refine sum_congr rfl (fun p _ => sum_congr rfl (fun y _ => ?_))
    unfold w_cw w_cc
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl (fun x _ => ?_)
    rw [mul_sum]

  change ∑ x, ∑ y, g x * g y * (hh g x y)^2 ≤ ∑ x, ∑ y, a x y * (g x)^2 * (g y)^2 * w3 x y
  have e1 := w_rhs g
  have e2 : ∑ p, ∑ y, (g y)^2 * (w_cw g p y * w_cc p y) =
      ∑ p, ∑ y, (g p)^2 * (w_cw g p y * w_cc p y) := by
    rw [sum_comm]
    refine sum_congr rfl (fun p _ => sum_congr rfl (fun y _ => ?_))
    rw [w_cw_symm g y p, w_cc_symm y p]
  have pt : ∀ p y : V, g p * g y * (hh g p y)^2 ≤
      ((g y)^2 * (w_cw g p y * w_cc p y) + (g p)^2 * (w_cw g p y * w_cc p y)) / 2 := by
    intro p y
    have h1 := w_hh_sq g p y
    have h2 : 0 ≤ w_cw g p y * w_cc p y := mul_nonneg (w_cw_nonneg g p y) (w_cc_nonneg p y)
    have h3 : g p * g y * (hh g p y)^2 ≤ g p * g y * (w_cw g p y * w_cc p y) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg (hg p) (hg y))
    have h4 : 0 ≤ (g p - g y)^2 * (w_cw g p y * w_cc p y) := mul_nonneg (sq_nonneg _) h2
    nlinarith
  have h5 : ∑ p, ∑ y, g p * g y * (hh g p y)^2 ≤
      ∑ p, ∑ y, ((g y)^2 * (w_cw g p y * w_cc p y) +
        (g p)^2 * (w_cw g p y * w_cc p y)) / 2 :=
    sum_le_sum (fun p _ => sum_le_sum (fun y _ => pt p y))
  have h6 : ∑ p, ∑ y, ((g y)^2 * (w_cw g p y * w_cc p y) +
        (g p)^2 * (w_cw g p y * w_cc p y)) / 2 =
      (∑ p, ∑ y, (g y)^2 * (w_cw g p y * w_cc p y) +
        ∑ p, ∑ y, (g p)^2 * (w_cw g p y * w_cc p y)) / 2 := by
    rw [← sum_add_distrib, sum_div]
    refine sum_congr rfl (fun p _ => ?_)
    rw [← sum_add_distrib, sum_div]
  rw [h6, ← e2, ← e1] at h5
  linarith

set_option maxHeartbeats 1800000 in
private lemma globalBound (G : SimpleGraph V) (δ : ℝ) (hδ : 0 ≤ δ)
    (localWalk : ∀ x y, G.Adj x y →
      (∑ p, ∑ q, (if G.Adj x p then (1:ℝ) else 0) * (if G.Adj p q then 1 else 0) *
        (if G.Adj q y then 1 else 0)) ≤ (1+δ)*((G.degree x : ℝ)*(G.degree y : ℝ))^(3/4:ℝ)) :
    (2*(G.edgeFinset.card : ℝ))^3 ≤ (1+δ)^2 * (Fintype.card V : ℝ)^5 := by
  let a (u x : V) : ℝ := if G.Adj u x then 1 else 0

  let d (x : V) : ℝ := ∑ u, a u x

  let w3 (x y : V) : ℝ := ∑ p, ∑ q, a x p * a p q * a q y

  let hh (g : V → ℝ) (x y : V) : ℝ := ∑ u, a x u * a u y * g u

  have a_symm (u x : V) : a u x = a x u := by
    unfold a; simp [G.adj_comm]

  have a_nonneg (u x : V) : 0 ≤ a u x := by
    unfold a; split_ifs <;> norm_num

  have a_sq (u x : V) : a u x * a u x = a u x := by
    unfold a; split_ifs <;> norm_num

  have d_nonneg (x : V) : 0 ≤ d x := sum_nonneg (fun u _ => a_nonneg u x)

  have d_eq_degree (x : V) : d x = G.degree x := by
    unfold d a
    rw [sum_boole]
    have e : univ.filter (fun u => G.Adj u x) = G.neighborFinset x := by
      ext u
      simp [G.adj_comm]
    rw [e, card_neighborFinset_eq_degree]

  have d_eq' (x : V) : d x = ∑ u, a x u := by
    unfold d; exact sum_congr rfl (fun u _ => a_symm u x)

  have hh_sum (g : V → ℝ) : ∑ x, ∑ y, hh g x y = ∑ u, g u * (d u)^2 := by
    unfold hh
    rw [sum_congr rfl (fun x _ => sum_comm), sum_comm]
    refine sum_congr rfl (fun u _ => ?_)
    have h1 : ∀ x : V, ∑ y, a x u * a u y * g u = a x u * (d u * g u) := by
      intro x
      rw [← sum_mul, ← mul_sum, ← d_eq']
      ring
    rw [sum_congr rfl (fun x _ => h1 x), ← sum_mul]
    have h2 : ∑ x, a x u = d u := rfl
    rw [h2]
    ring

  have g_iso (x : V) (hx : d x = 0) (u : V) : a x u = 0 := by
    have h := (sum_eq_zero_iff_of_nonneg (fun u _ => a_nonneg u x)).mp
      (by unfold d at hx; exact hx) u (mem_univ _)
    rw [a_symm]
    exact h

  have g_adj_pos (x y : V) (hxy : G.Adj x y) : 0 < d x := by
    have h1 : a y x = 1 := by unfold a; rw [if_pos hxy.symm]
    have h2 : a y x ≤ d x := by
      unfold d
      exact single_le_sum (fun u _ => a_nonneg u x) (mem_univ y)
    linarith

  let ρ (x : V) := (d x)^(1/8:ℝ)
  have hρ (x : V) (hx : 0 < d x) : 0 < ρ x ∧ ρ x^8 = d x := by
    refine ⟨Real.rpow_pos_of_pos hx _, ?_⟩
    dsimp only [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have hloc (x y : V) (hxy : G.Adj x y) : w3 x y ≤ (1+δ)*(ρ x * ρ y)^6 := by
    have h := localWalk x y hxy
    rw [← d_eq_degree, ← d_eq_degree] at h
    dsimp only [ρ]
    rw [← Real.mul_rpow (d_nonneg _) (d_nonneg _), ← Real.rpow_natCast,
      ← Real.rpow_mul (mul_nonneg (d_nonneg _) (d_nonneg _))]
    convert h using 2 <;> norm_num
  have total : ∑ x, d x = 2 * (G.edgeFinset.card : ℝ) := by
    simp_rw [d_eq_degree]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [← total]
  obtain ⟨U, hU⟩ : ∃ U : Finset V, U = univ.filter (fun x => 0 < d x) := ⟨_, rfl⟩
  have memU : ∀ x, x ∈ U ↔ 0 < d x := by
    intro x
    rw [hU, mem_filter]
    simp
  have notU : ∀ x, x ∉ U → d x = 0 := by
    intro x hx
    have h := d_nonneg x
    by_contra hne
    exact hx ((memU x).mpr (lt_of_le_of_ne h (Ne.symm hne)))
  obtain ⟨g, hg⟩ : ∃ g : V → ℝ, ∀ x, g x = if 0 < d x then (ρ x^3)⁻¹ else 0 :=
    ⟨fun x => if 0 < d x then (ρ x^3)⁻¹ else 0, fun _ => rfl⟩
  have gU : ∀ x ∈ U, g x = (ρ x^3)⁻¹ := by
    intro x hx
    rw [hg, if_pos ((memU x).mp hx)]
  have gpos : ∀ x ∈ U, 0 < g x := by
    intro x hx
    rw [gU x hx]
    exact inv_pos.mpr (pow_pos (hρ x ((memU x).mp hx)).1 3)
  have gnn : ∀ x, 0 ≤ g x := by
    intro x
    by_cases hx : x ∈ U
    · exact (gpos x hx).le
    · rw [hg, if_neg (fun h => hx ((memU x).mpr h))]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ x, ∑ y, a x y * (g x)^2 * (g y)^2 * w3 x y := ⟨_, rfl⟩
  have hwalk := walk_cs a a_symm a_nonneg a_sq g gnn
  change (∑ x, ∑ y, g x * g y * (hh g x y)^2) ≤ ∑ x, ∑ y, a x y * (g x)^2 * (g y)^2 * w3 x y at hwalk
  rw [← hS] at hwalk
  have hh0 : ∀ x y, x ∉ U → hh g x y = 0 := by
    intro x y hx
    unfold hh
    apply sum_eq_zero
    intro u _
    rw [g_iso x (notU x hx) u]
    ring
  have hh0' : ∀ x y, y ∉ U → hh g x y = 0 := by
    intro x y hy
    unfold hh
    apply sum_eq_zero
    intro u _
    have h : a u y = 0 := by
      rw [a_symm]
      exact g_iso y (notU y hy) u
    rw [h]
    ring
  have e1 : ∑ x ∈ U, ∑ y ∈ U, hh g x y = ∑ u ∈ U, ρ u^13 := by
    have s1 : ∑ x ∈ U, ∑ y ∈ U, hh g x y = ∑ x, ∑ y, hh g x y :=
      (sum_congr rfl (fun x _ => sum_subset (subset_univ U) (fun y _ hy => hh0' x y hy))).trans
        (sum_subset (subset_univ U) (fun x _ hx => sum_eq_zero (fun y _ => hh0 x y hx)))
    have s2 : ∑ u ∈ U, g u * (d u)^2 = ∑ u, g u * (d u)^2 :=
      sum_subset (subset_univ U) (fun u _ hu => by rw [notU u hu]; ring)
    rw [s1, hh_sum, ← s2]
    refine sum_congr rfl (fun u hu => ?_)
    obtain ⟨hp, h8⟩ := hρ u ((memU u).mp hu)
    rw [gU u hu, ← h8]
    field_simp
  have e2 : ∑ x ∈ U, ∑ y ∈ U, g x * g y * (hh g x y)^2 ≤ S := by
    have t0 : ∀ x y, 0 ≤ g x * g y * (hh g x y)^2 := fun x y =>
      mul_nonneg (mul_nonneg (gnn x) (gnn y)) (sq_nonneg _)
    have s1 : ∑ x ∈ U, ∑ y ∈ U, g x * g y * (hh g x y)^2 ≤
        ∑ x ∈ U, ∑ y, g x * g y * (hh g x y)^2 :=
      sum_le_sum (fun x _ => sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun y _ _ => t0 x y))
    have s2 : ∑ x ∈ U, ∑ y, g x * g y * (hh g x y)^2 ≤
        ∑ x, ∑ y, g x * g y * (hh g x y)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ U)
        (fun x _ _ => sum_nonneg (fun y _ => t0 x y))
    linarith
  have e3 : ∑ x ∈ U, (g x)⁻¹ = ∑ x ∈ U, ρ x^3 :=
    sum_congr rfl (fun x hx => by rw [gU x hx, inv_inv])
  have hcs := cs_pairs U g gpos (hh g)
  rw [e1, e3] at hcs
  have h1 : (∑ x ∈ U, ρ x^13)^2 ≤ S * (∑ x ∈ U, ρ x^3)^2 :=
    hcs.trans (mul_le_mul_of_nonneg_right e2 (sq_nonneg _))
  have hD : ∑ x, d x = ∑ x ∈ U, ρ x^8 := by
    have s2 : ∑ u ∈ U, d u = ∑ u, d u :=
      sum_subset (subset_univ U) (fun u _ hu => notU u hu)
    rw [← s2]
    exact sum_congr rfl (fun u hu => (hρ u ((memU u).mp hu)).2.symm)
  have h2 : S ≤ (1+δ) * ∑ x ∈ U, ρ x^8 := by
    rw [← hD, hS]
    have pt : ∀ x y, a x y * (g x)^2 * (g y)^2 * w3 x y ≤ (1+δ) * a x y := by
      intro x y
      by_cases hxy : G.Adj x y
      · have hx := g_adj_pos x y hxy
        have hy := g_adj_pos y x hxy.symm
        obtain ⟨px, _⟩ := hρ x hx
        obtain ⟨py, _⟩ := hρ y hy
        have ha : a x y = 1 := by unfold a; rw [if_pos hxy]
        rw [ha, gU x ((memU x).mpr hx), gU y ((memU y).mpr hy)]
        have hl := hloc x y hxy
        have hc : (0:ℝ) ≤ ((ρ x^3)⁻¹)^2 * ((ρ y^3)⁻¹)^2 := by positivity
        have h3 := mul_le_mul_of_nonneg_left hl hc
        have h4 : ((ρ x^3)⁻¹)^2 * ((ρ y^3)⁻¹)^2 * ((1+δ) * (ρ x * ρ y)^6) = 1+δ := by
          field_simp
        nlinarith
      · have ha : a x y = 0 := by unfold a; rw [if_neg hxy]
        rw [ha]
        simp
    calc ∑ x, ∑ y, a x y * (g x)^2 * (g y)^2 * w3 x y
        ≤ ∑ x, ∑ y, (1+δ) * a x y := sum_le_sum (fun x _ => sum_le_sum (fun y _ => pt x y))
      _ = (1+δ) * ∑ x, d x := by
          rw [mul_sum]
          refine sum_congr rfl (fun x _ => ?_)
          rw [← mul_sum, d_eq']
  have hch := chain U ρ (fun x hx => (hρ x ((memU x).mp hx)).1) S δ hδ h1 h2
  rw [hD]
  refine hch.trans ?_
  have hc : (U.card:ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast card_le_univ U
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 5) (by positivity)

end E713FourWalk


namespace E713EdgeLink

private lemma prune {V : Type} [Fintype V] (G : SimpleGraph V) (q : ℕ) :
    ∃ U : Finset V, G.edgeFinset.card ≤ (G.induce (U : Set V)).edgeFinset.card + q*Fintype.card V ∧
      ∀ u : (U : Set V), q ≤ (G.induce (U : Set V)).degree u := by
  by_cases h : G.edgeFinset.card ≤ q*Fintype.card V
  · exact ⟨∅, by omega, fun u => False.elim (notMem_empty u.val u.property)⟩
  · obtain ⟨U,hU,hd⟩ := E713Prune.core_above G q (G.edgeFinset.card - q*Fintype.card V - 1) (by omega)
    exact ⟨U,by omega,hd⟩

end E713EdgeLink

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
  have localBound := E713EdgeLink.local_from_rectangle E713Rect.sharp_rectangle
  have walkBound : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (η : ℝ), 0 ≤ η →
    let a := fun u v => if G.Adj u v then (1 : ℝ) else 0
    (∀ x y, G.Adj x y → (∑ p, ∑ q, a x p * a p q * a q y) ≤
        (1+η)*((G.degree x : ℝ)*(G.degree y : ℝ))^(3/4 : ℝ)) →
    (2*(G.edgeFinset.card : ℝ))^3 ≤ (1+η)^2*(Fintype.card V : ℝ)^5 :=
    fun _ _ G η hη h => E713FourWalk.globalBound G η hη h
  intro s hs ε he
  obtain ⟨D,hD⟩ := localBound s hs (ε/2) (by positivity)
  let z (n : ℕ) := (n : ℝ)^(1/6 : ℝ)
  have top : Tendsto z atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/6)).comp tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually_ge_atTop 1, top.eventually_ge_atTop (D : ℝ),
    top.eventually_ge_atTop (8/ε)] with n hz1 hzD hzε
  have z6 : (z n)^6 = (n : ℝ) := by
    dsimp only [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have z10 : (z n)^10 = (n : ℝ)^(5/3 : ℝ) := by
    dsimp only [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  let q := ⌈(z n)^3⌉₊
  have qlo : (z n)^3 ≤ (q : ℝ) := Nat.le_ceil _
  have qhi : (q : ℝ) ≤ (z n)^3+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (z n)^3)).le
  have hDq : D ≤ q := by
    exact_mod_cast hzD.trans ((le_self_pow₀ hz1 (by norm_num : (3:ℕ) ≠ 0)).trans qlo)
  have hnq : n ≤ q^2 := by
    have := pow_le_pow_left₀ (by positivity) qlo 2
    rw [← pow_mul, show 3*2=6 by decide, z6] at this
    exact_mod_cast this
  have loss : 2*(q : ℝ)*n ≤ (ε/2)*(z n)^10 := by
    have z3 := one_le_pow₀ hz1 (n := 3)
    have hq : (q : ℝ) ≤ 2*(z n)^3 := by linarith
    have h8 : 8 ≤ ε * z n := by rwa [div_le_iff₀ he, mul_comm] at hzε
    have hq' := mul_le_mul_of_nonneg_right hq (pow_nonneg (by linarith : 0 ≤ z n) 6)
    have h8' := mul_le_mul_of_nonneg_right h8 (pow_nonneg (by linarith : 0 ≤ z n) 9)
    rw [← z6]; linarith
  have hnn : 0 ≤ (1+ε)*(1/2 : ℝ)*(n : ℝ)^(5/3 : ℝ) := by positivity
  let F := SimpleGraph.fromRel (fun (a b : Option (Fin s) ⊕ Option ({p : Fin s × Fin s // p.1 < p.2} × Fin 2)) =>
      ∃ i w, a = Sum.inl i ∧ b = Sum.inr w ∧
        ∀ j p k, i = some j → w = some (p,k) → j = p.1.1 ∨ j = p.1.2)
  change (extremalNumber n F : ℝ) ≤ _
  suffices key : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], F.Free G →
      (G.edgeFinset.card : ℝ) ≤ (1+ε)*(1/2 : ℝ)*(n : ℝ)^(5/3 : ℝ) by
    simpa only [Fintype.card_fin] using (extremalNumber_le_iff_of_nonneg (V := Fin n) F hnn).mpr
      (fun {G} _ hf => key G hf)
  intro G _ free
  obtain ⟨U,hU,hd⟩ := E713EdgeLink.prune G q
  let X := G.induce (U : Set (Fin n))
  have sub : Fintype.card (U : Set (Fin n)) ≤ n := by simpa using card_le_univ U
  have hf : F.Free X := fun embed => free (embed.trans ⟨Copy.induce G _⟩)
  have estimate := walkBound _ X (ε/2) (by positivity) (fun x y hxy => hD _ X hf x y hxy
    (hDq.trans (hd x)) (hDq.trans (hd y))
    (sub.trans (hnq.trans (Nat.pow_le_pow_left (hd x) 2)))
    (sub.trans (hnq.trans (Nat.pow_le_pow_left (hd y) 2))))
  have small : 2*(X.edgeFinset.card : ℝ) ≤ (1+ε/2)*(z n)^10 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).1
    calc (2*(X.edgeFinset.card : ℝ))^3 ≤ (1+ε/2)^2*(Fintype.card (U : Set (Fin n)) : ℝ)^5 := by
           convert! estimate using 1 <;> congr!
         _ ≤ (1+ε/2)^2 * (n : ℝ)^5 := by gcongr
         _ ≤ ((1+ε/2)*(z n)^10)^3 := by
           rw [← z6]; nlinarith [mul_nonneg (show 0 ≤ ε/2 by positivity)
             (show 0 ≤ (1+ε/2)^2*(z n)^30 by positivity)]
  have natEdges : G.edgeFinset.card ≤ X.edgeFinset.card + q*n := by
    rw [Fintype.card_fin] at hU
    convert! hU using 1 <;> congr!
  have edges : (G.edgeFinset.card : ℝ) ≤ X.edgeFinset.card + (q : ℝ)*n := by exact_mod_cast natEdges
  rw [← z10]; linarith

