import OMAReductions.R_Erdos544_erdos_544_parts_i_R2

/-! # Selecting separated anchors by random choices and deletions -/

-- Reduction Erdos544.erdos_544.parts.i.R2.H1.R1 of step Erdos544.erdos_544.parts.i.R2.H1
-- Credit: @Eloitor

namespace OMA.R_Erdos544_erdos_544_parts_i_R2_H1_R1

open SimpleGraph Filter Finset

/- Each ordinary vertex has m equally likely choices of an anchor (or none).
For any one anchor, all vertices that can choose it must be independent.
A box i consists of the words w with w x ∈ B i x at every coordinate.
Every k-set without an ordinary edge has a certificate i. Outside its box
a cross edge hits the set, and inside it deleting c i hits the set.
Boxes in D must be avoided. The rest are charged to the deletion budget b.
N i lists only dependencies on hard boxes. Off this list, forcing i
cannot destroy a hard box that was already present. -/
def H1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ᶠ k : ℕ in atTop,
    ∃ (o r m t b : ℕ) (G : SimpleGraph (Fin o))
      (L : Fin o → Fin m → Option (Fin r))
      (B : Fin t → Fin o → Finset (Fin m)) (c : Fin t → Fin o)
      (D : Finset (Fin t)) (N : Fin t → Finset (Fin t)) (p : Fin t → ℚ),
    0 < m ∧ classicalRamsey 3 k + d + b ≤ o + 2*r + 3 ∧
    G.CliqueFree 3 ∧
    (∀ x y u v a, L x u = some a → L y v = some a → ¬ G.Adj x y) ∧
    (∀ s : Finset (Fin o ⊕ Fin r), s.card = k →
      (∀ x y, Sum.inl x ∈ s → Sum.inl y ∈ s → ¬ G.Adj x y) →
      ∃ i, Sum.inl (c i) ∈ s ∧ ∀ x u, u ∉ B i x →
        Sum.inl x ∈ s ∧ ∃ a, Sum.inr a ∈ s ∧ L x u = some a) ∧
    (∀ i, N i ⊆ D ∧ i ∉ N i) ∧
    (∀ i j, j ∈ D → i ≠ j → j ∉ N i → ∀ x, B i x = univ ∨ B i x ⊆ B j x) ∧
    (∀ i, 0 ≤ p i ∧ (i ∈ D → p i < 1)) ∧
    (∀ i, (↑(∏ x, (B i x).card) : ℚ) ≤
      p i * (∏ j ∈ N i, (1 - p j)) * ↑(m^o)) ∧
    (∑ i ∈ Dᶜ, p i) < (b : ℚ) + 1

/-- Finite lopsided local lemma with marginal bounds for the events outside D.
Here A S is the set of outcomes avoiding every event in S. -/
def H2 : Prop :=
  ∀ (X : Type) [Fintype X] [Nonempty X] [DecidableEq X] (t : ℕ)
    (E : Fin t → Finset X) (D : Finset (Fin t))
    (N : Fin t → Finset (Fin t)) (p : Fin t → ℚ),
    let A := fun S : Finset (Fin t) => univ.filter (fun w => ∀ j ∈ S, w ∉ E j)
    (∀ i, N i ⊆ D ∧ i ∉ N i) →
    (∀ i, 0 ≤ p i ∧ (i ∈ D → p i < 1)) →
    (∀ i, ((E i).card : ℚ) ≤ p i * (∏ j ∈ N i, (1 - p j)) * Fintype.card X) →
    (∀ i S, S ⊆ D → i ∉ S → Disjoint S (N i) →
      (E i ∩ A S).card * Fintype.card X ≤ (E i).card * (A S).card) →
    (A D).Nonempty ∧ ∀ i ∈ Dᶜ, ((E i ∩ A D).card : ℚ) ≤ p i * (A D).card

/-- Forcing membership in a box by resampling its restricted coordinates
cannot break membership in any compatible box. Swapping those coordinates
with a second word gives a counting proof, including for empty boxes. -/
lemma box_bound {o m t : ℕ} (B : Fin t → Fin o → Finset (Fin m))
    (i : Fin t) (S : Finset (Fin t))
    (compat : ∀ j ∈ S, ∀ x, B i x = univ ∨ B i x ⊆ B j x) :
    let E := fun j => Fintype.piFinset (B j)
    let A := univ.filter (fun w => ∀ j ∈ S, w ∉ E j)
    (E i ∩ A).card * Fintype.card (Fin o → Fin m) ≤ (E i).card * A.card := by
  intro E A
  let mix (u v : Fin o → Fin m) := fun x => if B i x = univ then u x else v x
  let swap := fun z : (Fin o → Fin m) × (Fin o → Fin m) =>
    (mix z.2 z.1, mix z.1 z.2)
  have inv : Function.Involutive swap := by
    rintro ⟨u,v⟩
    apply Prod.ext <;> funext x <;> by_cases h : B i x = univ <;> simp [swap, mix, h]
  rw [← card_univ, ← card_product, ← card_product]
  apply card_le_card_of_injOn swap _ inv.injective.injOn
  rintro ⟨u,v⟩ huv
  obtain ⟨hui, hua⟩ := mem_inter.mp (mem_product.mp huv).1
  have hu := Fintype.mem_piFinset.mp hui
  apply mem_product.mpr
  constructor
  · apply Fintype.mem_piFinset.mpr
    intro x
    change mix v u x ∈ B i x
    by_cases h : B i x = univ
    · rw [h]; exact mem_univ _
    · simpa only [mix, if_neg h] using hu x
  · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro j hj hv
    apply (mem_filter.mp hua).2 j hj
    apply Fintype.mem_piFinset.mpr
    intro x
    rcases compat j hj x with h | h
    · have h' : mix u v x ∈ B j x := Fintype.mem_piFinset.mp hv x
      simpa only [mix, if_pos h] using h'
    · exact h (hu x)

/-- A strict first moment bound lets us pay for at most b events. -/
lemma thinning_cost {X : Type} [DecidableEq X] {t b : ℕ}
    (A : Finset X) (I : Finset (Fin t)) (E : Fin t → Finset X) (p : Fin t → ℚ)
    (ha : A.Nonempty)
    (h : ∀ i ∈ I, ((E i ∩ A).card : ℚ) ≤ p i * A.card)
    (hcost : (∑ i ∈ I, p i) < (b : ℚ) + 1) :
    ∃ w ∈ A, (I.filter fun i => w ∈ E i).card ≤ b := by
  have pos : (0 : ℚ) < A.card := by exact_mod_cast card_pos.mpr ha
  by_contra! hbad
  have bad : ((b : ℚ) + 1) * A.card ≤ (∑ i ∈ I, p i) * A.card := by
    calc
      _ = ∑ _w ∈ A, ((b : ℚ) + 1) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ A, ∑ i ∈ I, if w ∈ E i then (1 : ℚ) else 0 := by
        refine sum_le_sum fun w hw => ?_
        rw [sum_boole]
        exact_mod_cast Nat.succ_le_of_lt (hbad w hw)
      _ = ∑ i ∈ I, ((E i ∩ A).card : ℚ) := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_boole, filter_mem_eq_inter, inter_comm]
      _ ≤ _ := by rw [sum_mul]; exact sum_le_sum h
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hcost pos)) bad

/-- If all independent k-sets meet the deletion set, relabel the remaining
ordinary vertices. All anchors survive with their separation unchanged. -/
lemma survives {o r k : ℕ} (H : SimpleGraph (Fin o ⊕ Fin r)) (Z : Finset (Fin o))
    (tri : H.CliqueFree 3)
    (ind : ∀ a b, ¬ H.Adj (.inr a) (.inr b))
    (sep : ∀ x a b, H.Adj (.inl x) (.inr a) → H.Adj (.inl x) (.inr b) → a = b)
    (hit : ∀ s, Hᶜ.IsNClique k s → ∃ x ∈ Z, Sum.inl x ∈ s) :
    ∃ G : SimpleGraph (Fin Zᶜ.card ⊕ Fin r), G.CliqueFree 3 ∧ Gᶜ.CliqueFree k ∧
      (∀ a b, ¬ G.Adj (.inr a) (.inr b)) ∧
      (∀ x a b, G.Adj (.inl x) (.inr a) → G.Adj (.inl x) (.inr b) → a = b) := by
  let e : Fin Zᶜ.card ↪ Fin o :=
    Zᶜ.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let f := e.sumMap (Function.Embedding.refl (Fin r))
  refine ⟨H.comap f, tri.comap (SimpleGraph.Embedding.comap f H).isContained, ?_,
    fun a b => ind a b, fun x a b => sep (e x) a b⟩
  intro s hs
  have hc : Hᶜ.IsNClique k (s.map f) := by
    refine ⟨?_, (card_map _).trans hs.2⟩
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    exact (H.compl_adj _ _).mpr ⟨hxy,
      ((H.comap f).compl_adj _ _ |>.mp (hs.1 hu hv (mt (congrArg f) hxy))).2⟩
  obtain ⟨x, hx, hx'⟩ := hit _ hc
  obtain ⟨u, _, hu⟩ := mem_map.mp hx'
  cases u with
  | inl y =>
    change Sum.inl (e y) = (Sum.inl x : Fin o ⊕ Fin r) at hu
    have he : e y ∈ Zᶜ := (Zᶜ.equivFin.symm y).property
    rw [Sum.inl.inj hu] at he
    exact mem_compl.mp he hx
  | inr a =>
    change Sum.inr a = (Sum.inl x : Fin o ⊕ Fin r) at hu
    cases hu

/-- Attach each ordinary vertex to its chosen anchor. The independent
fibres of the menu rule out triangles through the anchors. -/
lemma attach_anchors {o r m t k : ℕ} (G : SimpleGraph (Fin o))
    (L : Fin o → Fin m → Option (Fin r))
    (B : Fin t → Fin o → Finset (Fin m)) (c : Fin t → Fin o)
    (tri : G.CliqueFree 3)
    (fib : ∀ x y u v a, L x u = some a → L y v = some a → ¬ G.Adj x y)
    (cover : ∀ s : Finset (Fin o ⊕ Fin r), s.card = k →
      (∀ x y, Sum.inl x ∈ s → Sum.inl y ∈ s → ¬ G.Adj x y) →
      ∃ i, Sum.inl (c i) ∈ s ∧ ∀ x u, u ∉ B i x →
        Sum.inl x ∈ s ∧ ∃ a, Sum.inr a ∈ s ∧ L x u = some a)
    (w : Fin o → Fin m) (Z : Finset (Fin o))
    (paid : ∀ i, w ∈ Fintype.piFinset (B i) → c i ∈ Z) :
    ∃ F : SimpleGraph (Fin Zᶜ.card ⊕ Fin r), F.CliqueFree 3 ∧ Fᶜ.CliqueFree k ∧
      (∀ a b, ¬ F.Adj (.inr a) (.inr b)) ∧
      (∀ x a b, F.Adj (.inl x) (.inr a) → F.Adj (.inl x) (.inr b) → a = b) := by
  let R : Fin o ⊕ Fin r → Fin o ⊕ Fin r → Prop
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr a => L x (w x) = some a
    | .inr a, .inl x => L x (w x) = some a
    | .inr _, .inr _ => False
  let H : SimpleGraph (Fin o ⊕ Fin r) := {
    Adj := R
    symm := ⟨by
      rintro (x|a) (y|b) h
      · exact G.adj_symm h
      · exact h
      · exact h
      · exact h⟩
    loopless := ⟨by
      rintro (x|a) h
      · exact G.irrefl h
      · exact h⟩ }
  apply survives H Z
  · intro s hs
    obtain ⟨u,v,z,huv,huz,hvz,_⟩ := is3Clique_iff.mp hs
    rcases u with x|a <;> rcases v with y|b <;> rcases z with z|c'
    · exact tri {x,y,z} (is3Clique_triple_iff.mpr ⟨huv,huz,hvz⟩)
    · exact fib x y (w x) (w y) c' huz hvz huv
    · exact fib x z (w x) (w z) b huv hvz huz
    · exact hvz
    · exact fib y z (w y) (w z) a huv huz hvz
    · exact huz
    · exact huv
    · exact huv
  · exact fun _ _ h => h
  · intro x a b ha hb
    change L x (w x) = some a at ha
    change L x (w x) = some b at hb
    exact Option.some.inj (ha.symm.trans hb)
  · intro s hs
    have noEdge : ∀ u v, u ∈ s → v ∈ s → ¬ H.Adj u v := by
      intro u v hu hv h
      exact ((H.compl_adj u v).mp (hs.1 hu hv h.ne)).2 h
    obtain ⟨i, hi, box⟩ := cover s hs.2 (fun x y => noEdge (.inl x) (.inl y))
    refine ⟨c i, paid i (Fintype.mem_piFinset.mpr ?_), hi⟩
    intro x
    by_contra hm
    obtain ⟨hx, a, ha, he⟩ := box x (w x) hm
    exact noEdge (.inl x) (.inr a) hx ha he

/-- The first three margins need no probability or structural assumption.
Designate the last vertex of a Ramsey witness as a single anchor. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos544.erdos_544.parts.i.R1.H1.lean#L57-L63 (via LTS Wiki)
lemma single_anchor {k : ℕ} (hk : 2 ≤ k) :
    ∃ (o : ℕ) (H : SimpleGraph (Fin o ⊕ Fin 1)), H.CliqueFree 3 ∧ Hᶜ.CliqueFree k ∧
      classicalRamsey 3 k ≤ o + 2 := by
  by_cases h : classicalRamsey 3 k ≤ 1
  · refine ⟨0, ⊥, cliqueFree_of_card_lt ?_, cliqueFree_of_card_lt ?_, by omega⟩
    · simp
    · simpa using (show 1 < k from hk)
  let o := classicalRamsey 3 k - 2
  have lt : o + 1 < sInf {n : ℕ | ∀ C : SimpleGraph (Fin n),
      completeGraph (Fin 3) ⊑ C ∨ completeGraph (Fin k) ⊑ Cᶜ} := by
    change o + 1 < classicalRamsey 3 k
    unfold o
    omega
  obtain ⟨G, hG⟩ := not_forall.mp (Nat.notMem_of_lt_sInf lt)
  have ht : G.CliqueFree 3 := by
    by_contra ht
    exact hG (.inl ((not_cliqueFree_iff_top_isContained 3).mp ht))
  have hi : Gᶜ.CliqueFree k := by
    by_contra hi
    exact hG (.inr ((not_cliqueFree_iff_top_isContained k).mp hi))
  let f : (Fin o ⊕ Fin 1) ↪ Fin (o+1) := finSumFinEquiv.toEmbedding
  let e := SimpleGraph.Embedding.comap f G
  exact ⟨o, G.comap f, ht.comap e.isContained, hi.comap e.complEquiv.isContained, by
    unfold o
    omega⟩

theorem main : H1 → H2 → OMA.R_Erdos544_erdos_544_parts_i_R2.H1 := by
  intro hosts lll d
  by_cases hd : 4 ≤ d
  case neg =>
    filter_upwards [eventually_ge_atTop 2] with k hk
    obtain ⟨o,H,ht,hi,h⟩ := single_anchor hk
    refine ⟨o,1,H,ht,hi,?_,fun _ _ _ _ _ => Subsingleton.elim _ _,by omega⟩
    intro a b
    rw [Subsingleton.elim a b]
    exact H.loopless.irrefl _
  filter_upwards [hosts d hd] with k hk
  obtain ⟨o,r,m,t,b,G,L,B,c,D,N,p,hm,room,tri,fib,cover,dep,compat,hp,vol,cost⟩ := hk
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let E := fun i => Fintype.piFinset (B i)
  let A := univ.filter (fun w => ∀ j ∈ D, w ∉ E j)
  have he := lll (Fin o → Fin m) t E D N p dep hp
    (by simpa only [E, Fintype.card_piFinset, Fintype.card_fun, Fintype.card_fin] using vol)
    (by
      intro i S hS hi dis
      apply box_bound B i S
      intro j hj
      exact compat i j (hS hj) (by rintro rfl; exact hi hj) (disjoint_left.mp dis hj))
  obtain ⟨w, hw, hwcost⟩ := thinning_cost A Dᶜ E p he.1 he.2 cost
  let Z := (Dᶜ.filter fun i => w ∈ E i).image c
  have hz : Z.card ≤ b := card_image_le.trans hwcost
  have paid : ∀ i, w ∈ E i → c i ∈ Z := by
    intro i hi
    have hn : i ∉ D := fun h => (mem_filter.mp hw).2 i h hi
    exact mem_image_of_mem c (mem_filter.mpr ⟨mem_compl.mpr hn, hi⟩)
  obtain ⟨F, ht, hc, ha, hs⟩ := attach_anchors G L B c tri fib cover w Z paid
  refine ⟨Zᶜ.card, r, F, ht, hc, ha, hs, ?_⟩
  rw [card_compl, Fintype.card_fin]
  omega

end OMA.R_Erdos544_erdos_544_parts_i_R2_H1_R1
