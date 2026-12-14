import OMAStatements.S_arxiv_2101_00507

open SimpleGraph Finset BigOperators
open scoped Classical

namespace OMA.PathSaturation

open OMA.S_arxiv_2101_00507

private noncomputable def closingPairs {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (s : ℕ) : Finset (Sym2 V) :=
  Gᶜ.edgeFinset.filter fun e =>
    ∃ t ⊆ U, t.card = s ∧ e.toFinset ⊆ t ∧
      ∀ f ∈ Gᶜ.edgeFinset, f.toFinset ⊆ t → f = e

private theorem closingPairs_univ {V : Type*} [Fintype V] {G : SimpleGraph V} {s : ℕ}
    (h : KSaturated G s) : closingPairs G univ s = Gᶜ.edgeFinset := by
  apply filter_eq_self.mpr
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    intro he
    have hxy := (SimpleGraph.compl_adj G x y).mp (mem_edgeFinset.mp he)
    obtain ⟨t, ht⟩ := not_forall_not.mp (h.2 x y hxy.1 hxy.2)
    have hx := h.1.mem_of_sup_edge_isNClique ht
    have hy := h.1.mem_of_sup_edge_isNClique (edge_comm x y ▸ ht)
    refine ⟨t, subset_univ _, ht.2, by simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, hx, hy], ?_⟩
    intro f
    induction f using Sym2.ind with
    | _ a b =>
      intro hf hsub
      have hab := (SimpleGraph.compl_adj G a b).mp (mem_edgeFinset.mp hf)
      have ha : a ∈ t := hsub (by simp)
      have hb : b ∈ t := hsub (by simp)
      have hadj := ht.1 ha hb hab.1
      exact Sym2.eq_iff.mpr ((edge_adj x y a b).mp (((sup_adj G (edge x y) a b).mp hadj).resolve_left hab.2)).1

private theorem degreeSpace_finrank (d : ℕ) :
    Module.finrank ℚ (MvPolynomial.restrictTotalDegree (Fin 2) ℚ d) ≤ (d + 2).choose 2 := by
  let E := {a : Fin 2 →₀ ℕ // a.sum (fun _ k => k) ≤ d}
  let B : Module.Basis E ℚ (MvPolynomial.restrictTotalDegree (Fin 2) ℚ d) :=
    MvPolynomial.basisRestrictSupport ℚ _
  rw [Module.finrank_eq_nat_card_basis B]
  let f (a : E) : {e : Sym2 (Fin (d + 2)) // ¬ e.IsDiag} := by
    have ha := a.property
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at ha
    let x : Fin (d + 2) := ⟨a.val 0, by omega⟩
    let y : Fin (d + 2) := ⟨a.val 0 + a.val 1 + 1, by omega⟩
    exact ⟨s(x,y), by simp [x, y]; omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    have he := Sym2.eq_iff.mp (congrArg Subtype.val hab)
    change (_ ∧ _) ∨ (_ ∧ _) at he
    rcases he with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have h0 := congrArg Fin.val h0
      have h1 := congrArg Fin.val h1
      change a.val 0 = b.val 0 at h0
      change a.val 0 + a.val 1 + 1 = b.val 0 + b.val 1 + 1 at h1
      apply Subtype.ext
      ext i
      fin_cases i
      · exact h0
      · change a.val 1 = b.val 1
        omega
    · have h0 := congrArg Fin.val h0
      have h1 := congrArg Fin.val h1
      change a.val 0 = b.val 0 + b.val 1 + 1 at h0
      change a.val 0 + a.val 1 + 1 = b.val 0 at h1
      omega
  have hcard := Nat.card_le_card_of_injective f hf
  rw [Sym2.natCard_subtype_not_diag, Nat.card_fin] at hcard
  exact hcard

/-- A pair that closes a clique gives a polynomial vanishing on every other such pair. -/
private theorem card_closingPairs_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (U : Finset V) (s : ℕ) :
    (closingPairs G U s).card ≤ (U.card - s + 2).choose 2 := by
  let I := ↥(closingPairs G U s)
  have hI (i : I) := (mem_filter.mp i.property)
  choose t htU hts hti htf using fun i : I => (hI i).2
  let label (v : V) : ℚ := ((Fintype.equivFin V v : ℕ) : ℚ)
  have hl : Function.Injective label := by
    intro a b hab
    apply (Fintype.equivFin V).injective
    apply Fin.ext
    change ((Fintype.equivFin V a : ℕ) : ℚ) = ((Fintype.equivFin V b : ℕ) : ℚ) at hab
    exact_mod_cast hab
  let factor (z : V) : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.X 1 - MvPolynomial.C (label z) * MvPolynomial.X 0 +
      MvPolynomial.C (label z ^ 2)
  let P (i : I) : MvPolynomial (Fin 2) ℚ := ∏ z ∈ U \ t i, factor z
  have hdeg (z : V) : (factor z).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · simp
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    · rw [MvPolynomial.totalDegree_C]
      omega
  let p (i : I) : MvPolynomial.restrictTotalDegree (Fin 2) ℚ (U.card - s) :=
    ⟨P i, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by
      unfold P
      calc
        _ ≤ ∑ z ∈ U \ t i, (factor z).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ _z ∈ U \ t i, 1 := sum_le_sum fun z _ => hdeg z
        _ = U.card - s := by rw [sum_const, smul_eq_mul, mul_one,
          card_sdiff_of_subset (htU i), hts i])⟩
  let point (e : Sym2 V) : Fin 2 → ℚ := fun k =>
    if k = 0 then label e.out.1 + label e.out.2 else label e.out.1 * label e.out.2
  let ev (j : I) : MvPolynomial.restrictTotalDegree (Fin 2) ℚ (U.card - s) →ₗ[ℚ] ℚ :=
    (MvPolynomial.aeval (point j.val)).toLinearMap.comp (Submodule.subtype _)
  have hev (i j : I) :
      ev j (p i) = ∏ z ∈ U \ t i, ((label j.val.out.1 - label z) *
        (label j.val.out.2 - label z)) := by
    change MvPolynomial.aeval (point j.val) (P i) = _
    simp only [P, map_prod]
    apply prod_congr rfl
    intro z _
    simp [factor, point]
    ring
  have hmem₁ (j : I) : j.val.out.1 ∈ j.val.toFinset :=
    Sym2.mem_toFinset.mpr (Sym2.out_fst_mem _)
  have hmem₂ (j : I) : j.val.out.2 ∈ j.val.toFinset :=
    Sym2.mem_toFinset.mpr (Sym2.out_snd_mem _)
  have hdiag (i : I) : ev i (p i) ≠ 0 := by
    rw [hev]
    apply prod_ne_zero_iff.mpr
    intro z hz
    have hz' := (mem_sdiff.mp hz).2
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> intro he
    · exact hz' (hl he ▸ hti i (hmem₁ i))
    · exact hz' (hl he ▸ hti i (hmem₂ i))
  have hoff (i j : I) (hij : i ≠ j) : ev j (p i) = 0 := by
    have hnot : ¬ j.val.toFinset ⊆ t i := fun hsub =>
      hij (Subtype.ext (htf i _ (hI j).1 hsub).symm)
    obtain ⟨z, hz, hzt⟩ := not_subset.mp hnot
    have hzU : z ∈ U := htU j (hti j hz)
    rw [hev]
    apply prod_eq_zero (mem_sdiff.mpr ⟨hzU, hzt⟩)
    have hz' : z = j.val.out.1 ∨ z = j.val.out.2 := by
      have hm := Sym2.mem_toFinset.mp hz
      rw [← j.val.out_eq] at hm
      exact Sym2.mem_iff.mp hm
    rcases hz' with h | h <;> simp [h]
  have hlin : LinearIndependent ℚ p := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hh := congrArg (ev i) hc
    simp only [map_sum, map_smul, map_zero] at hh
    rw [sum_eq_single i] at hh
    · exact (mul_eq_zero.mp hh).resolve_right (hdiag i)
    · intro j _ hj
      simp [hoff j i hj]
    · simp
  exact (by simpa only [I, Fintype.card_coe] using hlin.fintype_card_le_finrank.trans (degreeSpace_finrank (U.card - s)))

private theorem not_diag_of_compl {V : Type*} [Fintype V] {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ Gᶜ.edgeFinset) : ¬ e.IsDiag := by
  induction e using Sym2.ind with
  | _ x y =>
    have ha : Gᶜ.Adj x y := mem_edgeFinset.mp he
    exact fun hd => ha.ne (Sym2.mk_isDiag_iff.mp hd)

private theorem adj_of_unique_missing {V : Type*} [Fintype V] {G : SimpleGraph V}
    {t : Finset V} {e : Sym2 V}
    (ht : ∀ f ∈ Gᶜ.edgeFinset, f.toFinset ⊆ t → f = e)
    {v w : V} (hv : v ∈ t) (hw : w ∈ t) (hne : v ≠ w) (hve : v ∉ e.toFinset) :
    G.Adj v w := by
  by_contra hn
  have heq := ht s(v,w) (mem_edgeFinset.mpr ((compl_adj G v w).mpr ⟨hne, hn⟩))
    (by simp [Sym2.toFinset_mk_eq, insert_subset_iff, hv, hw])
  exact hve (heq ▸ (show v ∈ s(v,w).toFinset by simp))

/-- The incidence sum is adapted from `sum_card_cn` in Erdos147.erdos_147.variants.janzer_even.lean. -/
private theorem closingPairs_doubleCount {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s : ℕ} (h : KSaturated G s) :
    (s - 2) * Gᶜ.edgeFinset.card ≤
      ∑ v, (closingPairs G (G.neighborFinset v) (s - 1)).card := by
  let I := ↥(Gᶜ.edgeFinset)
  have hI (i : I) : i.val ∈ closingPairs G univ s :=
    by rw [closingPairs_univ h]; exact i.property
  choose t _ hts hti htf using fun i : I => (mem_filter.mp (hI i)).2
  let W (i : I) := t i \ i.val.toFinset
  have hW (i : I) : (W i).card = s - 2 := by
    rw [show W i = t i \ i.val.toFinset from rfl, card_sdiff_of_subset (hti i), hts i,
      Sym2.card_toFinset_of_not_isDiag _ (not_diag_of_compl i.property)]
  have hw (i : I) (v : V) (hv : v ∈ W i) :
      i.val ∈ closingPairs G (G.neighborFinset v) (s - 1) := by
    have ⟨hvt, hve⟩ := mem_sdiff.mp hv
    refine mem_filter.mpr ⟨i.property, t i |>.erase v, ?_, ?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨hwv, hwt⟩ := mem_erase.mp hw
      exact (mem_neighborFinset _ _ _).mpr (adj_of_unique_missing (htf i) hvt hwt hwv.symm hve)
    · rw [card_erase_of_mem hvt, hts i]
    · intro w hw
      exact mem_erase.mpr ⟨fun he => hve (he ▸ hw), hti i hw⟩
    · intro f hf hfsub
      exact htf i f hf (hfsub.trans (erase_subset _ _))
  calc
    _ = ∑ i : I, (W i).card := by simp [hW, I, mul_comm]
    _ = ∑ v, ((univ : Finset I).filter fun i => v ∈ W i).card := by
      have he (i : I) : W i = (univ : Finset V).filter fun v => v ∈ W i := by
        ext v
        simp
      calc
        _ = ∑ i : I, ∑ v : V, if v ∈ W i then 1 else 0 := by
          apply sum_congr rfl
          intro i _
          rw [he i, card_filter]
          simp
        _ = _ := by rw [sum_comm]; simp only [card_filter]
    _ ≤ _ := by
      apply sum_le_sum
      intro v _
      apply card_le_card_of_injOn (fun i : I => i.val)
      · intro i hi
        exact hw i v (mem_filter.mp hi).2
      · exact Subtype.val_injective.injOn

private theorem degree_ge {V : Type*} [Fintype V] {G : SimpleGraph V} {s : ℕ}
    (h : KSaturated G s) (hs : s ≤ Fintype.card V) (v : V) :
    s - 2 ≤ G.degree v := by
  by_cases hu : G.IsUniversal v
  · rw [(G.degree_eq_card_sub_one v).mpr hu]
    omega
  · have hn : ∃ w, v ≠ w ∧ ¬ G.Adj v w := by
      simpa [IsUniversal, not_forall, Classical.not_imp] using hu
    obtain ⟨w, hvw, hn⟩ := hn
    have he : s(v,w) ∈ Gᶜ.edgeFinset := mem_edgeFinset.mpr ((compl_adj G v w).mpr ⟨hvw, hn⟩)
    have hg : s(v,w) ∈ closingPairs G univ s := by rw [closingPairs_univ h]; exact he
    obtain ⟨_, t, _, hts, hst, htf⟩ := mem_filter.mp hg
    have hcard : (t \ s(v,w).toFinset).card = s - 2 := by
      rw [card_sdiff_of_subset hst, hts, Sym2.card_toFinset_of_not_isDiag _ (not_diag_of_compl he)]
    rw [← hcard, ← card_neighborFinset_eq_degree]
    apply card_le_card
    intro z hz
    obtain ⟨hzt, hze⟩ := mem_sdiff.mp hz
    have hvt : v ∈ t := hst (by simp)
    have hzv : z ≠ v := fun hg => hze (hg.symm ▸ (show v ∈ s(v,w).toFinset by simp))
    exact (mem_neighborFinset _ _ _).mpr (adj_of_unique_missing htf hzt hvt hzv hze).symm

private theorem closingPairs_neighbors_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (v : V) :
    (closingPairs G (G.neighborFinset v) (k + 1)).card ≤
      (G.degree v - k + 1).choose 2 := by
  by_cases hv : k + 1 ≤ G.degree v
  · have hh := card_closingPairs_le G (G.neighborFinset v) (k + 1)
    rw [card_neighborFinset_eq_degree, show G.degree v - (k + 1) + 2 =
      G.degree v - k + 1 by omega] at hh
    exact hh
  · have hg : closingPairs G (G.neighborFinset v) (k + 1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨_, t, ht, hc, _⟩ := mem_filter.mp he
      have hh := card_le_card ht
      rw [hc, card_neighborFinset_eq_degree] at hh
      exact hv hh
    simp [hg]

private theorem edgeFinset_add_compl {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
  have heu : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    apply Finset.coe_injective
    rw [← edgeFinset_sup, coe_edgeFinset, coe_edgeFinset, sup_compl_eq_top]
  rw [← card_union_of_disjoint (disjoint_edgeFinset.mpr (disjoint_compl_right (a := G))),
    heu, card_edgeFinset_top_eq_card_choose_two]

private abbrev star := completeBipartiteGraph (Fin 1) (Fin 2)

private theorem star_adj (a b : Fin 1 ⊕ Fin 2) :
    star.Adj a b ↔
      (a = Sum.inl 0 ∧ ∃ j, b = Sum.inr j) ∨
      (b = Sum.inl 0 ∧ ∃ j, a = Sum.inr j) := by
  cases a with
  | inl i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    cases b <;> simp [star]
  | inr i =>
    cases b with
    | inl j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp [star]
    | inr j => simp [star]

private def starSubgraph {V : Type*} (G : SimpleGraph V) (v : V) (L : Finset V)
    (hL : ∀ w ∈ L, G.Adj v w) : G.Subgraph where
  verts := {v} ∪ (L : Set V)
  Adj a b := (a = v ∧ b ∈ L) ∨ (b = v ∧ a ∈ L)
  adj_sub := by
    rintro a b (⟨rfl, hb⟩ | ⟨rfl, ha⟩)
    · exact hL b hb
    · exact (hL a ha).symm
  edge_vert := by
    rintro a b (⟨rfl, _⟩ | ⟨_, ha⟩)
    · exact Or.inl rfl
    · exact Or.inr ha
  symm := ⟨fun _ _ h => h.symm⟩

private noncomputable def leaves {V : Type*} {G : SimpleGraph V} (f : star.Copy G) :
    Finset V :=
  univ.image fun j : Fin 2 => f (Sum.inr j)

private theorem leaves_card {V : Type*} {G : SimpleGraph V} (f : star.Copy G) :
    (leaves f).card = 2 := by
  have hi : Function.Injective (fun j : Fin 2 => f (Sum.inr j)) :=
    fun _ _ h => Sum.inr.inj (f.injective h)
  rw [leaves, card_image_of_injective _ hi]
  simp

private theorem leaves_adj {V : Type*} {G : SimpleGraph V} (f : star.Copy G)
    (w : V) (hw : w ∈ leaves f) : G.Adj (f (Sum.inl 0)) w := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hw
  apply f.toHom.map_adj
  simp [star]

private theorem toSubgraph_eq_starSubgraph {V : Type*} {G : SimpleGraph V}
    (f : star.Copy G) :
    f.toSubgraph = starSubgraph G (f (Sum.inl 0)) (leaves f) (leaves_adj f) := by
  apply Subgraph.ext
  · rw [Subgraph.map_verts]
    ext x
    change (∃ a, a ∈ (⊤ : star.Subgraph).verts ∧ f a = x) ↔
      x = f (Sum.inl 0) ∨ x ∈ leaves f
    constructor
    · rintro ⟨i | j, _, rfl⟩
      · exact Or.inl (congrArg (fun a => f (Sum.inl a)) (Subsingleton.elim i 0))
      · exact Or.inr (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
    · rintro (rfl | hx)
      · exact ⟨Sum.inl 0, by simp, rfl⟩
      · obtain ⟨j, _, rfl⟩ := mem_image.mp hx
        exact ⟨Sum.inr j, by simp, rfl⟩
  · funext x y
    apply propext
    rw [Subgraph.map_adj]
    change (∃ a b, star.Adj a b ∧ f a = x ∧ f b = y) ↔
      (x = f (Sum.inl 0) ∧ y ∈ leaves f) ∨ (y = f (Sum.inl 0) ∧ x ∈ leaves f)
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      rcases (star_adj a b).mp hab with ⟨rfl, j, rfl⟩ | ⟨rfl, j, rfl⟩
      · exact Or.inl ⟨rfl, mem_image.mpr ⟨j, mem_univ _, rfl⟩⟩
      · exact Or.inr ⟨rfl, mem_image.mpr ⟨j, mem_univ _, rfl⟩⟩
    · rintro (⟨rfl, hy⟩ | ⟨rfl, hx⟩)
      · obtain ⟨j, _, rfl⟩ := mem_image.mp hy
        exact ⟨Sum.inl 0, Sum.inr j, by simp [star], rfl, rfl⟩
      · obtain ⟨j, _, rfl⟩ := mem_image.mp hx
        exact ⟨Sum.inr j, Sum.inl 0, by simp [star], rfl, rfl⟩

private theorem starSubgraph_iso {V : Type*} (G : SimpleGraph V) (v : V)
    (L : Finset V) (hL : ∀ w ∈ L, G.Adj v w) (hc : L.card = 2) :
    Nonempty ((starSubgraph G v L hL).coe ≃g star) := by
  let f : star.Copy G := Copy.completeBipartiteGraph {v} L (by simp) (by simpa using hc)
    (by
      intro a ha b hb
      have ha' : a = v := mem_singleton.mp ha
      subst a
      exact hL b hb)
  have hleft (i : Fin 1) : f (Sum.inl i) ∈ ({v} : Finset V) := by
    let : Nonempty (Fin 1 ↪ ↥({v} : Finset V)) :=
      Function.Embedding.nonempty_of_card_le (by simp)
    exact (Classical.arbitrary (Fin 1 ↪ (↥({v} : Finset V))) i).property
  have hright (i : Fin 2) : f (Sum.inr i) ∈ L := by
    let : Nonempty (Fin 2 ↪ ↥L) :=
      Function.Embedding.nonempty_of_card_le (by simp [hc])
    exact (Classical.arbitrary (Fin 2 ↪ (↥L)) i).property
  have hv : f (Sum.inl 0) = v := mem_singleton.mp (hleft 0)
  have hleaves : leaves f = L := by
    apply eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨i, _, rfl⟩ := mem_image.mp hw
      exact hright i
    · rw [leaves_card, hc]
  have he : f.toSubgraph = starSubgraph G v L hL := by
    rw [toSubgraph_eq_starSubgraph]
    exact Subgraph.ext (by simp [starSubgraph, hv, hleaves]) (by funext a b; simp [starSubgraph, hv, hleaves])
  exact ⟨he ▸ f.isoToSubgraph.symm⟩

private theorem starSubgraph_unique {V : Type*} {G : SimpleGraph V}
    {v w : V} {L M : Finset V} {hL : ∀ a ∈ L, G.Adj v a} {hM : ∀ a ∈ M, G.Adj w a}
    (hc : L.card = 2) (he : starSubgraph G v L hL = starSubgraph G w M hM) :
    v = w ∧ L = M := by
  have hv : v = w := by
    by_contra hn
    have hw (a : V) (ha : a ∈ L) : a = w := by
      have h : (starSubgraph G v L hL).Adj v a := Or.inl ⟨rfl, ha⟩
      rw [he] at h
      rcases h with h | h
      · exact (hn h.1).elim
      · exact h.1
    have hh := card_le_one.mpr (fun a ha b hb => (hw a ha).trans (hw b hb).symm)
    omega
  subst w
  have hnotL : v ∉ L := fun h => G.irrefl (hL v h)
  have hnotM : v ∉ M := fun h => G.irrefl (hM v h)
  refine ⟨rfl, ?_⟩
  ext a
  have hh := congrArg (fun S : G.Subgraph => S.Adj v a) he
  simpa [starSubgraph, hnotL, hnotM] using hh

/-- Each path of length two is determined by its center and its two-element set of leaves. -/
private theorem copies_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    copies star G = ∑ v, (G.degree v).choose 2 := by
  let B := {S : G.Subgraph | S.verts.ncard = Nat.card (Fin 1 ⊕ Fin 2) ∧
    Nonempty (S.coe ≃g star)}
  let A := (v : V) × ↥((G.neighborFinset v).powersetCard 2)
  have hcard (S : G.Subgraph) (e : S.coe ≃g star) :
      S.verts.ncard = Nat.card (Fin 1 ⊕ Fin 2) :=
    (Nat.card_coe_set_eq _).symm.trans (Nat.card_congr e.toEquiv)
  let adj (a : A) (w : V) (hw : w ∈ a.2.val) : G.Adj a.1 w :=
    (mem_neighborFinset _ _ _).mp ((mem_powersetCard.mp a.2.property).1 hw)
  let f (a : A) : ↥B := by
    let S := starSubgraph G a.1 a.2.val (adj a)
    have he := starSubgraph_iso G a.1 a.2.val (adj a) (mem_powersetCard.mp a.2.property).2
    exact ⟨S, hcard S he.some, he⟩
  have hi : Function.Injective f := by
    rintro ⟨v, L⟩ ⟨w, M⟩ he
    have hh := starSubgraph_unique (hL := adj ⟨v, L⟩) (hM := adj ⟨w, M⟩)
      (mem_powersetCard.mp L.property).2 (congrArg Subtype.val he)
    obtain ⟨rfl, h⟩ := hh
    have h' : L = M := Subtype.ext h
    subst M
    rfl
  have hs : Function.Surjective f := by
    intro S
    have hS : S.val ∈ Set.range (Copy.toSubgraph (A := star) (B := G)) := by
      rw [Copy.range_toSubgraph]
      exact ⟨S.property.2.some.symm⟩
    obtain ⟨g, hg⟩ := hS
    have hL : leaves g ∈ (G.neighborFinset (g (Sum.inl 0))).powersetCard 2 :=
      mem_powersetCard.mpr ⟨fun w hw => (mem_neighborFinset _ _ _).mpr (leaves_adj g w hw),
        leaves_card g⟩
    exact ⟨⟨_, ⟨_, hL⟩⟩, Subtype.ext ((toSubgraph_eq_starSubgraph g).symm.trans hg)⟩
  have he : Nat.card A = Nat.card ↥B := Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)
  change B.ncard = _
  rw [← Nat.card_coe_set_eq, ← he, Nat.card_eq_fintype_card, Fintype.card_sigma]
  change (∑ v, Fintype.card ↥((G.neighborFinset v).powersetCard 2)) = _
  simp only [Fintype.card_coe, card_powersetCard, card_neighborFinset_eq_degree]

private theorem star_sum_lower {V : Type*} [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    (G : SimpleGraph V) (h : KSaturated G (k + 2)) (hn : k + 2 ≤ Fintype.card V) :
    k * (Fintype.card V - 1).choose 2 + (Fintype.card V - k) * k.choose 2 ≤
      ∑ v, (G.degree v).choose 2 := by
  let n := Fintype.card V
  change k * (n - 1).choose 2 + (n - k) * k.choose 2 ≤ _
  change k + 2 ≤ n at hn
  have hnk : k ≤ n := by omega
  have hn₁ : 1 ≤ n := by omega
  have hd (v : V) : k ≤ G.degree v := by
    simpa using degree_ge h (by simpa using hn) v
  have hMc : Gᶜ.edgeFinset.card ≤ (n - k).choose 2 := by
    have hh := card_closingPairs_le G univ (k + 2)
    rw [closingPairs_univ h, card_univ,
      show n - (k + 2) + 2 = n - k by omega] at hh
    exact hh
  have hDc : (∑ v, G.degree v) + 2 * Gᶜ.edgeFinset.card = 2 * n.choose 2 := by
    rw [sum_degrees_eq_twice_card_edges, ← mul_add, edgeFinset_add_compl]
  have hQc : k * Gᶜ.edgeFinset.card ≤ ∑ v, (G.degree v - k + 1).choose 2 := by
    have hh := closingPairs_doubleCount h
    rw [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega] at hh
    exact hh.trans (sum_le_sum fun v _ => closingPairs_neighbors_le G k v)
  let M : ℚ := Gᶜ.edgeFinset.card
  let D : ℚ := ∑ v, (G.degree v : ℚ)
  let q (v : V) : ℚ :=
    ((G.degree v : ℚ) - k + 1) * ((G.degree v : ℚ) - k)
  have hM : M ≤ ((n : ℚ) - k) * ((n : ℚ) - k - 1) / 2 := by
    have hh : M ≤ ((n - k).choose 2 : ℚ) := by unfold M; exact_mod_cast hMc
    rwa [Nat.cast_choose_two, Nat.cast_sub hnk] at hh
  have hD : D = (n : ℚ) * (n - 1) - 2 * M := by
    have hh : D + 2 * M = 2 * (n.choose 2 : ℚ) := by unfold D M; exact_mod_cast hDc
    rw [Nat.cast_choose_two] at hh
    linarith
  have hQ : 2 * (k : ℚ) * M ≤ ∑ v, q v := by
    have hh : (k : ℚ) * M ≤ ∑ v, ((G.degree v - k + 1).choose 2 : ℚ) := by
      unfold M
      exact_mod_cast hQc
    calc
      _ ≤ 2 * (∑ v, ((G.degree v - k + 1).choose 2 : ℚ)) := by linarith
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro v _
        rw [Nat.cast_choose_two, Nat.cast_add, Nat.cast_sub (hd v), Nat.cast_one]
        unfold q
        ring
  have hstar :
      2 * (∑ v, ((G.degree v).choose 2 : ℚ)) =
        (∑ v, q v) + (2 * (k : ℚ) - 2) * D - (n : ℚ) * k * (k - 1) := by
    calc
      _ = ∑ v, (q v + (2 * (k : ℚ) - 2) * G.degree v - (k : ℚ) * (k - 1)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro v _
        rw [Nat.cast_choose_two]
        unfold q
        ring
      _ = _ := by
        simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const,
          card_univ, nsmul_eq_mul, D, n]
        ring
  have hmono : -(2 * (k : ℚ) - 4) * (((n : ℚ) - k) * ((n : ℚ) - k - 1) / 2) ≤
      -(2 * (k : ℚ) - 4) * M := by
    have hk' : (2 : ℚ) ≤ k := by exact_mod_cast hk
    exact mul_le_mul_of_nonpos_left hM (by linarith)
  have hh : 2 * ((k : ℚ) * ((n - 1).choose 2 : ℚ) + ((n - k : ℕ) : ℚ) * (k.choose 2 : ℚ)) ≤
      2 * (∑ v, ((G.degree v).choose 2 : ℚ)) := by
    rw [hstar, hD]
    simp only [Nat.cast_choose_two, Nat.cast_sub hn₁, Nat.cast_one, Nat.cast_sub hnk]
    linarith only [hQ, hmono]
  have hh' : (k : ℚ) * ((n - 1).choose 2 : ℚ) + ((n - k : ℕ) : ℚ) * (k.choose 2 : ℚ) ≤
      ∑ v, ((G.degree v).choose 2 : ℚ) := by linarith
  exact_mod_cast hh'

private noncomputable def splitGraph {V : Type*} (A : Finset V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (x ∈ A ∨ y ∈ A)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem splitGraph_saturated {V : Type*} (A : Finset V) :
    KSaturated (splitGraph A) (A.card + 2) := by
  constructor
  · intro t ht
    have ho : (t \ A).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      by_contra hne
      have ⟨hxt, hxA⟩ := mem_sdiff.mp hx
      have ⟨hyt, hyA⟩ := mem_sdiff.mp hy
      have h : (splitGraph A).Adj x y := ht.1 hxt hyt hne
      exact h.2.elim hxA hyA
    have hh := card_le_card_sdiff_add_card (s := t) (t := A)
    have ht' := ht.2
    omega
  · intro x y hne hn
    have hx : x ∉ A := fun h => hn ⟨hne, Or.inl h⟩
    have hy : y ∉ A := fun h => hn ⟨hne, Or.inr h⟩
    apply IsNClique.not_cliqueFree (s := insert x (insert y A))
    constructor
    · intro a ha b hb hab
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
      rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
      all_goals first
        | exact (hab rfl).elim
        | exact Or.inl ⟨hab, Or.inl ha⟩
        | exact Or.inl ⟨hab, Or.inr hb⟩
        | exact Or.inr ((edge_adj _ _ _ _).mpr ⟨by simp, hab⟩)
    · rw [card_insert_of_notMem (by simp [hne, hx]), card_insert_of_notMem hy]

private theorem splitGraph_copies {V : Type*} [Fintype V] (A : Finset V) :
    copies star (splitGraph A) =
      A.card * (Fintype.card V - 1).choose 2 +
        (Fintype.card V - A.card) * A.card.choose 2 := by
  rw [copies_eq_sum]
  have hh (v : V) :
      (splitGraph A).degree v = if v ∈ A then Fintype.card V - 1 else A.card := by
    split_ifs with hv
    · exact ((splitGraph A).degree_eq_card_sub_one v).mpr (fun {_} h => ⟨h, Or.inl hv⟩)
    · have hN : (splitGraph A).neighborFinset v = A := by
        ext w
        rw [mem_neighborFinset]
        change v ≠ w ∧ (v ∈ A ∨ w ∈ A) ↔ w ∈ A
        exact ⟨fun h => h.2.resolve_left hv, fun h => ⟨fun he => hv (he.symm ▸ h), Or.inr h⟩⟩
      rw [← card_neighborFinset_eq_degree, hN]
  simp_rw [hh, apply_ite (fun d : ℕ => d.choose 2)]
  rw [sum_ite]
  rw [filter_notMem_eq_sdiff]
  simp [card_sdiff_of_subset (subset_univ A)]

private theorem path_saturation {n k : ℕ} (hk : 2 ≤ k) (hn : k + 2 ≤ n) :
    IsLeast {N : ℕ | ∃ G : SimpleGraph (Fin n), KSaturated G (k + 2) ∧ copies star G = N}
      (k * (n - 1).choose 2 + (n - k) * k.choose 2) := by
  let a : Fin n := ⟨k, by omega⟩
  let A := Iio a
  have hA : A.card = k := Fin.card_Iio a
  constructor
  · refine ⟨splitGraph A, ?_, ?_⟩
    · simpa only [hA] using splitGraph_saturated A
    · rw [splitGraph_copies, Fintype.card_fin, hA]
  · rintro N ⟨G, hG, rfl⟩
    rw [copies_eq_sum]
    simpa only [Fintype.card_fin] using star_sum_lower hk G hG (by simpa using hn)

end OMA.PathSaturation

open OMA.PathSaturation

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_00507.main := by
  intro n s hs hn
  have hsize : s - 2 + 2 = s := by omega
  have hcount : n - (s - 2) = n - s + 2 := by omega
  simpa only [hsize, hcount] using
    path_saturation (n := n) (k := s - 2) (by omega) (by omega)
