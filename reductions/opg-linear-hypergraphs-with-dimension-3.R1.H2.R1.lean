import OMAReductions.R_opg_linear_hypergraphs_with_dimension_3_R1
import Mathlib

/-!
# Degree-1 Leaf Stripping on Large Edges and Rank-2 / Rank-≥3 Split

Reduces `OMA.R_opg_linear_hypergraphs_with_dimension_3_R1.H2` by proving unconditionally:
1. **Degree-1 vertex stripping on edges of size `≥ 3`**: if `v₀` belongs to a unique hyperedge `e₀`
   and `3 ≤ e₀.ncard`, deleting `v₀` (replacing `e₀` by `e₀ \ {v₀}`) strictly decreases
   `H.vertexSet.ncard` while preserving finiteness, nonemptiness, vertex coverage, linearity,
   `dimensionAtMostThree`, and the exact `R1.H2` Levi-graph hypothesis (removing a degree-1 leaf
   from the Levi graph preserves connected components, per-component edge counts, and existence of
   cycles under any single-edge deletion).
2. **Closed-set perturbation lifting**: any triangle/segment intersection representation of the
   stripped hypergraph `H'` lifts back to `H` by placing a short nondegenerate segment
   `segment ℝ z₀ p_t` inside an open ball `Metric.ball z₀ ε` around the exact witness `z₀` of
   `e₀ \ {v₀}` disjoint from the closed finite union of non-incident shapes and all other edge
   witnesses, choosing `t ∈ (0, ε)` so the new segment is distinct from all existing shapes.
3. **Iterated core stripping** by strong induction on `H.vertexSet.ncard`, eliminating all degree-1
   vertices contained in edges of size `≥ 3`.

Splits the remaining stripped core cleanly into:
* `H1`: every hyperedge has cardinality at most `2` (the graph + singleton-edge regime, where
  incidence dimension `≤ 3` corresponds via Schnyder's theorem to planarity), and
* `H2`: at least one hyperedge has cardinality at least `3` (the genuine stripped hypergraph core).
-/

namespace OMA.R_opg_linear_hypergraphs_with_dimension_3_R1_H2_R1

open OMA.S_opg_linear_hypergraphs_with_dimension_3
open scoped Classical

/-! ### Section 1: Closedness and Diameter Properties of Triangles and Segments -/

private lemma isClosed_of_isTriangleOrSegment {s : Set Plane} (hs : isTriangleOrSegment s) :
    IsClosed s := by
  rcases hs with ⟨a, b, _, rfl⟩ | ⟨v, _, rfl⟩
  · rw [← convexHull_pair]
    exact (Set.toFinite ({a, b} : Set Plane)).isCompact_convexHull (𝕜 := ℝ) |>.isClosed
  · exact (Set.finite_range v).isCompact_convexHull (𝕜 := ℝ) |>.isClosed

private lemma segment_horiz_inj {z₀ : Plane} {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (heq : segment ℝ z₀ (z₀.1 + t₁, z₀.2) = segment ℝ z₀ (z₀.1 + t₂, z₀.2)) :
    t₁ = t₂ := by
  have hmem1 : (z₀.1 + t₁, z₀.2) ∈ segment ℝ z₀ (z₀.1 + t₂, z₀.2) := by
    rw [← heq]; exact right_mem_segment ℝ _ _
  have hmem2 : (z₀.1 + t₂, z₀.2) ∈ segment ℝ z₀ (z₀.1 + t₁, z₀.2) := by
    rw [heq]; exact right_mem_segment ℝ _ _
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, hcomb₁⟩ := hmem1
  obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, hcomb₂⟩ := hmem2
  have hx₁ : a₁ * z₀.1 + b₁ * (z₀.1 + t₂) = z₀.1 + t₁ := congrArg Prod.fst hcomb₁
  have hx₂ : a₂ * z₀.1 + b₂ * (z₀.1 + t₁) = z₀.1 + t₂ := congrArg Prod.fst hcomb₂
  have hb1t2 : b₁ * t₂ = t₁ := by
    have h1 : (a₁ + b₁) * z₀.1 + b₁ * t₂ = z₀.1 + t₁ := by linarith
    rw [hab₁, one_mul] at h1
    linarith
  have hb2t1 : b₂ * t₁ = t₂ := by
    have h2 : (a₂ + b₂) * z₀.1 + b₂ * t₁ = z₀.1 + t₂ := by linarith
    rw [hab₂, one_mul] at h2
    linarith
  have hle1 : t₁ ≤ t₂ := by nlinarith
  have hle2 : t₂ ≤ t₁ := by nlinarith
  linarith

/-! ### Section 2: Levi-Graph Leaf-Deletion Preservation -/

private lemma levi_adj_iff {V : Type*} (H : Hypergraph V) (a b : H.vertexSet ⊕ H.edgeSet) :
    (SimpleGraph.fromRel (incidenceLT H)).Adj a b ↔
      (∃ (v : H.vertexSet) (e : H.edgeSet),
        ((a = Sum.inl v ∧ b = Sum.inr e) ∨ (a = Sum.inr e ∧ b = Sum.inl v)) ∧
        v.1 ∈ e.1) := by
  simp only [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · cases a with
      | inl v =>
        cases b with
        | inl w => simp [incidenceLT] at h
        | inr e => exact ⟨v, e, Or.inl ⟨rfl, rfl⟩, h⟩
      | inr e => simp [incidenceLT] at h
    · cases b with
      | inl v =>
        cases a with
        | inl w => simp [incidenceLT] at h
        | inr e => exact ⟨v, e, Or.inr ⟨rfl, rfl⟩, h⟩
      | inr e => simp [incidenceLT] at h
  · rintro ⟨v, e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hv⟩
    · exact ⟨by simp, Or.inl hv⟩
    · exact ⟨by simp, Or.inr hv⟩

/-! ### Section 3: Single Degree-1 Vertex Stripping on an Edge of Size `≥ 3` -/

private lemma strip_one_leaf {V : Type} (H : Hypergraph V)
    (hH2 : ¬ (∀ c : (SimpleGraph.fromRel (incidenceLT H)).ConnectedComponent,
      (∃ e : Sym2 c.supp, (c.toSimpleGraph.deleteEdges {e}).IsAcyclic) ∨
      {e : H.edgeSet | Sum.inr e ∈ c.supp}.ncard ≤ 4))
    (hfin : H.vertexSet.Finite)
    (hne : ∀ e ∈ H.edgeSet, e.Nonempty)
    (hcov : ⋃₀ H.edgeSet = H.vertexSet)
    (hlin : ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e ≠ f → (e ∩ f).Subsingleton)
    (hdim : dimensionAtMostThree H)
    (v₀ : V) (hv₀ : v₀ ∈ H.vertexSet)
    (e₀ : Set V) (he₀ : e₀ ∈ H.edgeSet) (hv₀_mem : v₀ ∈ e₀)
    (he₀_card : 3 ≤ e₀.ncard)
    (hdeg1 : ∀ e ∈ H.edgeSet, v₀ ∈ e → e = e₀) :
    ∃ H' : Hypergraph V,
      H'.vertexSet.Finite ∧
      H'.vertexSet.ncard < H.vertexSet.ncard ∧
      ¬ (∀ c : (SimpleGraph.fromRel (incidenceLT H')).ConnectedComponent,
        (∃ e : Sym2 c.supp, (c.toSimpleGraph.deleteEdges {e}).IsAcyclic) ∨
        {e : H'.edgeSet | Sum.inr e ∈ c.supp}.ncard ≤ 4) ∧
      (∀ e ∈ H'.edgeSet, e.Nonempty) ∧
      ⋃₀ H'.edgeSet = H'.vertexSet ∧
      (∀ e ∈ H'.edgeSet, ∀ f ∈ H'.edgeSet, e ≠ f → (e ∩ f).Subsingleton) ∧
      dimensionAtMostThree H' ∧
      (hasIntersectionRepresentation H' → hasIntersectionRepresentation H) := by
  -- Define stripped hypergraph H'
  let trim : Set V → Set V := fun e => e \ {v₀}
  let H' : Hypergraph V :=
    { vertexSet := H.vertexSet \ {v₀}
      edgeSet := trim '' H.edgeSet
      subset_vertexSet_of_mem_edgeSet' := by
        rintro _ ⟨e, he, rfl⟩ x ⟨hxe, hne0⟩
        exact ⟨H.subset_vertexSet_of_mem_edgeSet he hxe, hne0⟩ }
  have hfin' : H'.vertexSet.Finite := hfin.subset Set.sdiff_subset
  have hcard_lt : H'.vertexSet.ncard < H.vertexSet.ncard := by
    have hsub : H'.vertexSet ⊂ H.vertexSet :=
      Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, fun h => by
        have hmem : v₀ ∈ H'.vertexSet := h.symm ▸ hv₀
        exact hmem.2 rfl⟩
    exact Set.ncard_lt_ncard hsub hfin
  have hsubsing_ncard : ∀ {s : Set V}, s.Subsingleton → s.ncard ≤ 1 := by
    intro s hs
    by_cases hnes : s.Nonempty
    · obtain ⟨a, ha⟩ := hnes
      have hsub : s ⊆ {a} := fun b hb => hs hb ha
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton a)).trans (by simp)
    · rw [Set.not_nonempty_iff_eq_empty.mp hnes]; simp
  -- `trim` is injective on `H.edgeSet`
  have htrim_inj : ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, trim e = trim f → e = f := by
    intro e he f hf hef
    by_cases hve : v₀ ∈ e
    · have he_eq : e = e₀ := hdeg1 e he hve
      by_cases hvf : v₀ ∈ f
      · exact he_eq.trans (hdeg1 f hf hvf).symm
      · exfalso
        rw [he_eq] at hef
        have hne_ef : e₀ ≠ f := fun h => hvf (h ▸ hv₀_mem)
        have hf_eq : trim f = f := Set.sdiff_singleton_eq_self hvf
        rw [hf_eq] at hef
        have hsub : trim e₀ ⊆ e₀ ∩ f := fun x hx => ⟨hx.1, hef ▸ hx⟩
        have hfin_e₀ : e₀.Finite := hfin.subset (H.subset_vertexSet_of_mem_edgeSet he₀)
        have hcard_trim : (trim e₀).ncard = e₀.ncard - 1 :=
          Set.ncard_sdiff_singleton_of_mem hv₀_mem
        have hcard_inter : (e₀ ∩ f).ncard ≤ 1 :=
          hsubsing_ncard (hlin e₀ he₀ f hf hne_ef)
        have hle : (trim e₀).ncard ≤ (e₀ ∩ f).ncard :=
          Set.ncard_le_ncard hsub (hfin_e₀.subset Set.inter_subset_left)
        omega
    · by_cases hvf : v₀ ∈ f
      · exfalso
        have hf_eq : f = e₀ := hdeg1 f hf hvf
        rw [hf_eq] at hef
        have hne_ef : e₀ ≠ e := fun h => hve (h ▸ hv₀_mem)
        have he_eq : trim e = e := Set.sdiff_singleton_eq_self hve
        rw [he_eq] at hef
        have hsub : trim e₀ ⊆ e₀ ∩ e := fun x hx => ⟨hx.1, hef.symm ▸ hx⟩
        have hfin_e₀ : e₀.Finite := hfin.subset (H.subset_vertexSet_of_mem_edgeSet he₀)
        have hcard_trim : (trim e₀).ncard = e₀.ncard - 1 :=
          Set.ncard_sdiff_singleton_of_mem hv₀_mem
        have hcard_inter : (e₀ ∩ e).ncard ≤ 1 :=
          hsubsing_ncard (hlin e₀ he₀ e he hne_ef)
        have hle : (trim e₀).ncard ≤ (e₀ ∩ e).ncard :=
          Set.ncard_le_ncard hsub (hfin_e₀.subset Set.inter_subset_left)
        omega
      · have he_eq : trim e = e := Set.sdiff_singleton_eq_self hve
        have hf_eq : trim f = f := Set.sdiff_singleton_eq_self hvf
        rw [he_eq, hf_eq] at hef
        exact hef
  let eEquiv : H.edgeSet ≃ H'.edgeSet :=
    Equiv.ofBijective (fun e => ⟨trim e.1, ⟨e.1, e.2, rfl⟩⟩)
      ⟨fun a b h => Subtype.ext (htrim_inj a.1 a.2 b.1 b.2 (congrArg Subtype.val h)),
       by rintro ⟨_, e, he, rfl⟩; exact ⟨⟨e, he⟩, rfl⟩⟩
  have hne' : ∀ e ∈ H'.edgeSet, e.Nonempty := by
    rintro _ ⟨e, he, rfl⟩
    by_cases hve : v₀ ∈ e
    · have he_eq : e = e₀ := hdeg1 e he hve
      rw [he_eq]
      have hcard_trim : (trim e₀).ncard = e₀.ncard - 1 :=
        Set.ncard_sdiff_singleton_of_mem hv₀_mem
      exact Set.nonempty_of_ncard_ne_zero (by omega)
    · have he_eq : trim e = e := Set.sdiff_singleton_eq_self hve
      rw [he_eq]
      exact hne e he
  have hcov' : ⋃₀ H'.edgeSet = H'.vertexSet := by
    ext x
    simp only [H', Set.mem_sUnion, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, hxe, hne0⟩
      exact ⟨H.subset_vertexSet_of_mem_edgeSet he hxe, hne0⟩
    · rintro ⟨hxV, hne0⟩
      rw [← hcov] at hxV
      obtain ⟨e, he, hxe⟩ := Set.mem_sUnion.mp hxV
      exact ⟨trim e, ⟨e, he, rfl⟩, hxe, hne0⟩
  have hlin' : ∀ e ∈ H'.edgeSet, ∀ f ∈ H'.edgeSet, e ≠ f → (e ∩ f).Subsingleton := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ hne_ef
    have hef : e ≠ f := fun h => hne_ef (congrArg trim h)
    exact (hlin e he f hf hef).anti (fun x hx => ⟨hx.1.1, hx.2.1⟩)
  -- Embedding of Levi vertices `ι : V(G') ↪ V(G)`
  let vIncl : H'.vertexSet ↪ H.vertexSet :=
    ⟨fun v => ⟨v.1, v.2.1⟩, fun a b h => Subtype.ext (congrArg (fun x : H.vertexSet => x.1) h)⟩
  let ι : (H'.vertexSet ⊕ H'.edgeSet) ↪ (H.vertexSet ⊕ H.edgeSet) :=
    ⟨Sum.map vIncl eEquiv.symm, Sum.map_injective.mpr ⟨vIncl.injective, eEquiv.symm.injective⟩⟩
  have hinc_iff : ∀ (v : H'.vertexSet) (e' : H'.edgeSet),
      v.1 ∈ e'.1 ↔ (vIncl v).1 ∈ (eEquiv.symm e').1 := by
    intro v e'
    have he'_eq : e'.1 = trim (eEquiv.symm e').1 := by
      have h := congrArg Subtype.val (eEquiv.apply_symm_apply e')
      exact h.symm
    rw [he'_eq]
    simp only [trim, Set.mem_sdiff, Set.mem_singleton_iff, vIncl]
    exact ⟨fun h => h.1, fun h => ⟨h, v.2.2⟩⟩
  have hdim' : dimensionAtMostThree H' := by
    obtain ⟨rank, hrank⟩ := hdim
    refine ⟨fun i => ι.trans (rank i), fun a b => ?_⟩
    simp only [Function.Embedding.trans_apply]
    rw [← hrank (ι a) (ι b)]
    cases a with
    | inl v =>
      cases b with
      | inl w => simp [incidenceLT, ι]
      | inr e' => exact hinc_iff v e'
    | inr e' =>
      cases b with
      | inl w => simp [incidenceLT, ι]
      | inr f' => simp [incidenceLT, ι]
  -- Levi graph preservation: `G'` is `G \ {inl v₀}` where `inl v₀` has unique neighbor `inr e₀`
  let G := SimpleGraph.fromRel (incidenceLT H)
  let G' := SimpleGraph.fromRel (incidenceLT H')
  let lv₀ : H.vertexSet ⊕ H.edgeSet := Sum.inl ⟨v₀, hv₀⟩
  let le₀ : H.vertexSet ⊕ H.edgeSet := Sum.inr ⟨e₀, he₀⟩
  have hι_adj : ∀ a b : H'.vertexSet ⊕ H'.edgeSet, G'.Adj a b ↔ G.Adj (ι a) (ι b) := by
    intro a b
    simp only [G, G', SimpleGraph.fromRel_adj, ι.injective.ne_iff]
    refine and_congr_right fun _ => or_congr ?_ ?_
    · cases a with
      | inl v =>
        cases b with
        | inl w => simp [incidenceLT, ι]
        | inr e' => exact hinc_iff v e'
      | inr e' =>
        cases b with
        | inl w => simp [incidenceLT, ι]
        | inr f' => simp [incidenceLT, ι]
    · cases b with
      | inl v =>
        cases a with
        | inl w => simp [incidenceLT, ι]
        | inr e' => exact hinc_iff v e'
      | inr e' =>
        cases a with
        | inl w => simp [incidenceLT, ι]
        | inr f' => simp [incidenceLT, ι]
  have hι_ne_lv₀ : ∀ a : H'.vertexSet ⊕ H'.edgeSet, ι a ≠ lv₀ := by
    intro a h
    cases a with
    | inl v =>
      have hv : v.1 = v₀ := congrArg (fun x => match x with | Sum.inl u => u.1 | Sum.inr _ => v₀) h
      exact v.2.2 hv
    | inr e' => exact Sum.inr_ne_inl h
  have hmem_range_ι : ∀ x : H.vertexSet ⊕ H.edgeSet, x ≠ lv₀ → ∃ a, ι a = x := by
    intro x hx
    cases x with
    | inl v =>
      have hvne : v.1 ≠ v₀ := fun h => hx (congrArg Sum.inl (Subtype.ext h))
      exact ⟨Sum.inl ⟨v.1, v.2, hvne⟩, rfl⟩
    | inr e =>
      exact ⟨Sum.inr (eEquiv e), by simp [ι]⟩
  have hlv₀_uniq_nbr : ∀ x : H.vertexSet ⊕ H.edgeSet, G.Adj lv₀ x → x = le₀ := by
    intro x hadj
    rw [levi_adj_iff] at hadj
    obtain ⟨v, e, ⟨h1, h2⟩ | ⟨h1, _⟩, hve⟩ := hadj
    · have hv_eq : v = ⟨v₀, hv₀⟩ := (Sum.inl.inj h1).symm
      subst hv_eq
      have he_eq : e.1 = e₀ := hdeg1 e.1 e.2 hve
      rw [h2]
      exact congrArg Sum.inr (Subtype.ext he_eq)
    · exact absurd h1 Sum.inl_ne_inr
  have hlv₀_adj_le₀ : G.Adj lv₀ le₀ := by
    rw [levi_adj_iff]
    exact ⟨⟨v₀, hv₀⟩, ⟨e₀, he₀⟩, Or.inl ⟨rfl, rfl⟩, hv₀_mem⟩
  -- Any walk in `G` between `ι a` and `ι b` lifts to a walk in `G'`
  have hreach_lift : ∀ a b : H'.vertexSet ⊕ H'.edgeSet,
      G.Reachable (ι a) (ι b) → G'.Reachable a b := by
    intro a b ⟨w⟩
    have haux : ∀ (k : ℕ) (x y : H.vertexSet ⊕ H.edgeSet)
        (p : G.Walk x y), p.length = k →
        ∀ (a b : H'.vertexSet ⊕ H'.edgeSet), ι a = x → ι b = y → G'.Reachable a b := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro x y p hlen a b hxa hyb
        cases p with
        | nil =>
          have hab : a = b := ι.injective (hxa.trans hyb.symm)
          exact hab ▸ SimpleGraph.Reachable.refl a
        | @cons _ z _ hadj q =>
          by_cases hz : z = lv₀
          · subst hz
            cases q with
            | nil => exact absurd hyb (hι_ne_lv₀ b)
            | @cons _ u _ hadj2 r =>
              have hux : u = x := by
                have h1 : x = le₀ := hlv₀_uniq_nbr x hadj.symm
                have h2 : u = le₀ := hlv₀_uniq_nbr u hadj2
                exact h2.trans h1.symm
              exact ih r.length (by simp [← hlen]) u y r rfl a b (hxa.trans hux.symm) hyb
          · obtain ⟨a', ha'⟩ := hmem_range_ι z hz
            have hadj' : G'.Adj a a' := (hι_adj a a').mpr (by rw [hxa, ha']; exact hadj)
            have hrest : G'.Reachable a' b := ih q.length (by simp [← hlen]) z y q rfl a' b ha' hyb
            exact SimpleGraph.Reachable.trans hadj'.reachable hrest
    exact haux w.length (ι a) (ι b) w rfl a b rfl rfl
  -- Preserve `hH2`
  have hH2' : ¬ (∀ c : G'.ConnectedComponent,
      (∃ e : Sym2 c.supp, (c.toSimpleGraph.deleteEdges {e}).IsAcyclic) ∨
      {e : H'.edgeSet | Sum.inr e ∈ c.supp}.ncard ≤ 4) := by
    intro hall'
    apply hH2
    intro c
    -- Find a vertex in `c.supp` other than `lv₀`
    have hex_ne : ∃ a : H'.vertexSet ⊕ H'.edgeSet, ι a ∈ c.supp := by
      obtain ⟨x, hx⟩ := c.nonempty_supp
      by_cases hxl : x = lv₀
      · subst hxl
        have hmem_le₀ : le₀ ∈ c.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
          have h1 : G.connectedComponentMk lv₀ = G.connectedComponentMk le₀ :=
            SimpleGraph.ConnectedComponent.eq.mpr hlv₀_adj_le₀.reachable
          exact h1.symm.trans hx
        exact ⟨Sum.inr (eEquiv ⟨e₀, he₀⟩), by simpa [ι] using hmem_le₀⟩
      · obtain ⟨a, rfl⟩ := hmem_range_ι x hxl
        exact ⟨a, hx⟩
    obtain ⟨a₀, ha₀⟩ := hex_ne
    let c' : G'.ConnectedComponent := G'.connectedComponentMk a₀
    have hc_eq : c = G.connectedComponentMk (ι a₀) :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff c (ι a₀)).mp ha₀ |>.symm
    have hsupp_iff : ∀ a : H'.vertexSet ⊕ H'.edgeSet, a ∈ c'.supp ↔ ι a ∈ c.supp := by
      intro a
      rw [hc_eq, SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq, SimpleGraph.ConnectedComponent.eq]
      constructor
      · intro hr
        obtain ⟨w⟩ := hr
        exact ⟨w.map ⟨ι, fun {u v} h => (hι_adj u v).mp h⟩⟩
      · intro hr
        exact hreach_lift a a₀ hr
    rcases hall' c' with ⟨e', hacyc'⟩ | hcard4'
    · left
      let inclC : c'.supp → c.supp := fun x => ⟨ι x.1, (hsupp_iff x.1).mp x.2⟩
      have hinclC_inj : Function.Injective inclC := fun x y h =>
        Subtype.ext (ι.injective (congrArg Subtype.val h))
      refine ⟨Sym2.map inclC e', ?_⟩
      intro u p hp
      -- Any cycle `p` in `c.toSimpleGraph.deleteEdges {Sym2.map inclC e'}` avoids `lv₀`
      have hno_lv₀ : ∀ x ∈ p.support, x.1 ≠ lv₀ := by
        intro x hx hxl
        let q := p.rotate x hx
        have hq_cyc : q.IsCycle := hp.rotate hx
        have hq_len : 3 ≤ q.length := hq_cyc.three_le_length
        have hq_nodup : q.edges.Nodup := hq_cyc.edges_nodup
        cases hq_eq : q with
        | nil =>
          rw [hq_eq] at hq_len
          simp at hq_len
        | @cons _ y _ hxy rest =>
          rw [hq_eq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hq_nodup
          cases hrev_eq : rest.reverse with
          | nil =>
            have hrl : rest.length = 0 := by
              have h1 := congrArg SimpleGraph.Walk.length hrev_eq
              simpa using h1
            rw [hq_eq] at hq_len
            simp [hrl] at hq_len
          | @cons _ z _ hxz rest2 =>
            have hy_eq : y.1 = le₀ := hlv₀_uniq_nbr y.1 (hxl ▸ hxy.1)
            have hz_eq : z.1 = le₀ := hlv₀_uniq_nbr z.1 (hxl ▸ hxz.1)
            have hyz : y = z := Subtype.ext (hy_eq.trans hz_eq.symm)
            have hmem_rev : s(x, z) ∈ rest.reverse.edges := by
              rw [hrev_eq]
              simp
            have hmem_rest : s(x, z) ∈ rest.edges := by
              rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hmem_rev
              exact hmem_rev
            rw [← hyz] at hmem_rest
            exact hq_nodup.1 hmem_rest
      -- Lift `p` to a cycle in `c'.toSimpleGraph.deleteEdges {e'}`
      let Gdel := c.toSimpleGraph.deleteEdges {Sym2.map inclC e'}
      let Gdel' := c'.toSimpleGraph.deleteEdges {e'}
      have hliftWalk : ∀ {x y : c.supp} (w : Gdel.Walk x y),
          (∀ z ∈ w.support, z.1 ≠ lv₀) →
          ∀ (x' y' : c'.supp), inclC x' = x → inclC y' = y →
          ∃ w' : Gdel'.Walk x' y',
            w'.edges.map (Sym2.map inclC) = w.edges ∧
            w'.support.map inclC = w.support := by
        intro x y w
        induction w with
        | nil =>
          intro _ x' y' hx' hy'
          have hxy : x' = y' := hinclC_inj (hx'.trans hy'.symm)
          subst hxy
          exact ⟨.nil, rfl, by simp [hx']⟩
        | @cons x y z hxy rest ih =>
          intro hno x' z' hx' hz'
          have hy_ne : y.1 ≠ lv₀ := hno y (by simp)
          obtain ⟨ay, hay⟩ := hmem_range_ι y.1 hy_ne
          let y' : c'.supp := ⟨ay, (hsupp_iff ay).mpr (hay.symm ▸ y.2)⟩
          have hy'_eq : inclC y' = y := Subtype.ext hay
          have hadj' : Gdel'.Adj x' y' := by
            refine ⟨(hι_adj x'.1 y'.1).mpr ?_, ?_⟩
            · have hx1 : ι x'.1 = x.1 := congrArg Subtype.val hx'
              have hy1 : ι y'.1 = y.1 := congrArg Subtype.val hy'_eq
              rw [hx1, hy1]
              exact hxy.1
            · intro hmem
              have heq_e' : s(x', y') = e' := hmem.1
              apply hxy.2
              refine ⟨?_, Gdel.ne_of_adj hxy⟩
              change s(x, y) = Sym2.map inclC e'
              rw [← hx', ← hy'_eq, ← heq_e', Sym2.map_mk]
          obtain ⟨rest', hrest_e, hrest_s⟩ := ih (fun w hw => hno w (by simp [hw])) y' z' hy'_eq hz'
          refine ⟨.cons hadj' rest', ?_, ?_⟩
          · simp only [SimpleGraph.Walk.edges_cons, List.map_cons, Sym2.map_mk, hx', hy'_eq, hrest_e]
            rfl
          · simp only [SimpleGraph.Walk.support_cons, List.map_cons, hx', hrest_s]
      have hu_ne : u.1 ≠ lv₀ := hno_lv₀ u (SimpleGraph.Walk.start_mem_support p)
      obtain ⟨au, hau⟩ := hmem_range_ι u.1 hu_ne
      let u' : c'.supp := ⟨au, (hsupp_iff au).mpr (hau.symm ▸ u.2)⟩
      have hu'_eq : inclC u' = u := Subtype.ext hau
      obtain ⟨p', hp'_e, hp'_s⟩ := hliftWalk p hno_lv₀ u' u' hu'_eq hu'_eq
      have hp'_cyc : p'.IsCycle := by
        refine {
          edges_nodup := List.Nodup.of_map (Sym2.map inclC) (hp'_e.symm ▸ hp.edges_nodup)
          ne_nil := fun hnil => by
            rw [hnil] at hp'_e
            have h0 : p.edges = [] := hp'_e.symm
            have hlen := hp.three_le_length
            have hle : p.edges.length = p.length := SimpleGraph.Walk.length_edges p
            rw [h0] at hle
            simp at hle
            omega
          support_nodup := by
            have h1 : (p'.support.tail).map inclC = p.support.tail := by
              rw [List.map_tail, hp'_s]
            exact List.Nodup.of_map inclC (h1.symm ▸ hp.support_nodup)
        }
      exact hacyc' p' hp'_cyc
    · right
      -- Edge count in `c` equals edge count in `c'` via `eEquiv`
      have hset_eq : (eEquiv '' {e : H.edgeSet | Sum.inr e ∈ c.supp}) =
          {e' : H'.edgeSet | Sum.inr e' ∈ c'.supp} := by
        ext e'
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨e, he, rfl⟩
          exact (hsupp_iff (Sum.inr (eEquiv e))).mpr (by simpa [ι] using he)
        · intro he'
          refine ⟨eEquiv.symm e', ?_, eEquiv.apply_symm_apply e'⟩
          exact (hsupp_iff (Sum.inr e')).mp he'
      have hcard_eq : {e : H.edgeSet | Sum.inr e ∈ c.supp}.ncard =
          {e' : H'.edgeSet | Sum.inr e' ∈ c'.supp}.ncard := by
        rw [← hset_eq, Set.ncard_image_of_injective _ eEquiv.injective]
      omega
  -- Backward lifting of intersection representation via closed-set perturbation
  have hback : hasIntersectionRepresentation H' → hasIntersectionRepresentation H := by
    rintro ⟨shape', htri', hedge', hcov_rep'⟩
    choose z hz using hedge'
    let e₀' : H'.edgeSet := eEquiv ⟨e₀, he₀⟩
    let z₀ : Plane := z e₀'
    -- Closed finite union of non-incident shapes and other edge witnesses
    let badShapes : Set Plane := ⋃ w ∈ ({w : H'.vertexSet | w.1 ∉ e₀} : Set H'.vertexSet), shape' w
    let badPts : Set Plane := ⋃ f ∈ ({f : H.edgeSet | f.1 ≠ e₀} : Set H.edgeSet), ({z (eEquiv f)} : Set Plane)
    let Bad : Set Plane := badShapes ∪ badPts
    have : Finite H'.vertexSet := hfin'.to_subtype
    have hfinV' : Set.Finite (Set.univ : Set H'.vertexSet) := Set.finite_univ
    have hfinE : H.edgeSet.Finite := by
      have hpow : (Set.powerset H.vertexSet).Finite := hfin.powerset
      exact hpow.subset fun e he => H.subset_vertexSet_of_mem_edgeSet he
    have : Finite H.edgeSet := hfinE.to_subtype
    have hfinE_sub : Set.Finite (Set.univ : Set H.edgeSet) := Set.finite_univ
    have hBad_closed : IsClosed Bad := by
      refine IsClosed.union ?_ ?_
      · exact (hfinV'.subset (Set.subset_univ _)).isClosed_biUnion fun w _ =>
          isClosed_of_isTriangleOrSegment (htri' w)
      · exact (hfinE_sub.subset (Set.subset_univ _)).isClosed_biUnion fun f _ =>
          isClosed_singleton
    have hz₀_notBad : z₀ ∉ Bad := by
      rintro (h1 | h2)
      · simp only [badShapes, Set.mem_iUnion, Set.mem_ofPred_eq] at h1
        obtain ⟨w, hw_not, hmem⟩ := h1
        have hw_in : w.1 ∈ e₀'.1 := (hz e₀' w).mp hmem
        exact hw_not hw_in.1
      · simp only [badPts, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_singleton_iff] at h2
        obtain ⟨f, hf_ne, hzeq⟩ := h2
        have heq_edges : (eEquiv f).1 = e₀'.1 := by
          ext x
          constructor
          · intro hx
            have hxV' : x ∈ H'.vertexSet := H'.subset_vertexSet_of_mem_edgeSet (eEquiv f).2 hx
            have h1 : z (eEquiv f) ∈ shape' ⟨x, hxV'⟩ := (hz (eEquiv f) ⟨x, hxV'⟩).mpr hx
            rw [← hzeq] at h1
            exact (hz e₀' ⟨x, hxV'⟩).mp h1
          · intro hx
            have hxV' : x ∈ H'.vertexSet := H'.subset_vertexSet_of_mem_edgeSet e₀'.2 hx
            have h1 : z₀ ∈ shape' ⟨x, hxV'⟩ := (hz e₀' ⟨x, hxV'⟩).mpr hx
            rw [hzeq] at h1
            exact (hz (eEquiv f) ⟨x, hxV'⟩).mp h1
        have hf_eq : f = ⟨e₀, he₀⟩ := eEquiv.injective (Subtype.ext heq_edges)
        exact hf_ne (congrArg Subtype.val hf_eq)
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hBad_closed.isOpen_compl z₀ hz₀_notBad
    -- Pick `t ∈ (0, ε)` such that `segment ℝ z₀ (z₀.1 + t, z₀.2)` is distinct from all `shape' w`
    let segFun : ℝ → Set Plane := fun t => segment ℝ z₀ (z₀.1 + t, z₀.2)
    have hrange_fin : (Set.range shape').Finite := Set.finite_range shape'
    have hpre_fin : (Set.Ioo (0 : ℝ) ε ∩ segFun ⁻¹' Set.range shape').Finite :=
      Set.Finite.of_finite_image (f := segFun)
        (hrange_fin.subset fun y hy => by
          rcases hy with ⟨t, ⟨_, ht⟩, rfl⟩
          exact ht)
        (fun t₁ ht₁ t₂ ht₂ heq => segment_horiz_inj ht₁.1.1 ht₂.1.1 heq)
    have hIoo_inf : (Set.Ioo (0 : ℝ) ε).Infinite := Set.Ioo_infinite hε_pos
    have hdiff_ne : (Set.Ioo (0 : ℝ) ε \ (Set.Ioo (0 : ℝ) ε ∩ segFun ⁻¹' Set.range shape')).Nonempty :=
      (hIoo_inf.sdiff hpre_fin).nonempty
    obtain ⟨t, ht_Ioo, ht_not⟩ := hdiff_ne
    have ht_pos : 0 < t := ht_Ioo.1
    have ht_lt : t < ε := ht_Ioo.2
    have hseg_fresh : ∀ w : H'.vertexSet, segFun t ≠ shape' w := by
      intro w heq
      exact ht_not ⟨ht_Ioo, ⟨w, heq.symm⟩⟩
    have hseg_in_ball : segFun t ⊆ Metric.ball z₀ ε := by
      have hconv : Convex ℝ (Metric.ball z₀ ε) := convex_ball z₀ ε
      have hz₀_ball : z₀ ∈ Metric.ball z₀ ε := Metric.mem_ball_self hε_pos
      have hp_ball : (z₀.1 + t, z₀.2) ∈ Metric.ball z₀ ε := by
        rw [Metric.mem_ball, Prod.dist_eq]
        have h1 : dist (z₀.1 + t) z₀.1 = t := by
          rw [Real.dist_eq]
          simp [abs_of_pos ht_pos]
        have h2 : dist z₀.2 z₀.2 = 0 := dist_self _
        rw [h1, h2, max_eq_left (le_of_lt ht_pos)]
        exact ht_lt
      exact hconv.segment_subset hz₀_ball hp_ball
    have hseg_notBad : ∀ q ∈ segFun t, q ∉ Bad := fun q hq => hball (hseg_in_ball hq)
    -- Assemble `shape : H.vertexSet ↪ Set Plane`
    let shapeFun : H.vertexSet → Set Plane := fun v =>
      if hv : v.1 = v₀ then segFun t else shape' ⟨v.1, v.2, hv⟩
    have hshape_inj : Function.Injective shapeFun := by
      intro u v huv
      by_cases hu : u.1 = v₀ <;> by_cases hv : v.1 = v₀
      · exact Subtype.ext (hu.trans hv.symm)
      · simp only [shapeFun, dif_pos hu, dif_neg hv] at huv
        exact absurd huv (hseg_fresh _)
      · simp only [shapeFun, dif_neg hu, dif_pos hv] at huv
        exact absurd huv.symm (hseg_fresh _)
      · simp only [shapeFun, dif_neg hu, dif_neg hv] at huv
        exact Subtype.ext (congrArg (fun w : H'.vertexSet => w.1) (shape'.injective huv))
    refine ⟨⟨shapeFun, hshape_inj⟩, ?_, ?_, ?_⟩
    · intro v
      by_cases hv : v.1 = v₀
      · simp only [Function.Embedding.coeFn_mk, shapeFun, dif_pos hv]
        left
        refine ⟨z₀, (z₀.1 + t, z₀.2), ?_, rfl⟩
        intro heq
        have hx : z₀.1 = z₀.1 + t := congrArg Prod.fst heq
        linarith
      · simp only [Function.Embedding.coeFn_mk, shapeFun, dif_neg hv]
        exact htri' ⟨v.1, v.2, hv⟩
    · intro e
      by_cases he : e.1 = e₀
      · refine ⟨z₀, fun v => ?_⟩
        by_cases hv : v.1 = v₀
        · simp only [Function.Embedding.coeFn_mk, shapeFun, dif_pos hv]
          constructor
          · intro _; rw [hv, he]; exact hv₀_mem
          · intro _; exact left_mem_segment ℝ _ _
        · simp only [Function.Embedding.coeFn_mk, shapeFun, dif_neg hv]
          rw [hz e₀' ⟨v.1, v.2, hv⟩]
          change v.1 ∈ trim e₀ ↔ v.1 ∈ e.1
          rw [he]
          simp [trim, hv]
      · refine ⟨z (eEquiv e), fun v => ?_⟩
        by_cases hv : v.1 = v₀
        · simp only [Function.Embedding.coeFn_mk, shapeFun, dif_pos hv]
          constructor
          · intro hmem
            exfalso
            apply hseg_notBad (z (eEquiv e)) hmem
            right
            simp only [badPts, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_singleton_iff]
            exact ⟨e, he, rfl⟩
          · intro hmem
            rw [hv] at hmem
            exact absurd (hdeg1 e.1 e.2 hmem) he
        · simp only [Function.Embedding.coeFn_mk, shapeFun, dif_neg hv]
          rw [hz (eEquiv e) ⟨v.1, v.2, hv⟩]
          change v.1 ∈ trim e.1 ↔ v.1 ∈ e.1
          simp [trim, hv]
    · intro q ⟨v, hvq⟩
      by_cases hq_seg : q ∈ segFun t
      · refine ⟨⟨e₀, he₀⟩, fun u huq => ?_⟩
        by_cases hu : u.1 = v₀
        · rw [hu]; exact hv₀_mem
        · simp only [Function.Embedding.coeFn_mk, shapeFun, dif_neg hu] at huq
          by_contra hu_not
          apply hseg_notBad q hq_seg
          left
          simp only [badShapes, Set.mem_iUnion, Set.mem_ofPred_eq]
          exact ⟨⟨u.1, u.2, hu⟩, hu_not, huq⟩
      · have hv_ne : v.1 ≠ v₀ := by
          intro h
          simp only [Function.Embedding.coeFn_mk, shapeFun, dif_pos h] at hvq
          exact hq_seg hvq
        simp only [Function.Embedding.coeFn_mk, shapeFun, dif_neg hv_ne] at hvq
        obtain ⟨e', he'⟩ := hcov_rep' q ⟨⟨v.1, v.2, hv_ne⟩, hvq⟩
        refine ⟨eEquiv.symm e', fun u huq => ?_⟩
        have hu_ne : u.1 ≠ v₀ := by
          intro h
          simp only [Function.Embedding.coeFn_mk, shapeFun, dif_pos h] at huq
          exact hq_seg huq
        simp only [Function.Embedding.coeFn_mk, shapeFun, dif_neg hu_ne] at huq
        have hmem' : u.1 ∈ e'.1 := he' ⟨u.1, u.2, hu_ne⟩ huq
        exact (hinc_iff ⟨u.1, u.2, hu_ne⟩ e').mp hmem'
  exact ⟨H', hfin', hcard_lt, hH2', hne', hcov', hlin', hdim', hback⟩

/-! ### Section 4: Iterated Stripping and Rank-2 / Rank-≥3 Split -/

private lemma strip_all_leaves {V : Type} (H : Hypergraph V)
    (hH2 : ¬ (∀ c : (SimpleGraph.fromRel (incidenceLT H)).ConnectedComponent,
      (∃ e : Sym2 c.supp, (c.toSimpleGraph.deleteEdges {e}).IsAcyclic) ∨
      {e : H.edgeSet | Sum.inr e ∈ c.supp}.ncard ≤ 4))
    (hfin : H.vertexSet.Finite)
    (hne : ∀ e ∈ H.edgeSet, e.Nonempty)
    (hcov : ⋃₀ H.edgeSet = H.vertexSet)
    (hlin : ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e ≠ f → (e ∩ f).Subsingleton)
    (hdim : dimensionAtMostThree H) :
    ∃ H' : Hypergraph V,
      H'.vertexSet.Finite ∧
      ¬ (∀ c : (SimpleGraph.fromRel (incidenceLT H')).ConnectedComponent,
        (∃ e : Sym2 c.supp, (c.toSimpleGraph.deleteEdges {e}).IsAcyclic) ∨
        {e : H'.edgeSet | Sum.inr e ∈ c.supp}.ncard ≤ 4) ∧
      (∀ e ∈ H'.edgeSet, e.Nonempty) ∧
      ⋃₀ H'.edgeSet = H'.vertexSet ∧
      (∀ e ∈ H'.edgeSet, ∀ f ∈ H'.edgeSet, e ≠ f → (e ∩ f).Subsingleton) ∧
      dimensionAtMostThree H' ∧
      (∀ v ∈ H'.vertexSet, ∀ e ∈ H'.edgeSet, v ∈ e → 3 ≤ e.ncard →
        ∃ f ∈ H'.edgeSet, f ≠ e ∧ v ∈ f) ∧
      (hasIntersectionRepresentation H' → hasIntersectionRepresentation H) := by
  have aux : ∀ k : ℕ, ∀ H : Hypergraph V, H.vertexSet.ncard = k →
      ¬ (∀ c : (SimpleGraph.fromRel (incidenceLT H)).ConnectedComponent,
        (∃ e : Sym2 c.supp, (c.toSimpleGraph.deleteEdges {e}).IsAcyclic) ∨
        {e : H.edgeSet | Sum.inr e ∈ c.supp}.ncard ≤ 4) →
      H.vertexSet.Finite →
      (∀ e ∈ H.edgeSet, e.Nonempty) →
      ⋃₀ H.edgeSet = H.vertexSet →
      (∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e ≠ f → (e ∩ f).Subsingleton) →
      dimensionAtMostThree H →
      ∃ H' : Hypergraph V,
        H'.vertexSet.Finite ∧
        ¬ (∀ c : (SimpleGraph.fromRel (incidenceLT H')).ConnectedComponent,
          (∃ e : Sym2 c.supp, (c.toSimpleGraph.deleteEdges {e}).IsAcyclic) ∨
          {e : H'.edgeSet | Sum.inr e ∈ c.supp}.ncard ≤ 4) ∧
        (∀ e ∈ H'.edgeSet, e.Nonempty) ∧
        ⋃₀ H'.edgeSet = H'.vertexSet ∧
        (∀ e ∈ H'.edgeSet, ∀ f ∈ H'.edgeSet, e ≠ f → (e ∩ f).Subsingleton) ∧
        dimensionAtMostThree H' ∧
        (∀ v ∈ H'.vertexSet, ∀ e ∈ H'.edgeSet, v ∈ e → 3 ≤ e.ncard →
          ∃ f ∈ H'.edgeSet, f ≠ e ∧ v ∈ f) ∧
        (hasIntersectionRepresentation H' → hasIntersectionRepresentation H) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro H hk hH2 hfin hne hcov hlin hdim
      by_cases hleaf : ∃ v₀ ∈ H.vertexSet, ∃ e₀ ∈ H.edgeSet,
          v₀ ∈ e₀ ∧ 3 ≤ e₀.ncard ∧ ∀ e ∈ H.edgeSet, v₀ ∈ e → e = e₀
      · obtain ⟨v₀, hv₀, e₀, he₀, hv₀_mem, he₀_card, hdeg1⟩ := hleaf
        obtain ⟨H₁, hfin₁, hlt₁, hH2₁, hne₁, hcov₁, hlin₁, hdim₁, hback₁⟩ :=
          strip_one_leaf H hH2 hfin hne hcov hlin hdim v₀ hv₀ e₀ he₀ hv₀_mem he₀_card hdeg1
        obtain ⟨H', hfin', hH2', hne', hcov', hlin', hdim', hstripped', hback₂⟩ :=
          ih H₁.vertexSet.ncard (by omega) H₁ rfl hH2₁ hfin₁ hne₁ hcov₁ hlin₁ hdim₁
        exact ⟨H', hfin', hH2', hne', hcov', hlin', hdim', hstripped', hback₁ ∘ hback₂⟩
      · refine ⟨H, hfin, hH2, hne, hcov, hlin, hdim, ?_, id⟩
        intro v hv e he hve hcard
        by_contra hno
        push Not at hno
        exact hleaf ⟨v, hv, e, he, hve, hcard, fun f hf hvf => by
          by_contra hne_fe
          exact hno f hf hne_fe hvf⟩
  exact aux H.vertexSet.ncard H rfl hH2 hfin hne hcov hlin hdim

/-- Rank-2 (graph + singleton-edge) regime at `Type 0`: every hyperedge has size at most `2`
(where incidence dimension `≤ 3` characterizes planarity by Schnyder's theorem). -/
def H1 : Prop :=
  ∀ (V : Type) (H : Hypergraph V),
    (∀ e ∈ H.edgeSet, e.ncard ≤ 2) →
    ¬ (∀ c : (SimpleGraph.fromRel (incidenceLT H)).ConnectedComponent,
      (∃ e : Sym2 c.supp, (c.toSimpleGraph.deleteEdges {e}).IsAcyclic) ∨
      {e : H.edgeSet | Sum.inr e ∈ c.supp}.ncard ≤ 4) →
    H.vertexSet.Finite →
    (∀ e ∈ H.edgeSet, e.Nonempty) →
    ⋃₀ H.edgeSet = H.vertexSet →
    (∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e ≠ f → (e ∩ f).Subsingleton) →
    dimensionAtMostThree H →
    hasIntersectionRepresentation H

/-- Genuine stripped linear-hypergraph core at `Type 0`: at least one hyperedge has size `≥ 3`,
and every vertex inside any hyperedge of size `≥ 3` has degree at least `2`. -/
def H2 : Prop :=
  ∀ (V : Type) (H : Hypergraph V),
    (∃ e ∈ H.edgeSet, 3 ≤ e.ncard) →
    (∀ v ∈ H.vertexSet, ∀ e ∈ H.edgeSet, v ∈ e → 3 ≤ e.ncard →
      ∃ f ∈ H.edgeSet, f ≠ e ∧ v ∈ f) →
    ¬ (∀ c : (SimpleGraph.fromRel (incidenceLT H)).ConnectedComponent,
      (∃ e : Sym2 c.supp, (c.toSimpleGraph.deleteEdges {e}).IsAcyclic) ∨
      {e : H.edgeSet | Sum.inr e ∈ c.supp}.ncard ≤ 4) →
    H.vertexSet.Finite →
    (∀ e ∈ H.edgeSet, e.Nonempty) →
    ⋃₀ H.edgeSet = H.vertexSet →
    (∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e ≠ f → (e ∩ f).Subsingleton) →
    dimensionAtMostThree H →
    hasIntersectionRepresentation H

theorem main : H1 → H2 → OMA.R_opg_linear_hypergraphs_with_dimension_3_R1.H2 := by
  intro h1 h2 V H hH2 hfin hne hcov hlin hdim
  obtain ⟨H', hfin', hH2', hne', hcov', hlin', hdim', hstripped', hback⟩ :=
    strip_all_leaves H hH2 hfin hne hcov hlin hdim
  apply hback
  by_cases hrank2 : ∀ e ∈ H'.edgeSet, e.ncard ≤ 2
  · exact h1 V H' hrank2 hH2' hfin' hne' hcov' hlin' hdim'
  · push Not at hrank2
    obtain ⟨e, he, hgt⟩ := hrank2
    exact h2 V H' ⟨e, he, by omega⟩ hstripped' hH2' hfin' hne' hcov' hlin' hdim'

end OMA.R_opg_linear_hypergraphs_with_dimension_3_R1_H2_R1
