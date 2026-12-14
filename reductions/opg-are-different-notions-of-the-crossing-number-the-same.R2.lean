import OMAStatements.S_opg_are_different_notions_of_the_crossing_number_the_same

-- Reduction opg-are-different-notions-of-the-crossing-number-the-same.R2 of
-- Are different notions of the crossing number the same?
-- Credit: @bigdegenenergy

/-!
# Special-Case and Core Reduction for Crossing Number vs. Pair-Crossing Number

We decompose Pach and Tóth's problem `cr G = pcr G` into:
* `H1` (provable special case): `cr G = pcr G` holds whenever `G` has at most `5` vertices or
  satisfies `cr G ≤ 1` (which covers all planar graphs, all `1`-crossing graphs such as `K₅` and
  `K₃,₃`, and all `34` isomorphism classes of simple graphs on at most `5` vertices).
* `H2` (complementary open core): `cr G = pcr G` holds for every isolate-free graph on at least
  `6` vertices with `2 ≤ cr G`.

To combine `H1` and `H2` into the full statement for an arbitrary finite simple graph `G`, we prove
that deleting all isolated vertices preserves both `cr` and `pcr`: any admissible drawing of `G`
restricts to its non-isolated support without changing edge interiors, and conversely any admissible
drawing of the non-isolated support has compact vertex and arc union in `ℝ²`, allowing all isolated
vertices to be placed injectively outside a horizontal bounding half-plane without meeting any arc.
-/

namespace OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R2

open OMA.S_opg_are_different_notions_of_the_crossing_number_the_same

/-- Crossing number equals pair-crossing number whenever the graph has at most `5` vertices
or crossing number at most `1` (covering all planar graphs, `K₅`, `K₃,₃`, and every graph on
at most `5` vertices). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (Fintype.card V ≤ 5 ∨ cr G ≤ 1) → cr G = pcr G

/-- The open core of Pach and Tóth's conjecture: crossing number equals pair-crossing number
for every isolate-free graph on at least `6` vertices with crossing number at least `2`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ v : V, ∃ w : V, G.Adj v w) → 6 ≤ Fintype.card V → 2 ≤ cr G → cr G = pcr G

lemma drawing_induce_stats {V : Type} {G : SimpleGraph V} {S : Set V}
    (hS : ∀ ⦃u w : V⦄, G.Adj u w → u ∈ S)
    (D : Drawing G) (D' : Drawing (G.induce S))
    (harc : ∀ (d' : (G.induce S).Dart) (t : unitInterval),
      D.arc ⟨(d'.fst.1, d'.snd.1), d'.adj⟩ t = D'.arc d' t) :
    (D.Good ↔ D'.Good) ∧
      D.crossings.ncard = D'.crossings.ncard ∧
      D.crossingPairs.ncard = D'.crossingPairs.ncard := by
  have hm : Function.Injective (Sym2.map (Subtype.val : S → V)) :=
    Sym2.map.injective Subtype.val_injective
  have hedge_iff : ∀ e' : Sym2 S,
      Sym2.map Subtype.val e' ∈ G.edgeSet ↔ e' ∈ (G.induce S).edgeSet := by
    intro e'
    induction e' using Sym2.ind with
    | _ u₁ u₂ => simp [SimpleGraph.mem_edgeSet]
  have hedge_surj : ∀ ⦃e : Sym2 V⦄, e ∈ G.edgeSet → ∃ e' : Sym2 S, Sym2.map Subtype.val e' = e := by
    intro e he
    induction e using Sym2.ind with
    | _ v w =>
      rw [SimpleGraph.mem_edgeSet] at he
      exact ⟨s(⟨v, hS he⟩, ⟨w, hS he.symm⟩), rfl⟩
  have hinner : ∀ e' : Sym2 S, D.inner (Sym2.map Subtype.val e') = D'.inner e' := by
    intro e'
    ext x
    simp only [Drawing.inner, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨d, hd_edge, t, ht, rfl⟩
      let d' : (G.induce S).Dart := ⟨(⟨d.fst, hS d.adj⟩, ⟨d.snd, hS d.adj.symm⟩), d.adj⟩
      have hd_eq : (⟨(d'.fst.1, d'.snd.1), d'.adj⟩ : G.Dart) = d := by
        ext <;> rfl
      have hd'_edge : d'.edge = e' := by
        apply hm
        change d.edge = Sym2.map Subtype.val e'
        exact hd_edge
      refine ⟨d', hd'_edge, t, ht, ?_⟩
      rw [← harc d' t, hd_eq]
    · rintro ⟨d', hd'_edge, t, ht, rfl⟩
      let d : G.Dart := ⟨(d'.fst.1, d'.snd.1), d'.adj⟩
      have hd_edge : d.edge = Sym2.map Subtype.val e' := by
        rw [← hd'_edge]
        rfl
      exact ⟨d, hd_edge, t, ht, harc d' t⟩
  let fc : Sym2 S × Sym2 S × P → Sym2 V × Sym2 V × P :=
    fun p => (Sym2.map Subtype.val p.1, Sym2.map Subtype.val p.2.1, p.2.2)
  have hfc_inj : Function.Injective fc := by
    rintro ⟨a₁, b₁, x₁⟩ ⟨a₂, b₂, x₂⟩ h
    simp only [fc, Prod.mk.injEq] at h
    exact Prod.ext (hm h.1) (Prod.ext (hm h.2.1) h.2.2)
  have hfc_img : fc '' D'.crossings = D.crossings := by
    ext ⟨e₁, e₂, x⟩
    simp only [Set.mem_image, Drawing.crossings, Set.mem_ofPred_eq, fc, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b, y⟩, ⟨ha, hb, hab, hy⟩, rfl, rfl, rfl⟩
      refine ⟨(hedge_iff a).mpr ha, (hedge_iff b).mpr hb, hm.ne_iff.mpr hab, ?_⟩
      rwa [hinner a, hinner b]
    · rintro ⟨he₁, he₂, hne, hx⟩
      obtain ⟨a, rfl⟩ := hedge_surj he₁
      obtain ⟨b, rfl⟩ := hedge_surj he₂
      refine ⟨(a, b, x), ⟨(hedge_iff a).mp he₁, (hedge_iff b).mp he₂, fun h => hne (congrArg _ h), ?_⟩,
        rfl, rfl, rfl⟩
      rwa [← hinner a, ← hinner b]
  let fp : Sym2 S × Sym2 S → Sym2 V × Sym2 V :=
    fun p => (Sym2.map Subtype.val p.1, Sym2.map Subtype.val p.2)
  have hfp_inj : Function.Injective fp := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [fp, Prod.mk.injEq] at h
    exact Prod.ext (hm h.1) (hm h.2)
  have hfp_img : fp '' D'.crossingPairs = D.crossingPairs := by
    ext ⟨e₁, e₂⟩
    simp only [Set.mem_image, Drawing.crossingPairs, Set.mem_ofPred_eq, fp, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab, hne_inter⟩, rfl, rfl⟩
      refine ⟨(hedge_iff a).mpr ha, (hedge_iff b).mpr hb, hm.ne_iff.mpr hab, ?_⟩
      rwa [hinner a, hinner b]
    · rintro ⟨he₁, he₂, hne, hne_inter⟩
      obtain ⟨a, rfl⟩ := hedge_surj he₁
      obtain ⟨b, rfl⟩ := hedge_surj he₂
      refine ⟨(a, b), ⟨(hedge_iff a).mp he₁, (hedge_iff b).mp he₂, fun h => hne (congrArg _ h), ?_⟩,
        rfl, rfl⟩
      rwa [← hinner a, ← hinner b]
  refine ⟨?_, ?_, ?_⟩
  · unfold Drawing.Good
    rw [← hfc_img, Set.finite_image_iff hfc_inj.injOn]
  · rw [← hfc_img, Set.ncard_image_of_injective _ hfc_inj]
  · rw [← hfp_img, Set.ncard_image_of_injective _ hfp_inj]

lemma exists_restrict_drawing {V : Type} {G : SimpleGraph V} {S : Set V}
    (hS : ∀ ⦃u w : V⦄, G.Adj u w → u ∈ S) (D : Drawing G) :
    ∃ D' : Drawing (G.induce S),
      (D.Good ↔ D'.Good) ∧
      D.crossings.ncard = D'.crossings.ncard ∧
      D.crossingPairs.ncard = D'.crossingPairs.ncard := by
  let D' : Drawing (G.induce S) := {
    pos := fun u => D.pos u.1
    pos_inj := D.pos_inj.comp Subtype.val_injective
    arc := fun d' => D.arc ⟨(d'.fst.1, d'.snd.1), d'.adj⟩
    arc_inj := fun _ => D.arc_inj _
    arc_symm := fun d' => D.arc_symm ⟨(d'.fst.1, d'.snd.1), d'.adj⟩
    arc_avoids := fun d' t ht ⟨u, hu⟩ => D.arc_avoids _ t ht ⟨u.1, hu⟩
  }
  exact ⟨D', drawing_induce_stats hS D D' (fun _ _ => rfl)⟩

lemma exists_extend_drawing {V : Type} [Fintype V] {G : SimpleGraph V} {S : Set V}
    (hS : ∀ ⦃u w : V⦄, G.Adj u w → u ∈ S) (D' : Drawing (G.induce S)) :
    ∃ D : Drawing G,
      (D.Good ↔ D'.Good) ∧
      D.crossings.ncard = D'.crossings.ncard ∧
      D.crossingPairs.ncard = D'.crossingPairs.ncard := by
  classical
  have : Finite (G.induce S).Dart := Finite.of_injective _ SimpleGraph.Dart.toProd_injective
  let K : Set ℝ :=
    Set.range (fun u : S => (D'.pos u) 0) ∪
      ⋃ d' : (G.induce S).Dart, Set.range (fun t : unitInterval => (D'.arc d' t) 0)
  have hK : IsCompact K := by
    refine (Set.toFinite _).isCompact.union (isCompact_iUnion fun d' => ?_)
    exact isCompact_range (Continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0) (D'.arc d').continuous)
  obtain ⟨M, hM⟩ := hK.bddAbove
  have hM_pos : ∀ u : S, (D'.pos u) 0 ≤ M :=
    fun u => hM (Or.inl ⟨u, rfl⟩)
  have hM_arc : ∀ (d' : (G.induce S).Dart) (t : unitInterval), (D'.arc d' t) 0 ≤ M :=
    fun d' t => hM (Or.inr (Set.mem_iUnion.mpr ⟨d', t, rfl⟩))
  let idx : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let pos : V → P := fun v =>
    if hv : v ∈ S then D'.pos ⟨v, hv⟩
    else EuclideanSpace.single 0 (M + 1 + ((idx v : ℕ) : ℝ))
  have hpos_mem : ∀ (v : V) (hv : v ∈ S), pos v = D'.pos ⟨v, hv⟩ :=
    fun v hv => dif_pos hv
  have hpos_notMem_zero : ∀ v : V, v ∉ S → (pos v) 0 = M + 1 + ((idx v : ℕ) : ℝ) := by
    intro v hv
    simp [pos, hv]
  have hpos_inj : Function.Injective pos := by
    intro v₁ v₂ h
    by_cases hv₁ : v₁ ∈ S <;> by_cases hv₂ : v₂ ∈ S
    · rw [hpos_mem v₁ hv₁, hpos_mem v₂ hv₂] at h
      exact congrArg Subtype.val (D'.pos_inj h)
    · exfalso
      have h0 : (pos v₁) 0 = (pos v₂) 0 := congrArg (fun x : P => x 0) h
      rw [hpos_mem v₁ hv₁, hpos_notMem_zero v₂ hv₂] at h0
      have hle := hM_pos ⟨v₁, hv₁⟩
      have hnn : (0 : ℝ) ≤ ((idx v₂ : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · exfalso
      have h0 : (pos v₁) 0 = (pos v₂) 0 := congrArg (fun x : P => x 0) h
      rw [hpos_notMem_zero v₁ hv₁, hpos_mem v₂ hv₂] at h0
      have hle := hM_pos ⟨v₂, hv₂⟩
      have hnn : (0 : ℝ) ≤ ((idx v₁ : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · have h0 : (pos v₁) 0 = (pos v₂) 0 := congrArg (fun x : P => x 0) h
      rw [hpos_notMem_zero v₁ hv₁, hpos_notMem_zero v₂ hv₂] at h0
      have hcast : ((idx v₁ : ℕ) : ℝ) = ((idx v₂ : ℕ) : ℝ) := by linarith
      exact idx.injective (Fin.ext (Nat.cast_injective hcast))
  let D : Drawing G := {
    pos := pos
    pos_inj := hpos_inj
    arc := fun d =>
      (D'.arc ⟨(⟨d.fst, hS d.adj⟩, ⟨d.snd, hS d.adj.symm⟩), d.adj⟩).cast
        (hpos_mem d.fst (hS d.adj)) (hpos_mem d.snd (hS d.adj.symm))
    arc_inj := fun d => by
      rw [Path.cast_coe]
      exact D'.arc_inj _
    arc_symm := fun d => by
      apply Path.ext
      funext t
      change D'.arc _ t = D'.arc _ (unitInterval.symm t)
      have hd_symm :
          (⟨(⟨d.symm.fst, hS d.symm.adj⟩, ⟨d.symm.snd, hS d.symm.adj.symm⟩), d.symm.adj⟩ :
            (G.induce S).Dart) =
          (⟨(⟨d.fst, hS d.adj⟩, ⟨d.snd, hS d.adj.symm⟩), d.adj⟩ : (G.induce S).Dart).symm := by
        ext <;> rfl
      rw [hd_symm, D'.arc_symm]
      rfl
    arc_avoids := fun d t ht ⟨v, hv_eq⟩ => by
      rw [Path.cast_coe] at hv_eq
      by_cases hv : v ∈ S
      · rw [hpos_mem v hv] at hv_eq
        exact D'.arc_avoids _ t ht ⟨⟨v, hv⟩, hv_eq⟩
      · have h0 : (pos v) 0 =
            (D'.arc ⟨(⟨d.fst, hS d.adj⟩, ⟨d.snd, hS d.adj.symm⟩), d.adj⟩ t) 0 :=
          congrArg (fun x : P => x 0) hv_eq
        rw [hpos_notMem_zero v hv] at h0
        have hle := hM_arc ⟨(⟨d.fst, hS d.adj⟩, ⟨d.snd, hS d.adj.symm⟩), d.adj⟩ t
        have hnn : (0 : ℝ) ≤ ((idx v : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
  }
  refine ⟨D, drawing_induce_stats hS D D' ?_⟩
  intro d' t
  change D'.arc _ t = D'.arc d' t
  congr 2

lemma cr_induce_eq {V : Type} [Fintype V] (G : SimpleGraph V) {S : Set V}
    (hS : ∀ ⦃u w : V⦄, G.Adj u w → u ∈ S) :
    cr G = cr (G.induce S) := by
  unfold cr
  congr 1
  ext n
  constructor
  · rintro ⟨D, hgood, rfl⟩
    obtain ⟨D', hgood_iff, hcr, _⟩ := exists_restrict_drawing hS D
    exact ⟨D', hgood_iff.mp hgood, by rw [hcr]⟩
  · rintro ⟨D', hgood', rfl⟩
    obtain ⟨D, hgood_iff, hcr, _⟩ := exists_extend_drawing hS D'
    exact ⟨D, hgood_iff.mpr hgood', by rw [hcr]⟩

lemma pcr_induce_eq {V : Type} [Fintype V] (G : SimpleGraph V) {S : Set V}
    (hS : ∀ ⦃u w : V⦄, G.Adj u w → u ∈ S) :
    pcr G = pcr (G.induce S) := by
  unfold pcr
  congr 1
  ext n
  constructor
  · rintro ⟨D, hgood, rfl⟩
    obtain ⟨D', hgood_iff, _, hpcr⟩ := exists_restrict_drawing hS D
    exact ⟨D', hgood_iff.mp hgood, by rw [hpcr]⟩
  · rintro ⟨D', hgood', rfl⟩
    obtain ⟨D, hgood_iff, _, hpcr⟩ := exists_extend_drawing hS D'
    exact ⟨D, hgood_iff.mpr hgood', by rw [hpcr]⟩

theorem main : H1 → H2 → type_of% @OMA.S_opg_are_different_notions_of_the_crossing_number_the_same.main := by
  intro h1 h2 V _ G
  let S : Set V := {v : V | ∃ w : V, G.Adj v w}
  have hS : ∀ ⦃u w : V⦄, G.Adj u w → u ∈ S := fun _ w h => ⟨w, h⟩
  have : Fintype S := Fintype.ofFinite S
  rw [cr_induce_eq G hS, pcr_induce_eq G hS]
  by_cases hsmall : Fintype.card S ≤ 5 ∨ cr (G.induce S) ≤ 1
  · exact h1 S (G.induce S) hsmall
  · obtain ⟨hcard, hcr⟩ := not_or.mp hsmall
    have hiso : ∀ u : S, ∃ w : S, (G.induce S).Adj u w := by
      rintro ⟨u, w, huw⟩
      exact ⟨⟨w, u, huw.symm⟩, huw⟩
    exact h2 S (G.induce S) hiso (by omega) (by omega)

end OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R2
