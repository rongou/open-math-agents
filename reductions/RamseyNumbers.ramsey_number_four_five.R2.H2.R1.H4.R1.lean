import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1

-- Reduction RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1 of step RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4
-- Credit: @tic-top

/-
Split of the regime where both disjoint cones have 7 or 8 vertices, with the cones relabelled
onto fixed blocks of `Fin 19`.

Rebuilding the 25-vertex graph from the core `C`, the pages `N i` and the cones `X`, `Y`
(two spine ends `u ~ X ∪ pages ∪ {w}`, `w ~ Y ∪ pages ∪ {u}`, pages independent) shows the
regime is exactly a (4,5;25)-graph with an edge `uw` of codegree 4 and `deg u = |X| + 5`,
`deg w = |Y| + 5`. All hypotheses are preserved when the core is pulled back along an
injection `Fin 19 ↪ Fin 19`, so the cones can be moved to `X = [0, |X|)` and
`Y = [|X|, |X| + |Y|)`; the remaining vertices `R` form the last block. The three cases are
* H1: `|X| = |Y| = 8` (`|R| = 3`; both `N(u)` and `N(w)` are (3,5;13)-graphs),
* H2: `|X| = 7`, `|Y| = 8` (`|R| = 4`),
* H3: `|X| = |Y| = 7` (`|R| = 5`; both are (3,5;12)-graphs).
Each is a statement about one fixed vertex partition of `Fin 19`, the form a SAT certificate
over the 171 core edges and 76 page memberships needs.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1

open SimpleGraph

/-- Both cones have 8 vertices (blocks `[0, 8)` and `[8, 16)`): spine ends of degree 13. -/
def H1 : Prop :=
  ∀ (C : SimpleGraph (Fin 19)) (N : Fin 4 → Finset (Fin 19)),
    C.CliqueFree 4 → Cᶜ.CliqueFree 5 →
    (∀ i, (N i).card ≤ 13 ∧ ∀ t, C.IsNClique 3 t → ¬ t ⊆ N i) →
    (∀ v : Fin 19, ∃ i, v ∈ N i) →
    (∀ t : Finset (Fin 19), Cᶜ.IsClique t →
      t.card + (Finset.univ.filter (fun i => Disjoint t (N i))).card ≤ 4) →
    let cone := fun X : Finset (Fin 19) =>
      (∀ t, C.IsNClique 3 t → ¬ t ⊆ X) ∧
      (∀ i, C.IsIndepSet (↑(X ∩ N i) : Set (Fin 19))) ∧
      (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t X)
    let X := Finset.univ.filter (fun v : Fin 19 => v.val < 8)
    let Y := Finset.univ.filter (fun v : Fin 19 => 8 ≤ v.val ∧ v.val < 16)
    cone X → cone Y →
      (∀ i, (X ∩ N i).card ≤ 3 ∧ (Y ∩ N i).card ≤ 3) → False

/-- Cones of sizes 7 and 8 (blocks `[0, 7)` and `[7, 15)`): spine ends of degrees 12 and 13. -/
def H2 : Prop :=
  ∀ (C : SimpleGraph (Fin 19)) (N : Fin 4 → Finset (Fin 19)),
    C.CliqueFree 4 → Cᶜ.CliqueFree 5 →
    (∀ i, (N i).card ≤ 13 ∧ ∀ t, C.IsNClique 3 t → ¬ t ⊆ N i) →
    (∀ v : Fin 19, ∃ i, v ∈ N i) →
    (∀ t : Finset (Fin 19), Cᶜ.IsClique t →
      t.card + (Finset.univ.filter (fun i => Disjoint t (N i))).card ≤ 4) →
    let cone := fun X : Finset (Fin 19) =>
      (∀ t, C.IsNClique 3 t → ¬ t ⊆ X) ∧
      (∀ i, C.IsIndepSet (↑(X ∩ N i) : Set (Fin 19))) ∧
      (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t X)
    let X := Finset.univ.filter (fun v : Fin 19 => v.val < 7)
    let Y := Finset.univ.filter (fun v : Fin 19 => 7 ≤ v.val ∧ v.val < 15)
    cone X → cone Y →
      (∀ i, (X ∩ N i).card ≤ 3 ∧ (Y ∩ N i).card ≤ 3) → False

/-- Both cones have 7 vertices (blocks `[0, 7)` and `[7, 14)`): spine ends of degree 12. -/
def H3 : Prop :=
  ∀ (C : SimpleGraph (Fin 19)) (N : Fin 4 → Finset (Fin 19)),
    C.CliqueFree 4 → Cᶜ.CliqueFree 5 →
    (∀ i, (N i).card ≤ 13 ∧ ∀ t, C.IsNClique 3 t → ¬ t ⊆ N i) →
    (∀ v : Fin 19, ∃ i, v ∈ N i) →
    (∀ t : Finset (Fin 19), Cᶜ.IsClique t →
      t.card + (Finset.univ.filter (fun i => Disjoint t (N i))).card ≤ 4) →
    let cone := fun X : Finset (Fin 19) =>
      (∀ t, C.IsNClique 3 t → ¬ t ⊆ X) ∧
      (∀ i, C.IsIndepSet (↑(X ∩ N i) : Set (Fin 19))) ∧
      (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t X)
    let X := Finset.univ.filter (fun v : Fin 19 => v.val < 7)
    let Y := Finset.univ.filter (fun v : Fin 19 => 7 ≤ v.val ∧ v.val < 14)
    cone X → cone Y →
      (∀ i, (X ∩ N i).card ≤ 3 ∧ (Y ∩ N i).card ≤ 3) → False

/-- An injection of `Fin 19` sending `[0, k)` into `X` and `[k, l)` into `Y`, and nothing
else into `X ∪ Y`. -/
lemma block_embedding (X Y : Finset (Fin 19)) (hdis : Disjoint X Y) (k m l : ℕ)
    (hX : X.card = k) (hY : Y.card = m) (hl : l = k + m) :
    ∃ τ : Fin 19 ↪ Fin 19, ∀ v : Fin 19,
      (τ v ∈ X ↔ v.val < k) ∧ (τ v ∈ Y ↔ (k ≤ v.val ∧ v.val < l)) := by
  subst hl
  have hXY : (X ∪ Y).card = k + m := by rw [Finset.card_union_of_disjoint hdis, hX, hY]
  have hle : k + m ≤ 19 := by
    have := Finset.card_le_univ (X ∪ Y)
    rw [Fintype.card_fin] at this
    omega
  have hR : ((X ∪ Y)ᶜ).card = 19 - (k + m) := by
    rw [Finset.card_compl, Fintype.card_fin, hXY]
  obtain ⟨fX, hfX⟩ := Function.Embedding.exists_of_card_eq_finset (α := Fin k) (s := X)
    (by rw [Fintype.card_fin, hX])
  obtain ⟨fY, hfY⟩ := Function.Embedding.exists_of_card_eq_finset (α := Fin m) (s := Y)
    (by rw [Fintype.card_fin, hY])
  obtain ⟨fR, hfR⟩ := Function.Embedding.exists_of_card_eq_finset
    (α := Fin (19 - (k + m))) (s := (X ∪ Y)ᶜ) (by rw [Fintype.card_fin, hR])
  have memX (a : Fin k) : fX a ∈ X := hfX ▸ Finset.mem_map_of_mem fX (Finset.mem_univ a)
  have memY (a : Fin m) : fY a ∈ Y := hfY ▸ Finset.mem_map_of_mem fY (Finset.mem_univ a)
  have memR (a : Fin (19 - (k + m))) : fR a ∉ X ∧ fR a ∉ Y := by
    have h : fR a ∈ (X ∪ Y)ᶜ := hfR ▸ Finset.mem_map_of_mem fR (Finset.mem_univ a)
    rw [Finset.mem_compl, Finset.mem_union, not_or] at h
    exact h
  let τ : Fin 19 → Fin 19 := fun v =>
    if h : v.val < k then fX ⟨v.val, h⟩
    else if h' : v.val < k + m then fY ⟨v.val - k, by omega⟩
    else fR ⟨v.val - (k + m), by omega⟩
  have eX (v : Fin 19) (h : v.val < k) : τ v = fX ⟨v.val, h⟩ := by
    simp only [τ, dif_pos h]
  have eY (v : Fin 19) (h : ¬ v.val < k) (h' : v.val < k + m) :
      τ v = fY ⟨v.val - k, by omega⟩ := by
    simp only [τ, dif_neg h, dif_pos h']
  have eR (v : Fin 19) (h : ¬ v.val < k) (h' : ¬ v.val < k + m) :
      τ v = fR ⟨v.val - (k + m), by omega⟩ := by
    simp only [τ, dif_neg h, dif_neg h']
  have key : ∀ v : Fin 19, (τ v ∈ X ↔ v.val < k) ∧ (τ v ∈ Y ↔ (k ≤ v.val ∧ v.val < k + m)) := by
    intro v
    by_cases h : v.val < k
    · rw [eX v h]
      have hx := memX ⟨v.val, h⟩
      exact ⟨⟨fun _ => h, fun _ => hx⟩,
        ⟨fun hy => absurd hy (Finset.disjoint_left.mp hdis hx), fun hh => by omega⟩⟩
    · by_cases h' : v.val < k + m
      · rw [eY v h h']
        have hy := memY ⟨v.val - k, by omega⟩
        exact ⟨⟨fun hx => absurd hy (Finset.disjoint_left.mp hdis hx), fun hh => absurd hh h⟩,
          ⟨fun _ => ⟨by omega, h'⟩, fun _ => hy⟩⟩
      · rw [eR v h h']
        have hr := memR ⟨v.val - (k + m), by omega⟩
        exact ⟨⟨fun hx => absurd hx hr.1, fun hh => absurd hh h⟩,
          ⟨fun hy => absurd hy hr.2, fun hh => absurd hh.2 h'⟩⟩
  have inj : Function.Injective τ := by
    intro a b hab
    have ka := key a
    have kb := key b
    rw [hab] at ka
    apply Fin.ext
    by_cases ha : a.val < k
    · have hb : b.val < k := kb.1.mp (ka.1.mpr ha)
      have h := fX.injective ((eX a ha).symm.trans (hab.trans (eX b hb)))
      have h2 := congrArg Fin.val h
      simp only at h2
      omega
    · by_cases ha' : a.val < k + m
      · have hb2 := kb.2.mp (ka.2.mpr ⟨by omega, ha'⟩)
        have hb : ¬ b.val < k := by omega
        have h := fY.injective ((eY a ha ha').symm.trans (hab.trans (eY b hb hb2.2)))
        have h2 := congrArg Fin.val h
        simp only at h2
        omega
      · have hnX : τ b ∉ X := fun hx => ha (ka.1.mp hx)
        have hnY : τ b ∉ Y := fun hy => ha' (ka.2.mp hy).2
        have hb : ¬ b.val < k := fun hb => hnX (kb.1.mpr hb)
        have hb' : ¬ b.val < k + m := fun hb' => hnY (kb.2.mpr ⟨by omega, hb'⟩)
        have h := fR.injective ((eR a ha ha').symm.trans (hab.trans (eR b hb hb')))
        have h2 := congrArg Fin.val h
        simp only at h2
        omega
  exact ⟨⟨τ, inj⟩, key⟩

lemma comap_nclique {G : SimpleGraph (Fin 19)} (τ : Fin 19 ↪ Fin 19) {n : ℕ}
    {t : Finset (Fin 19)} (ht : (G.comap τ).IsNClique n t) : G.IsNClique n (t.map τ) := by
  refine ⟨?_, (Finset.card_map _).trans ht.card_eq⟩
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
  exact ht.isClique hi hj (fun h => hxy (congrArg τ h))

lemma comap_compl_clique {G : SimpleGraph (Fin 19)} (τ : Fin 19 ↪ Fin 19)
    {t : Finset (Fin 19)} (ht : (G.comap τ)ᶜ.IsClique (t : Set (Fin 19))) :
    Gᶜ.IsClique ((t.map τ : Finset (Fin 19)) : Set (Fin 19)) := by
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
  have h := ht hi hj (fun h => hxy (congrArg τ h))
  rw [SimpleGraph.compl_adj] at h ⊢
  exact ⟨hxy, h.2⟩

lemma comap_compl_nclique {G : SimpleGraph (Fin 19)} (τ : Fin 19 ↪ Fin 19) {n : ℕ}
    {t : Finset (Fin 19)} (ht : (G.comap τ)ᶜ.IsNClique n t) : Gᶜ.IsNClique n (t.map τ) :=
  ⟨comap_compl_clique τ ht.isClique, (Finset.card_map _).trans ht.card_eq⟩

/-- Move two disjoint cones of sizes `k` and `m` onto the blocks `[0, k)` and `[k, l)`. -/
lemma fixed_blocks (k m l : ℕ) (hl : l = k + m)
    (H : ∀ (C : SimpleGraph (Fin 19)) (N : Fin 4 → Finset (Fin 19)),
      C.CliqueFree 4 → Cᶜ.CliqueFree 5 →
      (∀ i, (N i).card ≤ 13 ∧ ∀ t, C.IsNClique 3 t → ¬ t ⊆ N i) →
      (∀ v : Fin 19, ∃ i, v ∈ N i) →
      (∀ t : Finset (Fin 19), Cᶜ.IsClique t →
        t.card + (Finset.univ.filter (fun i => Disjoint t (N i))).card ≤ 4) →
      let cone := fun X : Finset (Fin 19) =>
        (∀ t, C.IsNClique 3 t → ¬ t ⊆ X) ∧
        (∀ i, C.IsIndepSet (↑(X ∩ N i) : Set (Fin 19))) ∧
        (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t X)
      let X := Finset.univ.filter (fun v : Fin 19 => v.val < k)
      let Y := Finset.univ.filter (fun v : Fin 19 => k ≤ v.val ∧ v.val < l)
      cone X → cone Y →
        (∀ i, (X ∩ N i).card ≤ 3 ∧ (Y ∩ N i).card ≤ 3) → False)
    (C : SimpleGraph (Fin 19)) (N : Fin 4 → Finset (Fin 19))
    (hC4 : C.CliqueFree 4) (hC5 : Cᶜ.CliqueFree 5)
    (hN : ∀ i, (N i).card ≤ 13 ∧ ∀ t, C.IsNClique 3 t → ¬ t ⊆ N i)
    (hcover : ∀ v : Fin 19, ∃ i, v ∈ N i)
    (hcov : ∀ t : Finset (Fin 19), Cᶜ.IsClique t →
      t.card + (Finset.univ.filter (fun i => Disjoint t (N i))).card ≤ 4)
    (X Y : Finset (Fin 19))
    (hX : (∀ t, C.IsNClique 3 t → ¬ t ⊆ X) ∧
      (∀ i, C.IsIndepSet (↑(X ∩ N i) : Set (Fin 19))) ∧
      (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t X))
    (hY : (∀ t, C.IsNClique 3 t → ¬ t ⊆ Y) ∧
      (∀ i, C.IsIndepSet (↑(Y ∩ N i) : Set (Fin 19))) ∧
      (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t Y))
    (hdis : Disjoint X Y) (hXc : X.card = k) (hYc : Y.card = m)
    (hint : ∀ i, (X ∩ N i).card ≤ 3 ∧ (Y ∩ N i).card ≤ 3) : False := by
  obtain ⟨τ, hτ⟩ := block_embedding X Y hdis k m l hXc hYc hl
  let e : C.comap τ ↪g C := SimpleGraph.Embedding.comap τ C
  let ec : (C.comap τ)ᶜ ↪g Cᶜ := SimpleGraph.Embedding.complEquiv e
  let N' : Fin 4 → Finset (Fin 19) := fun i => Finset.univ.filter (fun v => τ v ∈ N i)
  have memN (i : Fin 4) (v : Fin 19) : v ∈ N' i ↔ τ v ∈ N i := by simp [N']
  -- every hypothesis on a set `S` passes to its pullback `S'`
  have pull_sub {S S' : Finset (Fin 19)} (hmem : ∀ v, v ∈ S' ↔ τ v ∈ S) :
      S'.map τ ⊆ S := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    exact (hmem v).mp hv
  have pull_card {S S' : Finset (Fin 19)} (hmem : ∀ v, v ∈ S' ↔ τ v ∈ S) :
      S'.card ≤ S.card := by
    rw [← Finset.card_map τ]
    exact Finset.card_le_card (pull_sub hmem)
  have pull_cone (S S' : Finset (Fin 19)) (hmem : ∀ v, v ∈ S' ↔ τ v ∈ S)
      (hS : (∀ t, C.IsNClique 3 t → ¬ t ⊆ S) ∧
        (∀ i, C.IsIndepSet (↑(S ∩ N i) : Set (Fin 19))) ∧
        (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t S)) :
      (∀ t, (C.comap τ).IsNClique 3 t → ¬ t ⊆ S') ∧
        (∀ i, (C.comap τ).IsIndepSet (↑(S' ∩ N' i) : Set (Fin 19))) ∧
        (∀ t, (C.comap τ)ᶜ.IsNClique 4 t → ¬ Disjoint t S') := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht hsub
      apply hS.1 (t.map τ) (comap_nclique τ ht)
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
      exact (hmem v).mp (hsub hv)
    · intro i x hx y hy hxy hadj
      obtain ⟨hxS, hxN⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hx)
      obtain ⟨hyS, hyN⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hy)
      exact hS.2.1 i
        (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨(hmem x).mp hxS, (memN i x).mp hxN⟩))
        (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨(hmem y).mp hyS, (memN i y).mp hyN⟩))
        (fun h => hxy (τ.injective h)) hadj
    · intro t ht hd
      apply hS.2.2 (t.map τ) (comap_compl_nclique τ ht)
      rw [Finset.disjoint_left]
      intro x hx hxS
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.disjoint_left.mp hd hv ((hmem v).mpr hxS)
  have hmemX (v : Fin 19) :
      v ∈ Finset.univ.filter (fun v : Fin 19 => v.val < k) ↔ τ v ∈ X := by
    rw [Finset.mem_filter, (hτ v).1]
    simp
  have hmemY (v : Fin 19) :
      v ∈ Finset.univ.filter (fun v : Fin 19 => k ≤ v.val ∧ v.val < l) ↔ τ v ∈ Y := by
    rw [Finset.mem_filter, (hτ v).2]
    simp
  have hmemXN (i : Fin 4) (v : Fin 19) :
      v ∈ Finset.univ.filter (fun v : Fin 19 => v.val < k) ∩ N' i ↔ τ v ∈ X ∩ N i := by
    rw [Finset.mem_inter, Finset.mem_inter, hmemX, memN]
  have hmemYN (i : Fin 4) (v : Fin 19) :
      v ∈ Finset.univ.filter (fun v : Fin 19 => k ≤ v.val ∧ v.val < l) ∩ N' i ↔
        τ v ∈ Y ∩ N i := by
    rw [Finset.mem_inter, Finset.mem_inter, hmemY, memN]
  refine H (C.comap τ) N' (CliqueFree.comap e.isContained hC4)
    (CliqueFree.comap ec.isContained hC5) ?_ ?_ ?_ (pull_cone X _ hmemX hX)
    (pull_cone Y _ hmemY hY) ?_
  · intro i
    refine ⟨(pull_card (memN i)).trans (hN i).1, ?_⟩
    intro t ht hsub
    apply (hN i).2 (t.map τ) (comap_nclique τ ht)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    exact (memN i v).mp (hsub hv)
  · intro v
    obtain ⟨i, hi⟩ := hcover (τ v)
    exact ⟨i, (memN i v).mpr hi⟩
  · intro t ht
    have h := hcov (t.map τ) (comap_compl_clique τ ht)
    rw [Finset.card_map] at h
    have hsub : Finset.univ.filter (fun i => Disjoint t (N' i)) ⊆
        Finset.univ.filter (fun i => Disjoint (t.map τ) (N i)) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ i, ?_⟩
      rw [Finset.disjoint_left] at hi ⊢
      intro x hx hxN
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
      exact hi.2 hv ((memN i v).mpr hxN)
    have := Finset.card_le_card hsub
    omega
  · intro i
    exact ⟨(pull_card (hmemXN i)).trans (hint i).1, (pull_card (hmemYN i)).trans (hint i).2⟩

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1.H4 := by
  intro h1 h2 h3 C N hC4 hC5 hN hcover hcov cone X Y hX hY hdis hx7 hx8 hxy hy8 hint
  rcases (by omega : (X.card = 8 ∧ Y.card = 8) ∨ (X.card = 7 ∧ Y.card = 8) ∨
      (X.card = 7 ∧ Y.card = 7)) with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact fixed_blocks 8 8 16 rfl h1 C N hC4 hC5 hN hcover hcov X Y hX hY hdis ha hb hint
  · exact fixed_blocks 7 8 15 rfl h2 C N hC4 hC5 hN hcover hcov X Y hX hY hdis ha hb hint
  · exact fixed_blocks 7 7 14 rfl h3 C N hC4 hC5 hN hcover hcov X Y hX hY hdis ha hb hint

end OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1
