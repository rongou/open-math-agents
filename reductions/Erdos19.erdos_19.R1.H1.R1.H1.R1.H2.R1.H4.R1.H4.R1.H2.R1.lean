import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1

/-!
A proper five-coloring of the triples can absorb a partial coloring of the pair blocks.
Once the remaining pair degrees are at most seven, maximize the absorption.
Any two remaining degree-seven vertices that started with degree at most seven
cannot be adjacent. Each meets at most two triples and no absorbed pair, so an
edge between them would have a free color.

Thus the remaining forest test only needs edges incident to vertices that
originally had pair degree greater than seven in the peeled core.
-/

namespace E19H4H2Absorb

open Finset
open scoped Classical

private abbrev Blocks := Finset (Finset (Fin 12))
private abbrev Triples (L : Blocks) := L.filter fun a => 3 ≤ a.card
private abbrev Pairs (L : Blocks) := L.filter fun a => a.card = 2
private abbrev Paint (L : Blocks) := ↑(Triples L) → Fin 5
private abbrev Colorable (L : Blocks) : Prop :=
  ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

private abbrev Proper {L : Blocks} (c : Paint L) : Prop :=
  ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

private abbrev PairDegree (E : Blocks) (v : Fin 12) := (E.filter fun e => v ∈ e).card

private abbrev Absorbed (N : Fin 5 → Blocks) : Blocks := Finset.univ.biUnion N

private abbrev ForestOn (E : Blocks) (T : Finset (Fin 12)) : Prop :=
  ∀ B ⊆ T, B.Nonempty →
    ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1

private structure Compatible (M : Blocks) (c : Paint M) (N : Fin 5 → Blocks) : Prop where
  pairs : ∀ i, N i ⊆ Pairs M
  matching : ∀ i, ∀ a ∈ N i, ∀ b ∈ N i, a ≠ b → Disjoint a b
  avoids : ∀ (A : ↑(Triples M)) e, e ∈ N (c A) → Disjoint A.1 e

private abbrev HighEdges (M E : Blocks) : Blocks :=
  E.filter fun e => ∃ v ∈ e, 7 < PairDegree (Pairs M) v

private abbrev Tight (E : Blocks) : Finset (Fin 12) :=
  Finset.univ.filter fun v => PairDegree E v = 7

/-- Check the forest only on edges incident to a vertex of initial pair degree at least eight. -/
private structure Seed (M : Blocks) (c : Paint M) (N : Fin 5 → Blocks) : Prop where
  compatible : Compatible M c N
  degree : ∀ v, PairDegree (Pairs M \ Absorbed N) v ≤ 7
  forest : ForestOn (HighEdges M (Pairs M \ Absorbed N)) (Tight (Pairs M \ Absorbed N))

set_option maxHeartbeats 1000000 in
private theorem free_color {M : Blocks} (c : Paint M) (u v : Fin 12)
    (hu : PairDegree (Triples M) u ≤ 2) (hv : PairDegree (Triples M) v ≤ 2) :
    ∃ i : Fin 5, ∀ A : ↑(Triples M), u ∈ A.1 ∨ v ∈ A.1 → c A ≠ i := by
  let C (w : Fin 12) := ((Triples M).attach.filter fun A => w ∈ A.1).image c
  have hC (w : Fin 12) : (C w).card ≤ PairDegree (Triples M) w := by
    refine Finset.card_image_le.trans (le_of_eq ?_)
    refine Finset.card_bij (fun A _ => A.1) ?_ ?_ ?_
    · intro A hA
      exact Finset.mem_filter.mpr ⟨A.2, (Finset.mem_filter.mp hA).2⟩
    · intro A _ B _ h
      exact Subtype.ext h
    · intro a ha
      obtain ⟨haT, hwa⟩ := Finset.mem_filter.mp ha
      exact ⟨⟨a, haT⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hwa⟩, rfl⟩
  have hsmall : (C u ∪ C v).card < 5 := by
    have := Finset.card_union_le (C u) (C v)
    have huC := hC u
    have hvC := hC v
    omega
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := C u ∪ C v) (t := (Finset.univ : Finset (Fin 5))) (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hsmall)
  refine ⟨i, fun A hA heq => hi ?_⟩
  have hmem (w : Fin 12) (hw : w ∈ A.1) : i ∈ C w := by
    have hA' : A ∈ (Triples M).attach.filter (fun B : ↑(Triples M) => w ∈ B.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hw⟩
    have hcolor : c A ∈ C w := Finset.mem_image_of_mem c hA'
    exact heq ▸ hcolor
  rcases hA with hA | hA
  · exact Finset.mem_union_left _ (hmem u hA)
  · exact Finset.mem_union_right _ (hmem v hA)

private theorem absorbed_subset {N N' : Fin 5 → Blocks} (h : ∀ i, N i ⊆ N' i) :
    Absorbed N ⊆ Absorbed N' := by
  intro e he
  obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.mp he
  exact Finset.mem_biUnion.mpr ⟨i, hi, h i he⟩

set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
theorem color_of_seed {L M : Blocks} (hML : M ⊆ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    {c : Paint M} (hc : Proper c) {N₀ : Fin 5 → Blocks} (hseed : Seed M c N₀) :
    Colorable M := by
  classical
  let Feasible (m : ℕ) : Prop := ∃ N : Fin 5 → Blocks,
    Compatible M c N ∧ (∀ i, N₀ i ⊆ N i) ∧ (Absorbed N).card = m
  have hbound (N : Fin 5 → Blocks) (hN : Compatible M c N) :
      (Absorbed N).card ≤ (Pairs M).card := by
    apply Finset.card_le_card
    intro e he
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
    exact hN.pairs i hi
  have hN₀ : Feasible (Absorbed N₀).card :=
    ⟨N₀, hseed.compatible, fun _ => Finset.Subset.refl _, rfl⟩
  have hbest := Nat.findGreatest_spec (P := Feasible) (hbound N₀ hseed.compatible) hN₀
  obtain ⟨N, hN, hN₀N, hcard⟩ := hbest
  have hmax (N' : Fin 5 → Blocks) (hN' : Compatible M c N') (hsub : ∀ i, N₀ i ⊆ N' i) :
      (Absorbed N').card ≤ (Absorbed N).card := by
    rw [hcard]
    exact Nat.le_findGreatest (P := Feasible) (hbound N' hN') ⟨N', hN', hsub, rfl⟩
  let E := Pairs M \ Absorbed N
  let E₀ := Pairs M \ Absorbed N₀
  have hsub : E ⊆ E₀ := fun _ he => Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp he).1, fun h => (Finset.mem_sdiff.mp he).2 (absorbed_subset hN₀N h)⟩
  have hdeg (v : Fin 12) : PairDegree E v ≤ 7 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hseed.degree v)
  have hnone (w : Fin 12) (hw : PairDegree E w = 7)
      (hlo : PairDegree (Pairs M) w ≤ 7) (i : Fin 5) (e : Finset (Fin 12)) (he : e ∈ N i) :
      w ∉ e := by
    intro hwe
    have heU : e ∈ Absorbed N := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩
    have hproper : E.filter (fun a => w ∈ a) ⊂ (Pairs M).filter (fun a => w ∈ a) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset_filter _ Finset.sdiff_subset, fun heq => ?_⟩
      have heIn : e ∈ E.filter (fun a => w ∈ a) :=
        heq.symm ▸ Finset.mem_filter.mpr ⟨hN.pairs i he, hwe⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp heIn).1).2 heU
    have hlt := Finset.card_lt_card hproper
    change PairDegree E w < PairDegree (Pairs M) w at hlt
    omega
  have htriple (w : Fin 12) (hw : PairDegree E w = 7) :
      PairDegree (Triples M) w ≤ 2 := by
    have hpair : PairDegree E w ≤ (L.filter fun e => e.card = 2 ∧ w ∈ e).card := by
      apply Finset.card_le_card
      intro e he
      obtain ⟨he, hwe⟩ := Finset.mem_filter.mp he
      obtain ⟨heM, he2⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1
      exact Finset.mem_filter.mpr ⟨hML heM, he2, hwe⟩
    have htr : PairDegree (Triples M) w ≤ PairDegree (Triples L) w :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset_filter _ hML))
    have heq := E19H4R1Analytic.deg2_add_two_deg3_eq_11 L hsize hlin hcov hle3 w
    change _ + 2 * PairDegree (Triples L) w = 11 at heq
    omega
  have hhigh : E.filter (fun e => e ⊆ Tight E) ⊆ HighEdges M E₀ := by
    intro e heT
    obtain ⟨he, heT⟩ := Finset.mem_filter.mp heT
    refine Finset.mem_filter.mpr ⟨hsub he, ?_⟩
    by_contra! hlow
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
    have hu : PairDegree E u = 7 := (Finset.mem_filter.mp (heT (by simp))).2
    have hv : PairDegree E v = 7 := (Finset.mem_filter.mp (heT (by simp))).2
    have hlu := hlow u (by simp)
    have hlv := hlow v (by simp)
    obtain ⟨i, hi⟩ := free_color c u v (htriple u hu) (htriple v hv)
    let N' := Function.update N i (insert {u, v} (N i))
    have hNN' (j : Fin 5) : N j ⊆ N' j := by
      by_cases h : j = i
      · subst j
        intro a ha
        simp [N', ha]
      · simp [N', Function.update_of_ne h]
    have hdisj (a : Finset (Fin 12)) (ha : a ∈ N i) : Disjoint {u, v} a := by
      rw [Finset.disjoint_left]
      intro w hw hwa
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hwu | hwv
      · exact hnone u hu hlu i a ha (hwu ▸ hwa)
      · exact hnone v hv hlv i a ha (hwv ▸ hwa)
    have hN' : Compatible M c N' := by
      constructor
      · intro j a ha
        by_cases h : j = i
        · subst j
          rw [show N' i = insert {u, v} (N i) by simp [N']] at ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact (Finset.mem_sdiff.mp he).1
          · exact hN.pairs i ha
        · rw [show N' j = N j by simp [N', Function.update_of_ne h]] at ha
          exact hN.pairs j ha
      · intro j a ha b hb hab
        by_cases h : j = i
        · subst j
          have heq : N' i = insert {u, v} (N i) := by simp [N']
          rw [heq] at ha hb
          rcases Finset.mem_insert.mp ha with rfl | ha <;>
            rcases Finset.mem_insert.mp hb with rfl | hb
          · exact (hab rfl).elim
          · exact hdisj b hb
          · exact (hdisj a ha).symm
          · exact hN.matching i a ha b hb hab
        · have heq : N' j = N j := by simp [N', Function.update_of_ne h]
          rw [heq] at ha hb
          exact hN.matching j a ha b hb hab
      · intro A a ha
        by_cases h : c A = i
        · rw [show N' (c A) = insert {u, v} (N (c A)) by simp [N', h]] at ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · rw [Finset.disjoint_left]
            intro w hw hwp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwp
            exact hi A (hwp.elim (fun heq => Or.inl (heq ▸ hw))
              (fun heq => Or.inr (heq ▸ hw))) h
          · exact hN.avoids A a ha
        · rw [show N' (c A) = N (c A) by simp [N', Function.update_of_ne h]] at ha
          exact hN.avoids A a ha
    have hlt : Absorbed N ⊂ Absorbed N' := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨absorbed_subset hNN', fun heq => (Finset.mem_sdiff.mp he).2 ?_⟩
      rw [heq]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [N']⟩
    exact (not_lt_of_ge (hmax N' hN' (fun j => (hN₀N j).trans (hNN' j)))) (Finset.card_lt_card hlt)
  have hforest : ForestOn E (Tight E) := by
    intro B hB hne
    have hB₀ : B ⊆ Tight E₀ := by
      intro v hv
      have hv7 : PairDegree E v = 7 := (Finset.mem_filter.mp (hB hv)).2
      have hle : PairDegree E v ≤ PairDegree E₀ v :=
        Finset.card_le_card (Finset.filter_subset_filter _ hsub)
      have hge : PairDegree E₀ v ≤ 7 := hseed.degree v
      have heq : PairDegree E₀ v = 7 := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
    obtain ⟨x, hx, hxde⟩ := hseed.forest B hB₀ hne
    refine ⟨x, hx, le_trans (Finset.card_le_card ?_) hxde⟩
    intro a ha
    obtain ⟨haE, hxa, haB⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hhigh (Finset.mem_filter.mpr ⟨haE, haB.trans hB⟩), hxa, haB⟩
  have hfilt (v : Fin 12) :
      E.filter (fun e => v ∈ e) =
        (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N := by
    ext e
    simp only [E, Pairs, Absorbed, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨⟨⟨he, h2⟩, hna⟩, hv⟩ => ⟨⟨he, h2, hv⟩, hna⟩,
      fun ⟨⟨he, h2, hv⟩, hna⟩ => ⟨⟨⟨he, h2⟩, hna⟩, hv⟩⟩
  refine E19H4R1Analytic.color_of_match_absorb_fournier_12 M
    (fun a ha => hsize a (hML ha)) 5 (by decide) c N hc hN.matching hN.avoids ?_ ?_
  · intro v
    have hv := hdeg v
    change (E.filter (fun e => v ∈ e)).card ≤ 7 at hv
    rw [hfilt] at hv
    omega
  · intro B hB hne
    apply hforest B _ hne
    intro v hv
    have h : 5 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \
        Finset.univ.biUnion N).card = 12 := (Finset.mem_filter.mp (hB hv)).2
    have hv7 : (E.filter (fun e => v ∈ e)).card = 7 := by
      rw [hfilt]
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv7⟩

end E19H4H2Absorb

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

open Finset E19H4H2Absorb
open scoped Classical

private structure Setup (L : Blocks) : Prop where
  size : ∀ a ∈ L, 2 ≤ a.card
  linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  cover : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  maxSize : ∀ b ∈ L, b.card ≤ 3
  cardLower : 36 ≤ L.card
  triplesLower : 7 ≤ (Triples L).card
  triplesUpper : (Triples L).card ≤ 15
  full : ((Triples L).biUnion id).card = 12
  degreeNine : ∃ v : Fin 12, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 9
  noFour : ¬ ∃ c : ↑(Triples L) → Fin 4,
    ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B
  five : ∃ c : Paint L, Proper c
  core : ∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
    (∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    19 ≤ M.card ∧
    (∃ e ∈ M, e.card = 2) ∧
    (∃ v : Fin 12, 4 ≤ (M.filter fun e => e.card = 2 ∧ v ∈ e).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑(Triples L) → Fin k),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ v : Fin 12, k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) ∧
      (∀ B : Finset (Fin 12),
        B ⊆ univ.filter (fun v => k + (M.filter fun e => e.card = 2 ∧ v ∈ e).card = 12) →
        B.Nonempty →
        ∃ x ∈ B, ((Pairs M).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)

private def Peeled (L M : Blocks) : Prop :=
  M ⊆ L ∧ Triples L ⊆ M ∧
    ∀ a ∈ M, 12 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card

/-- With maximum pair degree eight, each degree-eight vertex needs one absorbed pair. -/
def H1 : Prop := ∀ (L M : Blocks), Setup L → Peeled L M →
  (∀ v, PairDegree (Pairs M) v ≤ 8) → (∃ v, PairDegree (Pairs M) v = 8) →
  ∃ (c : Paint M) (N : Fin 5 → Blocks), Proper c ∧ Seed M c N

/-- With maximum pair degree nine, each degree-nine vertex needs two absorbed pairs. -/
def H2 : Prop := ∀ (L M : Blocks), Setup L → Peeled L M →
  (∃ v, PairDegree (Pairs M) v = 9) →
  ∃ (c : Paint M) (N : Fin 5 → Blocks), Proper c ∧ Seed M c N

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  classical
  intro h₁ h₂ L hsize hlin hcov hle3 h36 h7 h15 hsupport h9 hno4 h5 hcore
  have hs : Setup L := ⟨hsize, hlin, hcov, hle3, h36, h7, h15, hsupport, h9, hno4, h5, hcore⟩
  obtain ⟨S, hSL, hTS, hSdeg, _⟩ := hcore
  obtain ⟨M, hML, hSM, hMdeg, hExt⟩ :=
    E19H2Core.exists_maximal_peeled_core L S hSL hSdeg
  have hTM : Triples L ⊆ M :=
    fun a ha => hSM (hTS a (mem_filter.mp ha).1 (mem_filter.mp ha).2)
  have hp : Peeled L M := ⟨hML, hTM, hMdeg⟩
  have hcert : ∃ (c : Paint M) (N : Fin 5 → Blocks), Proper c ∧ Seed M c N := by
    by_cases hM9 : ∃ v, PairDegree (Pairs M) v = 9
    · exact h₂ L M hs hp hM9
    have hMle8 (v : Fin 12) : PairDegree (Pairs M) v ≤ 8 := by
      have hL9 := E19H4R1Analytic.deg2_le_9_of_full_support_12 L hsize hlin hcov hle3 hsupport v
      have hbound : PairDegree (Pairs M) v ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card := by
        apply Finset.card_le_card
        intro a ha
        obtain ⟨ha, hva⟩ := Finset.mem_filter.mp ha
        obtain ⟨ha, ha2⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨hML ha, ha2, hva⟩
      have hn : PairDegree (Pairs M) v ≠ 9 := fun heq => hM9 ⟨v, heq⟩
      omega
    by_cases hM8 : ∃ v, PairDegree (Pairs M) v = 8
    · exact h₁ L M hs hp hMle8 hM8
    have hMle7 (v : Fin 12) : PairDegree (Pairs M) v ≤ 7 := by
      have hb := hMle8 v
      have hn : PairDegree (Pairs M) v ≠ 8 := fun heq => hM8 ⟨v, heq⟩
      omega
    have hTeq : Triples M = Triples L := by
      apply Finset.Subset.antisymm (Finset.filter_subset_filter _ hML)
      intro a ha
      exact Finset.mem_filter.mpr ⟨hTM ha, (Finset.mem_filter.mp ha).2⟩
    have h5M : ∃ c : Paint M, Proper c := by
      change ∃ c : ↑(Triples M) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B
      rw [hTeq]
      exact h5
    obtain ⟨c, hc⟩ := h5M
    refine ⟨c, fun _ => ∅, hc, ⟨⟨fun _ => empty_subset _, ?_, ?_⟩, ?_, ?_⟩⟩
    · simp
    · simp
    · intro v
      exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans
        (hMle7 v)
    · intro B _ hB
      obtain ⟨x, hx⟩ := hB
      refine ⟨x, hx, ?_⟩
      have hzero : HighEdges M (Pairs M \ Absorbed (fun _ => ∅)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨v, _, hv⟩ := (Finset.mem_filter.mp he).2
        exact (not_lt_of_ge (hMle7 v)) hv
      rw [hzero]
      simp
  obtain ⟨c, N, hc, hseed⟩ := hcert
  exact hExt (color_of_seed hML hsize hlin hcov hle3 hc hseed)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
