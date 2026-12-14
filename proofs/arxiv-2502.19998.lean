import OMAStatements.S_arxiv_2502_19998

/- Crux. Number the edges of K4 as 01, 02, 03, 12, 13, 23, and let B
be the exponent vectors of its spanning trees. For every t : Finset (Fin 6)
with t.card = 2, DegreeComponent (SymbolicPower B 2) 4
  (fun i => 1 - if i ∈ t then 1 else 0)
holds exactly when t is one of {0, 5}, {1, 4}, or {2, 3}.
Python checked all 4096 squarefree colon evaluations and every Koszul face.
-/

open OMA.S_arxiv_2502_19998
open scoped BigOperators

universe v w

namespace K4Counterexample

private abbrev Edge := Fin 6

private def trees : Finset (Finset Edge) :=
  {{0, 1, 2}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3},
   {0, 2, 5}, {0, 3, 4}, {0, 3, 5}, {0, 4, 5},
   {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {1, 3, 5},
   {1, 4, 5}, {2, 3, 4}, {2, 3, 5}, {2, 4, 5}}

private def indicator (s : Finset Edge) : Exponent 6 :=
  fun i => if i ∈ s then 1 else 0

private def bases : Finset (Exponent 6) := trees.image indicator

private def stars : Finset (Finset Edge) :=
  {{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}}

private def avoids (t : Finset Edge) : Exponent 6 :=
  fun i => 1 - if i ∈ t then 1 else 0

private def component := DegreeComponent (SymbolicPower bases 2) 4

private theorem indicator_degree (s : Finset Edge) :
    degree (indicator s) = s.card := by
  simp [degree, indicator]

private theorem tree_cards : ∀ s ∈ trees, Finset.card s = 3 := by
  decide

set_option maxRecDepth 10000 in
private theorem tree_exchange :
    ∀ s ∈ trees, ∀ t ∈ trees, ∀ i : Edge, i ∈ s → i ∉ t →
      ∃ j : Edge, j ∉ s ∧ j ∈ t ∧ insert j (s.erase i) ∈ trees := by
  decide

private theorem bases_poly : Polymatroidal bases := by
  refine ⟨?_, ⟨3, ?_⟩, ?_⟩
  · exact ⟨indicator {0, 1, 2}, Finset.mem_image_of_mem _ (by decide)⟩
  · intro a ha
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
    exact (indicator_degree s).trans (tree_cards s hs)
  · intro a ha b hb i hi
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    have his : i ∈ s := by
      by_contra h
      simp [indicator, h] at hi
    have hit : i ∉ t := by
      intro h
      simp [indicator, his, h] at hi
    obtain ⟨j, hjs, hjt, hj⟩ := tree_exchange s hs t ht i his hit
    refine ⟨j, by simp [indicator, hjs, hjt], ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨insert j (s.erase i), hj, ?_⟩
    have hji : j ≠ i := fun e => hjs (e ▸ his)
    funext l
    change indicator (insert j (s.erase i)) l =
      indicator s l - unitExponent i l + unitExponent j l
    by_cases hlj : l = j
    · subst l
      simp [indicator, unitExponent, hjs, hji]
    by_cases hli : l = i
    · subst l
      simp [indicator, unitExponent, his, hlj]
    simp [indicator, unitExponent, hli, hlj]

private def Hits (T : Finset Edge) : Prop :=
  ∀ s ∈ trees, ∃ i ∈ T, i ∈ s

private def Isolates (T : Finset Edge) : Prop :=
  ∀ i ∈ T, ∃ s ∈ trees, ∀ j ∈ T, j ∈ s ↔ j = i

private theorem associated_data {T : Finset Edge} (h : Associated bases T) :
    Hits T ∧ Isolates T := by
  obtain ⟨a, ha⟩ := h
  have ha0 : ¬ MonomialIdeal bases a := by
    intro h
    obtain ⟨i, _, hi⟩ := (ha 0).mp (by simpa using h)
    exact (Nat.not_lt_zero _) hi
  refine ⟨?_, ?_⟩
  · intro s hs
    have hm : MonomialIdeal bases (a + indicator s) := by
      refine ⟨indicator s, Finset.mem_image_of_mem _ hs, ?_⟩
      intro i
      change indicator s i ≤ a i + indicator s i
      omega
    obtain ⟨i, hi, hp⟩ := (ha (indicator s)).mp hm
    refine ⟨i, hi, ?_⟩
    by_contra hn
    simp [indicator, hn] at hp
  · have hz (j : Edge) (hj : j ∈ T) : a j = 0 := by
      by_contra hpos
      obtain ⟨b, hb, hle⟩ := (ha (unitExponent j)).mpr
        ⟨j, hj, by simp [unitExponent]⟩
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hb
      apply ha0
      refine ⟨indicator s, Finset.mem_image_of_mem _ hs, ?_⟩
      intro l
      by_cases hl : l = j
      · subst l
        have hi : indicator s j ≤ 1 := by simp [indicator]; split <;> omega
        exact hi.trans (Nat.one_le_iff_ne_zero.mpr hpos)
      · simpa [Pi.add_apply, unitExponent, hl] using hle l
    intro i hi
    obtain ⟨b, hb, hle⟩ := (ha (unitExponent i)).mpr
      ⟨i, hi, by simp [unitExponent]⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hb
    refine ⟨s, hs, ?_⟩
    have his : i ∈ s := by
      by_contra hn
      apply ha0
      refine ⟨indicator s, Finset.mem_image_of_mem _ hs, ?_⟩
      intro l
      by_cases hl : l = i
      · subst l
        simp [indicator, hn]
      · simpa [Pi.add_apply, unitExponent, hl] using hle l
    intro j hj
    by_cases he : j = i
    · subst j
      simp [his]
    · have hn : j ∉ s := by
        have hjle := hle j
        simpa [Pi.add_apply, unitExponent, he, hz j hj, indicator] using hjle
      simp [he, hn]

private theorem associated_of_data {T : Finset Edge} (hit : Hits T)
    (isolates : Isolates T) : Associated bases T := by
  refine ⟨indicator (Finset.univ \ T), ?_⟩
  intro b
  constructor
  · rintro ⟨g, hg, hle⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨i, hi, his⟩ := hit s hs
    exact ⟨i, hi, by simpa [indicator, hi, his, Pi.add_apply, Nat.one_le_iff_ne_zero,
      Nat.pos_iff_ne_zero] using hle i⟩
  · rintro ⟨i, hi, hbi⟩
    obtain ⟨s, hs, his⟩ := isolates i hi
    refine ⟨indicator s, Finset.mem_image_of_mem _ hs, ?_⟩
    intro j
    by_cases hj : j ∈ T
    · by_cases hji : j = i
      · subst j
        simpa [indicator, hi, (his i hi).mpr rfl, Pi.add_apply] using
          Nat.succ_le_of_lt hbi
      · simp [indicator, mt (his j hj).mp hji]
    · by_cases hjs : j ∈ s <;> simp [indicator, hj, hjs, Pi.add_apply]

set_option maxRecDepth 10000 in
private theorem star_data : ∀ T ∈ stars, Hits T ∧ Isolates T := by
  unfold Hits Isolates
  decide

private theorem symbolic_good (U : Finset Edge)
    (hU : ∀ i : Edge, ∃ s ∈ trees, s ⊆ U.erase i) :
    SymbolicPower bases 2 (indicator U) := by
  intro T hT
  obtain ⟨hit, isolates⟩ := associated_data hT
  obtain ⟨s', hs', hsub⟩ := hU 0
  obtain ⟨i, hi, his'⟩ := hit s' hs'
  have hiU : i ∈ U := (Finset.mem_erase.mp (hsub his')).2
  obtain ⟨t', ht', hsub'⟩ := hU i
  obtain ⟨j, hj, hjt'⟩ := hit t' ht'
  obtain ⟨hji, hjU⟩ := Finset.mem_erase.mp (hsub' hjt')
  obtain ⟨s, hs, his⟩ := isolates i hi
  obtain ⟨t, ht, hjt⟩ := isolates j hj
  refine ⟨fun l => if l ∈ T then 0 else 2, by intro l hl; simp [hl], ?_⟩
  refine ⟨![indicator s, indicator t], ?_, ?_⟩
  · intro l
    fin_cases l
    · exact Finset.mem_image_of_mem _ hs
    · exact Finset.mem_image_of_mem _ ht
  · intro l
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply]
    by_cases hl : l ∈ T
    · simp only [if_pos hl, add_zero, indicator, his l hl, hjt l hl]
      by_cases hli : l = i
      · subst l
        simp [hiU, Ne.symm hji]
      · by_cases hlj : l = j
        · subst l
          simp [hjU, hji]
        · simp [hli, hlj]
    · simp only [if_neg hl]
      have hle (v : Finset Edge) : indicator v l ≤ 1 := by
        unfold indicator
        split <;> omega
      have := hle s
      have := hle t
      omega

private theorem symbolic_cut_obstruction {a : Exponent 6} {T : Finset Edge}
    (hT : T ∈ stars) {j : Edge} (ha : ∀ i ∈ T, a i ≤ if i = j then 1 else 0) :
    ¬ SymbolicPower bases 2 a := by
  intro h
  obtain ⟨hit, isolates⟩ := star_data T hT
  obtain ⟨c, hc, b, hb, hle⟩ := h T (associated_of_data hit isolates)
  obtain ⟨s, hs, hs'⟩ := Finset.mem_image.mp (hb 0)
  obtain ⟨t, ht, ht'⟩ := Finset.mem_image.mp (hb 1)
  have unique_hit (v : Finset Edge) (hv : v ∈ trees) (k : Fin 2)
      (he : indicator v = b k) : j ∈ T ∧ j ∈ v := by
    obtain ⟨l, hl, hlv⟩ := hit v hv
    have hvl : b k l = 1 := by rw [← he]; simp [indicator, hlv]
    have hll := hle l
    simp only [Pi.add_apply, hc l hl, add_zero, Fin.sum_univ_two] at hll
    have hbound := ha l hl
    have hlj : l = j := by
      by_contra hn
      simp only [if_neg hn] at hbound
      fin_cases k <;> simp_all <;> omega
    rw [hlj] at hl hlv
    exact ⟨hl, hlv⟩
  obtain ⟨hj, hjs⟩ := unique_hit s hs 0 hs'
  obtain ⟨_, hjt⟩ := unique_hit t ht 1 ht'
  have hbound := ha j hj
  have hjle := hle j
  simp [Pi.add_apply, hc j hj, Fin.sum_univ_two, ← hs', ← ht', indicator, hjs, hjt] at hjle
  simp at hbound
  omega

private def opposite : Finset (Finset Edge) := {{0, 5}, {1, 4}, {2, 3}}

private theorem opposite_data :
    ∀ t ∈ opposite, (Finset.univ \ t).card = 4 ∧
      ∀ i : Edge, ∃ s ∈ trees, s ⊆ (Finset.univ \ t).erase i := by
  decide

private theorem adjacent_data :
    ∀ i j : Edge, i ≠ j → ({i, j} : Finset Edge) ∉ opposite →
      ∃ T ∈ stars, ∃ l : Edge, ∀ x ∈ T, x = i ∨ x = j ∨ x = l := by
  decide

private theorem opposite_component {t : Finset Edge} (ht : t ∈ opposite)
    {f : Finset Edge} (hf : f ⊆ t) :
    component (avoids f) := by
  obtain ⟨hcard, hdel⟩ := opposite_data t ht
  refine ⟨indicator (Finset.univ \ t), ?_, (indicator_degree _).trans hcard,
    symbolic_good _ hdel⟩
  intro l
  by_cases hlt : l ∈ t
  · simp [indicator, hlt]
  · have hlf : l ∉ f := fun hm => hlt (hf hm)
    simp [indicator, avoids, hlt, hlf]

private theorem adjacent_component {i j : Edge} (hne : i ≠ j)
    (hbad : ({i, j} : Finset Edge) ∉ opposite) :
    ¬ component (avoids {i, j}) := by
  rintro ⟨a, ha, _, hsa⟩
  obtain ⟨T, hT, l, hcases⟩ := adjacent_data i j hne hbad
  apply symbolic_cut_obstruction hT (j := l) ?_ hsa
  intro x hx
  by_cases hxl : x = l
  · subst x
    have hxle := ha l
    simp only [if_pos rfl, if_true]
    change a l ≤ 1 - (if l ∈ ({i, j} : Finset Edge) then 1 else 0) at hxle
    exact hxle.trans (Nat.sub_le ..)
  · have hor := hcases x hx
    rcases hor with h | h | h
    · subst x
      simpa [avoids, hxl] using ha i
    · subst x
      simpa [avoids, hxl] using ha j
    · exact (hxl h).elim

private theorem face_card_two {t : Finset Edge} (ht : t.card = 2) :
    component (avoids t) ↔ t ∈ opposite := by
  constructor
  · intro h
    obtain ⟨i, j, hne, rfl⟩ := Finset.card_eq_two.mp ht
    by_contra hbad
    exact adjacent_component hne hbad h
  · exact fun h => opposite_component h (Finset.Subset.rfl)

private def cycle (t : Finset Edge) : ZMod 2 :=
  if t = {0} ∨ t = {1} then 1 else 0

private theorem cycle_chain : KoszulChain component (fun _ => 1) 1 cycle := by
  classical
  intro t ht
  have he : t = {0} ∨ t = {1} := by
    by_contra hn
    simp [cycle, hn] at ht
  have h05 : ({0, 5} : Finset Edge) ∈ opposite := by decide
  have h14 : ({1, 4} : Finset Edge) ∈ opposite := by decide
  rcases he with rfl | rfl
  · exact ⟨by simp, by simp, opposite_component h05 (by decide)⟩
  · exact ⟨by simp, by simp, opposite_component h14 (by decide)⟩

set_option maxRecDepth 10000 in
private theorem cycle_closed : ∀ t : Finset Edge, koszulBoundary cycle t = 0 := by
  letI : Decidable (∀ t : Finset Edge, koszulBoundary cycle t = 0) :=
    Fintype.decidableForallFintype
  decide

private theorem boundary_at_opposite {b : Finset Edge → ZMod 2}
    (hb : KoszulChain component (fun _ => 1) 2 b)
    {i j : Edge} (hne : j ≠ i) (hpair : ({j, i} : Finset Edge) = {0, 5}) :
    koszulBoundary b {i} = b {0, 5} := by
  have hneg : (-1 : ZMod 2) = 1 := by decide
  unfold koszulBoundary
  simp only [hneg, one_pow, one_mul]
  rw [Finset.sum_eq_single j]
  · rw [← hpair]
  · intro l hl hlj
    have hli : l ≠ i := by simpa using (Finset.mem_sdiff.mp hl).2
    by_contra hzero
    obtain ⟨hcard, _, hc⟩ := hb (insert l {i}) hzero
    have ht := (face_card_two hcard).mp hc
    have hi : i = 0 ∨ i = 5 := by
      have h : i ∈ ({0, 5} : Finset Edge) := by rw [← hpair]; simp
      simpa using h
    have hl' : l ≠ 0 ∧ l ≠ 5 := by
      have h : l ∉ ({0, 5} : Finset Edge) := by rw [← hpair]; simp [hli, hlj]
      simpa using h
    have hbad : ∀ v w : Edge, (v = 0 ∨ v = 5) → w ≠ 0 → w ≠ 5 →
        ({w, v} : Finset Edge) ∉ opposite := by decide
    exact hbad i l hi hl'.1 hl'.2 ht
  · intro h
    exact (h (by simp [hne])).elim

private theorem component_not_linear :
    ¬ ComponentwiseLinear (ZMod 2) (SymbolicPower bases 2) := by
  intro h
  have hex := h 4 (fun _ => 1) 1 (by decide)
  obtain ⟨b, hb, hboundary⟩ := hex cycle cycle_chain cycle_closed
  have h0 := boundary_at_opposite hb (i := 0) (j := 5) (by decide) (by decide)
  have h5 := boundary_at_opposite hb (i := 5) (j := 0) (by decide) (by decide)
  have hz : cycle {0} ≠ cycle {5} := by decide
  exact hz ((hboundary {0}).symm.trans (h0.trans (h5.symm.trans (hboundary {5}))))

private theorem componentwise_of_equiv {K : Type v} {L : Type w} [Field K] [Field L]
    (e : K ≃+* L) {J : Exponent 6 → Prop} (h : ComponentwiseLinear L J) :
    ComponentwiseLinear K J := by
  intro q a p hp c hc hclosed
  let lift (f : Finset Edge → K) : Finset Edge → L := fun t => e (f t)
  have chain (f : Finset Edge → K) (m : ℕ) :
      KoszulChain (DegreeComponent J q) a m (lift f) ↔
        KoszulChain (DegreeComponent J q) a m f := by
    simp [KoszulChain, lift]
  have boundary (f : Finset Edge → K) (t : Finset Edge) :
      koszulBoundary (lift f) t = e (koszulBoundary f t) := by
    simp [koszulBoundary, lift, map_sum]
  obtain ⟨b, hb, hboundary⟩ := h q a p hp (lift c) ((chain c p).mpr hc)
    (fun t => by rw [boundary, hclosed, map_zero])
  let b' : Finset Edge → K := fun t => e.symm (b t)
  have hrecover : lift b' = b := by
    funext t
    exact e.apply_symm_apply _
  refine ⟨b', (chain b' _).mp (by rwa [hrecover]), fun t => e.injective ?_⟩
  rw [← boundary, hrecover, hboundary]

end K4Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2502_19998.main) := by
  intro h
  exact K4Counterexample.component_not_linear
    (K4Counterexample.componentwise_of_equiv ULift.ringEquiv.symm
      (h 6 (ULift (ZMod 2)) K4Counterexample.bases K4Counterexample.bases_poly 2 (by decide)).2)
