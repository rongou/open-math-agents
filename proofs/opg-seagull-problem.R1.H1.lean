import OMAReductions.R_opg_seagull_problem_R1
-- Step opg-seagull-problem.R1.H1: hypothesis H1 of reduction opg-seagull-problem.R1
-- Credit: @ehsanmok

open OMA.S_opg_seagull_problem SimpleGraph

/-- Copied from the reduction file `reductions/opg-seagull-problem.R1.lean` (by DevinWatson),
where it is a private lemma. -/
theorem OMA.seagullH1_indep_adj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (hind : G.IndepSetFree 3) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hnxz : ¬ G.Adj x z) (hnyz : ¬ G.Adj y z) :
    G.Adj x y := by
  by_contra hnxy
  apply hind {x, y, z}
  rw [SimpleGraph.isNIndepSet_iff]
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact huv rfl
    · exact hnxy hadj
    · exact hnxz hadj
    · exact hnxy hadj.symm
    · exact huv rfl
    · exact hnyz hadj
    · exact hnxz hadj.symm
    · exact hnyz hadj.symm
    · exact huv rfl
  · rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
    simp [hxy, hxz]

theorem OMA.seagullH1_singleton_connected {V : Type*} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  refine { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_, nonempty := ⟨⟨v, Set.mem_singleton v⟩⟩ }
  have hxy : x = y := (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
  subst hxy
  exact Reachable.refl _

/-- A 5-cycle `v - a - q - p - b - v` gives a `K_3` minor with branch sets
`{v}`, `{a}`, `{b, p, q}`. -/
theorem OMA.seagullH1_k3 {V : Type*} (G : SimpleGraph V) (v a b p q : V)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvp : v ≠ p) (hvq : v ≠ q)
    (hab : a ≠ b) (hap : a ≠ p) (haq : a ≠ q)
    (hbp : G.Adj b p) (hpq : G.Adj p q) (haq' : G.Adj a q) :
    HasCompleteMinor G 3 := by
  have c2 : (G.induce (({b} : Set V) ∪ {p, q})).Connected :=
    SimpleGraph.connected_induce_union (OMA.seagullH1_singleton_connected G b).preconnected
      (SimpleGraph.induce_pair_connected_of_adj hpq).preconnected
      (Set.mem_singleton b) (Set.mem_insert p {q}) hbp
  have d01 : Disjoint ({v} : Set V) {a} := Set.disjoint_singleton.mpr (G.ne_of_adj hva)
  have d02 : Disjoint ({v} : Set V) (({b} : Set V) ∪ {p, q}) :=
    Set.disjoint_singleton_left.mpr (by simp [G.ne_of_adj hvb, hvp, hvq])
  have d12 : Disjoint ({a} : Set V) (({b} : Set V) ∪ {p, q}) :=
    Set.disjoint_singleton_left.mpr (by simp [hab, hap, haq])
  have e01 : ∃ u ∈ ({v} : Set V), ∃ w ∈ ({a} : Set V), G.Adj u w :=
    ⟨v, Set.mem_singleton v, a, Set.mem_singleton a, hva⟩
  have e02 : ∃ u ∈ ({v} : Set V), ∃ w ∈ (({b} : Set V) ∪ {p, q}), G.Adj u w :=
    ⟨v, Set.mem_singleton v, b, Or.inl (Set.mem_singleton b), hvb⟩
  have e12 : ∃ u ∈ ({a} : Set V), ∃ w ∈ (({b} : Set V) ∪ {p, q}), G.Adj u w :=
    ⟨a, Set.mem_singleton a, q, Or.inr (by simp), haq'⟩
  have e10 : ∃ u ∈ ({a} : Set V), ∃ w ∈ ({v} : Set V), G.Adj u w :=
    ⟨a, Set.mem_singleton a, v, Set.mem_singleton v, hva.symm⟩
  have e20 : ∃ u ∈ (({b} : Set V) ∪ {p, q}), ∃ w ∈ ({v} : Set V), G.Adj u w :=
    ⟨b, Or.inl (Set.mem_singleton b), v, Set.mem_singleton v, hvb.symm⟩
  have e21 : ∃ u ∈ (({b} : Set V) ∪ {p, q}), ∃ w ∈ ({a} : Set V), G.Adj u w :=
    ⟨q, Or.inr (by simp), a, Set.mem_singleton a, haq'.symm⟩
  refine ⟨![{v}, {a}, ({b} : Set V) ∪ {p, q}], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨v, Set.mem_singleton v⟩
    · exact ⟨a, Set.mem_singleton a⟩
    · exact ⟨b, Or.inl (Set.mem_singleton b)⟩
  · intro i
    fin_cases i
    · exact OMA.seagullH1_singleton_connected G v
    · exact OMA.seagullH1_singleton_connected G a
    · exact c2
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact d01
    · exact d02
    · exact d01.symm
    · exact absurd rfl hij
    · exact d12
    · exact d02.symm
    · exact d12.symm
    · exact absurd rfl hij
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact e01
    · exact e02
    · exact e10
    · exact absurd rfl hij
    · exact e12
    · exact e20
    · exact e21
    · exact absurd rfl hij

theorem OMA.solution : OMA.R_opg_seagull_problem_R1.H1 := by
  unfold OMA.R_opg_seagull_problem_R1.H1
  intro V _ G hind hconn hcard hcf
  classical
  have indep : ∀ {x y z : V}, x ≠ y → x ≠ z → y ≠ z → ¬ G.Adj x z → ¬ G.Adj y z → G.Adj x y :=
    fun h1 h2 h3 h4 h5 => OMA.seagullH1_indep_adj G hind h1 h2 h3 h4 h5
  have notri : ∀ p q r : V, G.Adj p q → G.Adj p r → G.Adj q r → False :=
    fun p q r h1 h2 h3 => hcf {p, q, r} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩)
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hne
  obtain ⟨N, hN⟩ : ∃ N : Finset V, ∀ w, w ∈ N ↔ G.Adj v w :=
    ⟨G.neighborFinset v, fun w => SimpleGraph.mem_neighborFinset _ _ _⟩
  obtain ⟨M, hM⟩ : ∃ M : Finset V, ∀ w, w ∈ M ↔ (w ≠ v ∧ ¬ G.Adj v w) :=
    ⟨Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w), fun w => by simp⟩
  have hNc : N.card ≤ 2 := by
    by_contra h
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < N.card)
    rw [hN] at ha hb hc
    have nab : ¬ G.Adj a b := fun h => notri v a b ha hb h
    have nac : ¬ G.Adj a c := fun h => notri v a c ha hc h
    have nbc : ¬ G.Adj b c := fun h => notri v b c hb hc h
    exact nab (indep hab hac hbc nac nbc)
  have hMc : M.card ≤ 2 := by
    by_contra h
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < M.card)
    rw [hM] at ha hb hc
    have nav : ¬ G.Adj a v := fun h => ha.2 h.symm
    have nbv : ¬ G.Adj b v := fun h => hb.2 h.symm
    have ncv : ¬ G.Adj c v := fun h => hc.2 h.symm
    exact notri a b c (indep hab ha.1 hb.1 nav nbv) (indep hac ha.1 hc.1 nav ncv)
      (indep hbc hb.1 hc.1 nbv ncv)
  have hV : Fintype.card V ≤ (insert v (N ∪ M)).card := by
    rw [← Finset.card_univ]
    apply Finset.card_le_card
    intro w _
    rw [Finset.mem_insert, Finset.mem_union, hN, hM]
    by_cases hw : w = v
    · exact Or.inl hw
    · by_cases hadj : G.Adj v w
      · exact Or.inr (Or.inl hadj)
      · exact Or.inr (Or.inr ⟨hw, hadj⟩)
  have h1 := Finset.card_insert_le v (N ∪ M)
  have h2 := Finset.card_union_le N M
  obtain ⟨a, b, hab, hNe⟩ := Finset.card_eq_two.mp (by omega : N.card = 2)
  obtain ⟨x, y, hxy, hMe⟩ := Finset.card_eq_two.mp (by omega : M.card = 2)
  have hva : G.Adj v a := (hN a).mp (by rw [hNe]; simp)
  have hvb : G.Adj v b := (hN b).mp (by rw [hNe]; simp)
  have hx : x ≠ v ∧ ¬ G.Adj v x := (hM x).mp (by rw [hMe]; simp)
  have hy : y ≠ v ∧ ¬ G.Adj v y := (hM y).mp (by rw [hMe]; simp)
  have nab : ¬ G.Adj a b := fun h => notri v a b hva hvb h
  have hxya : G.Adj x y :=
    indep hxy hx.1 hy.1 (fun h => hx.2 h.symm) (fun h => hy.2 h.symm)
  have hax : a ≠ x := fun h => hx.2 (h ▸ hva)
  have hay : a ≠ y := fun h => hy.2 (h ▸ hva)
  have hbx : b ≠ x := fun h => hx.2 (h ▸ hvb)
  have hby : b ≠ y := fun h => hy.2 (h ▸ hvb)
  have h3 : (Fintype.card V + 1) / 2 = 3 := by omega
  rw [h3]
  by_cases hax' : G.Adj a x
  · have nay : ¬ G.Adj a y := fun h => notri a x y hax' h hxya
    have hby' : G.Adj b y := by
      by_contra hn
      exact nab (indep hab hay hby nay hn)
    exact OMA.seagullH1_k3 G v a b y x hva hvb hy.1.symm hx.1.symm hab hay hax
      hby' hxya.symm hax'
  · have hbx' : G.Adj b x := by
      by_contra hn
      exact nab (indep hab hax hbx hax' hn)
    have nby : ¬ G.Adj b y := fun h => notri b x y hbx' h hxya
    have hay' : G.Adj a y := by
      by_contra hn
      exact nab (indep hab hay hby hn nby)
    exact OMA.seagullH1_k3 G v a b x y hva hvb hx.1.symm hy.1.symm hab hax hay
      hbx' hxya hay'
