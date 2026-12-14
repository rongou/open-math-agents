import OMAReductions.R_opg_behzads_conjecture_R2_H2_R1

/-!
# Reduction of high-degree total colouring to connected cores

The proof splits a graph into components and recursively deletes vertices of degree at most two.
It remains to colour connected graphs of minimum degree at least three, split into regular and
nonregular graphs.  The third hypothesis is the independent extension step for a deleted vertex.
-/

namespace OMA.R_opg_behzads_conjecture_R2_H2_R1_H2_R2

open OMA.S_opg_behzads_conjecture

/-- Connected regular cores of minimum degree at least three. -/
def H1 : Prop :=
  ∀ (d : ℕ), 6 ≤ d → ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ d → G.Connected → 3 ≤ G.minDegree → G.IsRegularOfDegree G.maxDegree →
      ∃ (cv : V → Fin (d + 2)) (ce : G.edgeSet → Fin (d + 2)), IsTotalColoring G cv ce

/-- Connected nonregular cores of minimum degree at least three. -/
def H2 : Prop :=
  ∀ (d : ℕ), 6 ≤ d → ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ d → G.Connected → 3 ≤ G.minDegree → ¬ G.IsRegularOfDegree G.maxDegree →
      ∃ (cv : V → Fin (d + 2)) (ce : G.edgeSet → Fin (d + 2)), IsTotalColoring G cv ce

/-- A colouring survives adding back a vertex of degree at most two. -/
def H3 : Prop :=
  ∀ (d : ℕ), 6 ≤ d → ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ d → ∀ (v : V), G.degree v ≤ 2 →
      (∃ (cv' : {x : V | x ≠ v} → Fin (d + 2))
        (ce' : (G.induce {x : V | x ≠ v}).edgeSet → Fin (d + 2)),
        IsTotalColoring (G.induce {x : V | x ≠ v}) cv' ce') →
      ∃ (cv : V → Fin (d + 2)) (ce : G.edgeSet → Fin (d + 2)), IsTotalColoring G cv ce

section Helpers

private lemma cast_coloring {V : Type} {G : SimpleGraph V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : ∃ (cv : V → Fin k₁) (ce : G.edgeSet → Fin k₁), IsTotalColoring G cv ce) :
    ∃ (cv : V → Fin k₂) (ce : G.edgeSet → Fin k₂), IsTotalColoring G cv ce := by
  obtain ⟨cv, ce, h1, h2, h3⟩ := h
  refine ⟨fun v => Fin.castLE hk (cv v), fun e => Fin.castLE hk (ce e), ?_, ?_, ?_⟩
  · intro u v huv hc
    exact h1 u v huv (Fin.castLE_injective hk hc)
  · intro e f hef hs hc
    exact h2 e f hef hs (Fin.castLE_injective hk hc)
  · intro e v hv hc
    exact h3 e v hv (Fin.castLE_injective hk hc)

private lemma exists_edge_induce {V : Type} {G : SimpleGraph V} (S : Set V)
    (e : G.edgeSet) (hs : ∀ v ∈ (e : Sym2 V), v ∈ S) :
    ∃ e' : (G.induce S).edgeSet, Sym2.map Subtype.val e'.1 = e.1 := by
  rcases e with ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ u v =>
    refine ⟨⟨s(⟨u, hs u (Sym2.mem_mk_left u v)⟩, ⟨v, hs v (Sym2.mem_mk_right u v)⟩), ?_⟩, rfl⟩
    simpa [SimpleGraph.mem_edgeSet] using hz

private lemma induce_edge_mem_iff {V : Type} {G : SimpleGraph V} {S : Set V}
    {e : G.edgeSet} {e' : (G.induce S).edgeSet} (he : Sym2.map Subtype.val e'.1 = e.1)
    (v : S) : v ∈ e'.1 ↔ v.1 ∈ e.1 := by
  rw [← he, Sym2.mem_map]
  constructor
  · intro hv
    exact ⟨v, hv, rfl⟩
  · rintro ⟨w, hw, hvw⟩
    exact Subtype.ext hvw ▸ hw

private lemma induce_edge_inj {V : Type} {G : SimpleGraph V} {S : Set V}
    {e₁ e₂ : G.edgeSet} {e₁' e₂' : (G.induce S).edgeSet}
    (h1 : Sym2.map Subtype.val e₁'.1 = e₁.1) (h2 : Sym2.map Subtype.val e₂'.1 = e₂.1)
    (he : e₁' = e₂') : e₁ = e₂ := by
  apply Subtype.ext
  rw [← h1, ← h2, he]

private lemma glue_disjoint_cut {V : Type} {G : SimpleGraph V}
    (P : V → Prop) [DecidablePred P] (hcut : ∀ u v, G.Adj u v → (P u ↔ P v)) {k : ℕ}
    (hP : ∃ (cv : {x | P x} → Fin k) (ce : (G.induce {x | P x}).edgeSet → Fin k),
      IsTotalColoring (G.induce {x | P x}) cv ce)
    (hNP : ∃ (cv : {x | ¬ P x} → Fin k) (ce : (G.induce {x | ¬ P x}).edgeSet → Fin k),
      IsTotalColoring (G.induce {x | ¬ P x}) cv ce) :
    ∃ (cv : V → Fin k) (ce : G.edgeSet → Fin k), IsTotalColoring G cv ce := by
  classical
  obtain ⟨cv₁, ce₁, h1v, h1e, h1i⟩ := hP
  obtain ⟨cv₂, ce₂, h2v, h2e, h2i⟩ := hNP
  have hallP : ∀ (e : G.edgeSet), (∃ x ∈ (e : Sym2 V), P x) → ∀ v ∈ (e : Sym2 V), P v := by
    rintro ⟨z, hz⟩ ⟨x, hx, hPx⟩ v hv
    induction z using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet] at hz
      simp only [Sym2.mem_iff] at hx hv
      rcases hx with rfl | rfl <;> rcases hv with rfl | rfl
      · exact hPx
      · exact (hcut x v hz).mp hPx
      · exact (hcut v x hz).mpr hPx
      · exact hPx
  have hallNP : ∀ (e : G.edgeSet), ¬ (∃ x ∈ (e : Sym2 V), P x) → ∀ v ∈ (e : Sym2 V), ¬ P v := by
    intro e hnex v hv hPv
    exact hnex ⟨v, hv, hPv⟩
  let cv : V → Fin k := fun v => if h : P v then cv₁ ⟨v, h⟩ else cv₂ ⟨v, h⟩
  let ce : G.edgeSet → Fin k := fun e =>
    if h : ∃ x ∈ (e : Sym2 V), P x then
      ce₁ (Classical.choose (exists_edge_induce {x | P x} e (hallP e h)))
    else
      ce₂ (Classical.choose (exists_edge_induce {x | ¬ P x} e (hallNP e h)))
  refine ⟨cv, ce, ?_, ?_, ?_⟩
  · intro u v huv
    by_cases hu : P u
    · have hv : P v := (hcut u v huv).mp hu
      simp only [cv, dif_pos hu, dif_pos hv]
      exact h1v ⟨u, hu⟩ ⟨v, hv⟩ huv
    · have hv : ¬ P v := fun h => hu ((hcut u v huv).mpr h)
      simp only [cv, dif_neg hu, dif_neg hv]
      exact h2v ⟨u, hu⟩ ⟨v, hv⟩ huv
  · rintro e f hef ⟨v, hve, hvf⟩
    by_cases hv : P v
    · have heP : ∃ x ∈ (e : Sym2 V), P x := ⟨v, hve, hv⟩
      have hfP : ∃ x ∈ (f : Sym2 V), P x := ⟨v, hvf, hv⟩
      simp only [ce, dif_pos heP, dif_pos hfP]
      let e' := Classical.choose (exists_edge_induce {x | P x} e (hallP e heP))
      let f' := Classical.choose (exists_edge_induce {x | P x} f (hallP f hfP))
      have he' : Sym2.map Subtype.val e'.1 = e.1 :=
        Classical.choose_spec (exists_edge_induce {x | P x} e (hallP e heP))
      have hf' : Sym2.map Subtype.val f'.1 = f.1 :=
        Classical.choose_spec (exists_edge_induce {x | P x} f (hallP f hfP))
      refine h1e e' f' (fun heq => hef (induce_edge_inj he' hf' heq)) ?_
      exact ⟨⟨v, hv⟩, (induce_edge_mem_iff he' ⟨v, hv⟩).mpr hve,
        (induce_edge_mem_iff hf' ⟨v, hv⟩).mpr hvf⟩
    · have heNP : ¬ (∃ x ∈ (e : Sym2 V), P x) := fun h => hv (hallP e h v hve)
      have hfNP : ¬ (∃ x ∈ (f : Sym2 V), P x) := fun h => hv (hallP f h v hvf)
      simp only [ce, dif_neg heNP, dif_neg hfNP]
      let e' := Classical.choose (exists_edge_induce {x | ¬ P x} e (hallNP e heNP))
      let f' := Classical.choose (exists_edge_induce {x | ¬ P x} f (hallNP f hfNP))
      have he' : Sym2.map Subtype.val e'.1 = e.1 :=
        Classical.choose_spec (exists_edge_induce {x | ¬ P x} e (hallNP e heNP))
      have hf' : Sym2.map Subtype.val f'.1 = f.1 :=
        Classical.choose_spec (exists_edge_induce {x | ¬ P x} f (hallNP f hfNP))
      refine h2e e' f' (fun heq => hef (induce_edge_inj he' hf' heq)) ?_
      exact ⟨⟨v, hv⟩, (induce_edge_mem_iff he' ⟨v, hv⟩).mpr hve,
        (induce_edge_mem_iff hf' ⟨v, hv⟩).mpr hvf⟩
  · intro e v hv
    by_cases hPv : P v
    · have heP : ∃ x ∈ (e : Sym2 V), P x := ⟨v, hv, hPv⟩
      simp only [ce, cv, dif_pos heP, dif_pos hPv]
      let e' := Classical.choose (exists_edge_induce {x | P x} e (hallP e heP))
      have he' : Sym2.map Subtype.val e'.1 = e.1 :=
        Classical.choose_spec (exists_edge_induce {x | P x} e (hallP e heP))
      exact h1i e' ⟨v, hPv⟩ ((induce_edge_mem_iff he' ⟨v, hPv⟩).mpr hv)
    · have heNP : ¬ (∃ x ∈ (e : Sym2 V), P x) := fun h => hPv (hallP e h v hv)
      simp only [ce, cv, dif_neg heNP, dif_neg hPv]
      let e' := Classical.choose (exists_edge_induce {x | ¬ P x} e (hallNP e heNP))
      have he' : Sym2.map Subtype.val e'.1 = e.1 :=
        Classical.choose_spec (exists_edge_induce {x | ¬ P x} e (hallNP e heNP))
      exact h2i e' ⟨v, hPv⟩ ((induce_edge_mem_iff he' ⟨v, hPv⟩).mpr hv)

private lemma induce_maxDegree_le {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).maxDegree ≤ G.maxDegree := by
  refine (G.induce S).maxDegree_le_of_forall_degree_le _ fun x => ?_
  have hdeg : (G.induce S).degree x ≤ G.degree x.1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ((G.induce S).neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        G.neighborFinset x.1 := by
      intro w hw
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hw
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact hy
    simpa [Finset.card_map] using Finset.card_le_card hsub
  exact hdeg.trans (G.degree_le_maxDegree x.1)

private lemma total_color_of_maxDegree_le
    (h1 : H1) (h2 : H2) (h3 : H3) (d : ℕ) (hd6 : 6 ≤ d) :
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.maxDegree ≤ d →
        ∃ (cv : V → Fin (d + 2)) (ce : G.edgeSet → Fin (d + 2)),
          IsTotalColoring G cv ce := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G _ hn hΔ
    classical
    by_cases hle2 : G.maxDegree ≤ 2
    · exact cast_coloring (by omega)
        (OMA.R_opg_behzads_conjecture_R2.coloring_four_of_maxDegree_le_two G hle2)
    · have hneV : Nonempty V := by
        by_contra! hempty
        have := hempty
        have hsub : G.maxDegree = 0 := SimpleGraph.maxDegree_of_subsingleton G
        omega
      by_cases hconn : G.Connected
      · by_cases hlow : ∃ v : V, G.degree v ≤ 2
        · obtain ⟨v, hv⟩ := hlow
          let S : Set V := {x : V | x ≠ v}
          have hcardS : Fintype.card S < n := by
            rw [← hn, Fintype.card_subtype]
            refine Finset.card_lt_card ?_
            rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
            exact ⟨v, Finset.mem_univ v, by simp [S]⟩
          have hΔS : (G.induce S).maxDegree ≤ d :=
            (induce_maxDegree_le G S).trans hΔ
          exact h3 d hd6 G hΔ v hv (ih (Fintype.card S) hcardS S (G.induce S) rfl hΔS)
        · have hge3 : ∀ v : V, 3 ≤ G.degree v := by
            intro v
            by_contra! hlt
            exact hlow ⟨v, by omega⟩
          have : Nonempty V := hconn.nonempty
          have hmin : 3 ≤ G.minDegree :=
            G.le_minDegree_of_forall_le_degree 3 hge3
          by_cases hreg : G.IsRegularOfDegree G.maxDegree
          · exact h1 d hd6 G hΔ hconn hmin hreg
          · exact h2 d hd6 G hΔ hconn hmin hreg
      · have hnp : ¬ G.Preconnected := fun hp => hconn ⟨hp⟩
        simp only [SimpleGraph.Preconnected, not_forall] at hnp
        obtain ⟨v₀, v₁, hnr⟩ := hnp
        let P : V → Prop := fun x => G.Reachable v₀ x
        have hcut : ∀ u v, G.Adj u v → (P u ↔ P v) := by
          intro u v huv
          exact ⟨fun h => h.trans huv.reachable, fun h => h.trans huv.symm.reachable⟩
        have hcardP : Fintype.card {x : V | P x} < n := by
          rw [← hn, Fintype.card_subtype]
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
          exact ⟨v₁, Finset.mem_univ v₁, by simp [P, hnr]⟩
        have hcardNP : Fintype.card {x : V | ¬ P x} < n := by
          rw [← hn, Fintype.card_subtype]
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
          exact ⟨v₀, Finset.mem_univ v₀, by simp [P]⟩
        have hΔP : (G.induce {x : V | P x}).maxDegree ≤ d :=
          (induce_maxDegree_le G {x : V | P x}).trans hΔ
        have hΔNP : (G.induce {x : V | ¬ P x}).maxDegree ≤ d :=
          (induce_maxDegree_le G {x : V | ¬ P x}).trans hΔ
        exact glue_disjoint_cut P hcut
          (ih (Fintype.card {x : V | P x}) hcardP {x : V | P x} (G.induce {x : V | P x}) rfl hΔP)
          (ih (Fintype.card {x : V | ¬ P x}) hcardNP {x : V | ¬ P x}
            (G.induce {x : V | ¬ P x}) rfl hΔNP)

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_opg_behzads_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 h3 V _ G _ hd6 _hcard
  exact total_color_of_maxDegree_le h1 h2 h3 G.maxDegree hd6
    (Fintype.card V) V G rfl le_rfl

end OMA.R_opg_behzads_conjecture_R2_H2_R1_H2_R2
