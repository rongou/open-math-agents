import OMAStatements.S_arxiv_1911_02672

/-!
Reduction of `arxiv-1911.02672` (local list-coloring version of Reed's conjecture):
1. Unconditionally eliminates all isolated vertices (`G.degree v = 0`), since `localOmega G v ≥ 1`
   ensures `(L v).Nonempty` and restricting to non-isolated vertices preserves both degrees and
   local clique numbers.
2. Splits non-isolated finite graphs (`∀ v, 1 ≤ G.degree v`) into small graphs (`|V| ≤ 3`, `H1`)
   and larger graphs (`4 ≤ |V|`, `H2`).
-/

namespace OMA.R_arxiv_1911_02672_R2

open OMA.S_arxiv_1911_02672

/-- Small non-isolated graphs (`|V| ≤ 3`, `∀ v, 1 ≤ G.degree v`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset ℕ),
    Fintype.card V ≤ 3 →
    (∀ v, 1 ≤ G.degree v) →
    (∀ v, ⌈(((G.degree v + 1 + localOmega G v : ℕ) : ℚ) / 2)⌉₊ ≤ (L v).card) →
    ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v

/-- Non-isolated graphs of order at least four (`4 ≤ |V|`, `∀ v, 1 ≤ G.degree v`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset ℕ),
    4 ≤ Fintype.card V →
    (∀ v, 1 ≤ G.degree v) →
    (∀ v, ⌈(((G.degree v + 1 + localOmega G v : ℕ) : ℚ) / 2)⌉₊ ≤ (L v).card) →
    ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v

lemma localOmega_pos {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    1 ≤ localOmega G v := by
  unfold localOmega
  have hbdd : BddAbove {n | ∃ s : Finset V, v ∈ s ∧ G.IsClique (s : Set V) ∧ s.card = n} := by
    refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨s, _, _, rfl⟩
    exact Finset.card_le_univ s
  refine le_csSup hbdd ⟨{v}, Finset.mem_singleton_self v, ?_, Finset.card_singleton v⟩
  simp

lemma degree_induce_nonisolated {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : {u : V // 0 < G.degree u}) :
    (G.induce {u : V | 0 < G.degree u}).degree v = G.degree v.1 := by
  classical
  let P : Set V := {u : V | 0 < G.degree u}
  let G' := G.induce P
  change (G'.neighborFinset v).card = (G.neighborFinset v.1).card
  refine Finset.card_bij (fun (w : {u : V // u ∈ P}) _ => w.1) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hw
  · intro w₁ _ w₂ _ h
    exact Subtype.ext h
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    have huP : u ∈ P := by
      change 0 < G.degree u
      have hmem : v.1 ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v.1).mpr hu.symm
      exact Finset.card_pos.mpr ⟨v.1, hmem⟩
    exact ⟨⟨u, huP⟩, (SimpleGraph.mem_neighborFinset G' v ⟨u, huP⟩).mpr hu, rfl⟩

lemma localOmega_induce_nonisolated {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : {u : V // 0 < G.degree u}) :
    localOmega (G.induce {u : V | 0 < G.degree u}) v = localOmega G v.1 := by
  classical
  let P : Set V := {u : V | 0 < G.degree u}
  let G' := G.induce P
  unfold localOmega
  congr 1
  ext n
  constructor
  · rintro ⟨s, hvs, hcl, rfl⟩
    refine ⟨s.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_, Finset.card_map _⟩
    · exact Finset.mem_map.mpr ⟨v, hvs, rfl⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h => hxy (congrArg Subtype.val h)
      exact hcl ha hb hab
  · rintro ⟨s, hvs, hcl, rfl⟩
    have hsP : ∀ u ∈ s, u ∈ P := by
      intro u hu
      by_cases huv : u = v.1
      · subst huv; exact v.2
      · have hadj : G.Adj u v.1 := hcl hu hvs huv
        change 0 < G.degree u
        exact Finset.card_pos.mpr ⟨v.1, (SimpleGraph.mem_neighborFinset G u v.1).mpr hadj⟩
    let s' : Finset {u : V // u ∈ P} := s.attach.map ⟨fun x => ⟨x.1, hsP x.1 x.2⟩, by
      intro a b h
      exact Subtype.ext (congrArg (fun z : {u : V // u ∈ P} => z.1) h)⟩
    refine ⟨s', ?_, ?_, ?_⟩
    · exact Finset.mem_map.mpr ⟨⟨v.1, hvs⟩, Finset.mem_attach _ _, rfl⟩
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_map] at ha hb
      rcases ha with ⟨x, _, rfl⟩
      rcases hb with ⟨y, _, rfl⟩
      have hxy : x.1 ≠ y.1 := fun h => hab (Subtype.ext h)
      exact hcl x.2 y.2 hxy
    · simp [s']

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1911_02672.main := by
  intro h1 h2 V _ G _ L hL
  classical
  let P : Set V := {u : V | 0 < G.degree u}
  let V' := {u : V // u ∈ P}
  let G' : SimpleGraph V' := G.induce P
  let L' : V' → Finset ℕ := fun v => L v.1
  have hdeg' : ∀ v : V', 1 ≤ G'.degree v := by
    intro v
    rw [degree_induce_nonisolated G v]
    exact v.2
  have hL' : ∀ v : V', ⌈(((G'.degree v + 1 + localOmega G' v : ℕ) : ℚ) / 2)⌉₊ ≤ (L' v).card := by
    intro v
    rw [degree_induce_nonisolated G v, localOmega_induce_nonisolated G v]
    exact hL v.1
  have hcol' : ∃ c' : V' → ℕ, (∀ v, c' v ∈ L' v) ∧ ∀ u v, G'.Adj u v → c' u ≠ c' v := by
    by_cases hcard : Fintype.card V' ≤ 3
    · exact h1 V' G' L' hcard hdeg' hL'
    · exact h2 V' G' L' (by omega) hdeg' hL'
  obtain ⟨c', hc'mem, hc'adj⟩ := hcol'
  have hLne : ∀ v : V, (L v).Nonempty := by
    intro v
    have hlo : 1 ≤ localOmega G v := localOmega_pos G v
    have hge1 : 1 ≤ ⌈(((G.degree v + 1 + localOmega G v : ℕ) : ℚ) / 2)⌉₊ := by
      refine Nat.one_le_iff_ne_zero.mpr ?_
      intro h0
      have hle0 : (((G.degree v + 1 + localOmega G v : ℕ) : ℚ) / 2) ≤ 0 :=
        Nat.ceil_eq_zero.mp h0
      have hpos : (0 : ℚ) < (((G.degree v + 1 + localOmega G v : ℕ) : ℚ) / 2) := by
        have : (0 : ℕ) < G.degree v + 1 + localOmega G v := by omega
        exact div_pos (Nat.cast_pos.mpr this) (by norm_num)
      linarith
    exact Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hge1.trans (hL v)))
  refine ⟨fun v => if hv : v ∈ P then c' ⟨v, hv⟩ else (hLne v).choose, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ P
    · simp only [dif_pos hv]
      exact hc'mem ⟨v, hv⟩
    · simp only [dif_neg hv]
      exact (hLne v).choose_spec
  · intro u v huv
    have hu : u ∈ P := Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr huv⟩
    have hv : v ∈ P := Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset G v u).mpr huv.symm⟩
    simp only [dif_pos hu, dif_pos hv]
    exact hc'adj ⟨u, hu⟩ ⟨v, hv⟩ huv

end OMA.R_arxiv_1911_02672_R2
