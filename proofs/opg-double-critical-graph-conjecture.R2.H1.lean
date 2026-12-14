import OMAReductions.R_opg_double_critical_graph_conjecture_R2

/-!
Credit: @bigdegenenergy

H1 of reduction R2: a finite double-critical graph with chromatic number at most 3 is complete.
Any two edges of such a graph meet; a triangle through an edge forces the graph to be that
triangle, and otherwise all edges form a star, which is 2-colourable, forcing two vertices.
-/

open OMA.S_opg_double_critical_graph_conjecture

theorem dcg_inter {V : Type} [Fintype V] (G : SimpleGraph V) (hG : IsDoubleCritical G)
    (h3 : G.chromaticNumber ≤ 3) {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d) :
    c = a ∨ c = b ∨ d = a ∨ d = b := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2, h5, h4⟩ := hcon
  have hmem : ∀ x, x ≠ a → x ≠ b → x ∈ ({a, b} : Set V)ᶜ := by
    intro x hxa hxb
    simp [hxa, hxb]
  have hadj : (G.induce ({a, b} : Set V)ᶜ).Adj ⟨c, hmem c h1 h2⟩ ⟨d, hmem d h5 h4⟩ := by
    simpa using hcd
  have h2le := SimpleGraph.two_le_chromaticNumber_of_adj hadj
  have hcrit := hG.2 a b hab
  have h6 : (2:ℕ∞) + 2 ≤ G.chromaticNumber := by
    rw [← hcrit]
    exact add_le_add h2le le_rfl
  have h7 : (2:ℕ∞) + 2 ≤ 3 := h6.trans h3
  norm_num at h7

theorem dcg_star {V : Type} (G : SimpleGraph V) (z : V)
    (h : ∀ c d, G.Adj c d → c = z ∨ d = z) : G.Colorable 2 := by
  classical
  refine ⟨SimpleGraph.Coloring.mk (fun w => if w = z then (1 : Fin 2) else 0) ?_⟩
  intro c d hcd
  rcases h c d hcd with h1 | h1
  · have : d ≠ c := (G.ne_of_adj hcd).symm
    subst h1
    simp [this]
  · have : c ≠ d := G.ne_of_adj hcd
    subst h1
    simp [this]

theorem OMA.solution : OMA.R_opg_double_critical_graph_conjecture_R2.H1 := by
  intro V _ G hG h3
  classical
  have hconn := hG.1
  have deg : ∀ a b : V, b ≠ a → ∃ y, G.Adj a y := by
    intro a b hba
    obtain ⟨p⟩ := hconn.preconnected a b
    cases p with
    | nil => exact absurd rfl hba
    | cons h _ => exact ⟨_, h⟩
  ext a b
  rw [SimpleGraph.top_adj]
  constructor
  · exact fun h => G.ne_of_adj h
  intro hne
  obtain ⟨v, hv⟩ := deg a b hne.symm
  have hav : a ≠ v := G.ne_of_adj hv
  by_cases htri : ∃ x, G.Adj a x ∧ G.Adj v x
  · obtain ⟨x, hax, hvx⟩ := htri
    have hax' : a ≠ x := G.ne_of_adj hax
    have hvx' : v ≠ x := G.ne_of_adj hvx
    have hall : ∀ w, w = a ∨ w = v ∨ w = x := by
      intro w
      by_contra hw
      push_neg at hw
      obtain ⟨y, hy⟩ := deg w a hw.1.symm
      have e1 := dcg_inter G hG h3 hv hy
      have e2 := dcg_inter G hG h3 hax hy
      have e3 := dcg_inter G hG h3 hvx hy
      obtain ⟨w1, w2, w3⟩ := hw
      rcases e1 with h | h | h | h <;> rcases e2 with h' | h' | h' | h' <;>
        rcases e3 with h'' | h'' | h'' | h'' <;> simp_all
    rcases hall b with h | h | h
    · exact absurd h.symm hne
    · rw [h]; exact hv
    · rw [h]; exact hax
  · push_neg at htri
    obtain ⟨z, hz⟩ : ∃ z, ∀ c d, G.Adj c d → c = z ∨ d = z := by
      by_cases hx : ∀ x, G.Adj a x → x = v
      · refine ⟨v, fun c d hcd => ?_⟩
        rcases dcg_inter G hG h3 hv hcd with h | h | h | h
        · rw [h] at hcd
          exact Or.inr (hx _ hcd)
        · exact Or.inl h
        · rw [h] at hcd
          exact Or.inl (hx _ hcd.symm)
        · exact Or.inr h
      · push_neg at hx
        obtain ⟨x, hax, hxv⟩ := hx
        have hy : ∀ y, G.Adj v y → y = a := by
          intro y hvy
          rcases dcg_inter G hG h3 hax hvy with h | h | h | h
          · exact absurd h.symm hav
          · exact absurd h.symm hxv
          · exact h
          · rw [h] at hvy
            exact absurd hvy (htri x hax)
        refine ⟨a, fun c d hcd => ?_⟩
        rcases dcg_inter G hG h3 hv hcd with h | h | h | h
        · exact Or.inl h
        · rw [h] at hcd
          exact Or.inr (hy _ hcd)
        · exact Or.inr h
        · rw [h] at hcd
          exact Or.inl (hy _ hcd.symm)
    have hcol : G.chromaticNumber ≤ 2 := (dcg_star G z hz).chromaticNumber_le
    have hcrit := hG.2 a v hv
    by_cases hbv : b = v
    · rw [hbv]; exact hv
    · exfalso
      have hbm : b ∈ ({a, v} : Set V)ᶜ := by simp [hne.symm, hbv]
      have hne0 : (G.induce ({a, v} : Set V)ᶜ).chromaticNumber ≠ 0 := fun h0 =>
        (SimpleGraph.chromaticNumber_eq_zero_iff.mp h0).false (⟨b, hbm⟩ : ↥(({a, v} : Set V)ᶜ))
      have h1 : (1:ℕ∞) ≤ (G.induce ({a, v} : Set V)ᶜ).chromaticNumber :=
        Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hne0)
      have h2 : (1:ℕ∞) + 2 ≤ (G.induce ({a, v} : Set V)ᶜ).chromaticNumber + 2 :=
        add_le_add h1 le_rfl
      rw [hcrit] at h2
      have h4 : (1:ℕ∞) + 2 ≤ 2 := h2.trans hcol
      norm_num at h4
