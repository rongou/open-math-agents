import OMAReductions.R_opg_friendly_partitions_R2

/-!
# Friendly partitions, step R2.H1: regular graphs of degree at most 2

Credit: @bigdegenenergy

Proof with `N = 4`.
* `r = 0`: `A = {v}` is a union of components.
* `r = 1`: `A = {v, a}` for an edge `va` is a union of components.
* `r = 2`: let `a, b` be the two neighbours of `v`. If `a ~ b` then `A = {v, a, b}` is a
  triangle component. Otherwise `A = {v, a}` works: every vertex outside `A` has a
  neighbour outside `A`.
-/

namespace OMA.FriendlyH1Aux

open OMA.S_opg_friendly_partitions

theorem closed_friendly {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (h1 : A.Nonempty) (h2 : Aᶜ.Nonempty)
    (hc : ∀ u w, G.Adj u w → (u ∈ A ↔ w ∈ A)) : IsFriendlyPartition G A := by
  refine ⟨h1, h2, fun v => ?_⟩
  have : ((G.neighborFinset v).filter (fun w => ¬ (w ∈ A ↔ v ∈ A))) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact not_not.mpr (hc v w hw).symm
  rw [this]
  simp

theorem deg2_friendly {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 2) (A : Finset V) (h1 : A.Nonempty)
    (h2 : Aᶜ.Nonempty) (hn : ∀ v, ∃ w, G.Adj v w ∧ (w ∈ A ↔ v ∈ A)) :
    IsFriendlyPartition G A := by
  refine ⟨h1, h2, fun v => ?_⟩
  have hsum := Finset.card_filter_add_card_filter_not
    (s := G.neighborFinset v) (p := fun w => (w ∈ A ↔ v ∈ A))
  rw [SimpleGraph.card_neighborFinset_eq_degree, hG v] at hsum
  obtain ⟨w, hw, hwA⟩ := hn v
  have : 1 ≤ ((G.neighborFinset v).filter (fun w => (w ∈ A ↔ v ∈ A))).card :=
    Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v w).mpr hw, hwA⟩⟩
  omega

theorem nbr_one {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 1) {x y w : V} (hy : G.Adj x y)
    (hw : G.Adj x w) : w = y := by
  have hc : (G.neighborFinset x).card ≤ 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hG x]
  exact Finset.card_le_one.mp hc w ((G.mem_neighborFinset _ _).mpr hw) y
    ((G.mem_neighborFinset _ _).mpr hy)

theorem nbr_two {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 2) {x y z w : V} (hy : G.Adj x y)
    (hz : G.Adj x z) (hyz : y ≠ z) (hw : G.Adj x w) : w = y ∨ w = z := by
  have hsub : ({y, z} : Finset V) ⊆ G.neighborFinset x := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with h | h
    · rw [h]; exact (G.mem_neighborFinset _ _).mpr hy
    · rw [h]; exact (G.mem_neighborFinset _ _).mpr hz
  have hcard : (G.neighborFinset x).card ≤ ({y, z} : Finset V).card := by
    rw [Finset.card_pair hyz, SimpleGraph.card_neighborFinset_eq_degree, hG x]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have : w ∈ ({y, z} : Finset V) := by
    rw [heq]; exact (G.mem_neighborFinset _ _).mpr hw
  simpa using this

end OMA.FriendlyH1Aux

open OMA.FriendlyH1Aux in
theorem OMA.solution : OMA.R_opg_friendly_partitions_R2.H1 := by
  intro r hr
  refine ⟨4, ?_⟩
  intro V _ _ G _ hcard hG
  have hpos : 0 < Fintype.card V := by omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
  have compl_ne : ∀ A : Finset V, A.card < Fintype.card V → Aᶜ.Nonempty := by
    intro A hA
    exact Finset.card_pos.mp (by rw [Finset.card_compl]; omega)
  interval_cases r
  · refine ⟨{v}, closed_friendly G _ ⟨v, by simp⟩ (compl_ne _ (by simp; omega)) ?_⟩
    intro u w h
    exfalso
    have h0 : (G.neighborFinset u).card = 0 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hG u
    rw [Finset.card_eq_zero] at h0
    have hw := (G.mem_neighborFinset u w).mpr h
    rw [h0] at hw
    simp at hw
  · have hv : (G.neighborFinset v).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hG v
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hv
    have hva : G.Adj v a := by
      rw [← G.mem_neighborFinset, ha]; simp
    have key : ∀ u w, G.Adj u w → u ∈ ({v, a} : Finset V) → w ∈ ({v, a} : Finset V) := by
      intro u w huw hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with h | h
      · subst h; exact Or.inr (nbr_one G hG hva huw)
      · subst h; exact Or.inl (nbr_one G hG hva.symm huw)
    refine ⟨{v, a}, closed_friendly G _ ⟨v, by simp⟩
      (compl_ne _ (lt_of_le_of_lt Finset.card_le_two (by omega))) ?_⟩
    exact fun u w h => ⟨key u w h, key w u h.symm⟩
  · have hv : (G.neighborFinset v).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hG v
    obtain ⟨a, b, hab, hvab⟩ := Finset.card_eq_two.mp hv
    have hva : G.Adj v a := by
      rw [← G.mem_neighborFinset, hvab]; simp
    have hvb : G.Adj v b := by
      rw [← G.mem_neighborFinset, hvab]; simp
    have nbrv : ∀ w, G.Adj v w → w = a ∨ w = b := by
      intro w hw
      rw [← G.mem_neighborFinset, hvab] at hw
      simpa using hw
    by_cases hadj : G.Adj a b
    · have key : ∀ u w, G.Adj u w → u ∈ ({v, a, b} : Finset V) →
          w ∈ ({v, a, b} : Finset V) := by
        intro u w huw hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with h | h | h
        · subst h
          rcases nbrv w huw with h' | h'
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr h')
        · subst h
          rcases nbr_two G hG hva.symm hadj hvb.ne huw with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inr h')
        · subst h
          rcases nbr_two G hG hvb.symm hadj.symm hva.ne huw with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
      refine ⟨{v, a, b}, closed_friendly G _ ⟨v, by simp⟩
        (compl_ne _ (lt_of_le_of_lt Finset.card_le_three (by omega))) ?_⟩
      exact fun u w h => ⟨key u w h, key w u h.symm⟩
    · refine ⟨{v, a}, deg2_friendly G hG _ ⟨v, by simp⟩
        (compl_ne _ (lt_of_le_of_lt Finset.card_le_two (by omega))) ?_⟩
      intro u
      by_cases hu1 : u = v
      · subst hu1; exact ⟨a, hva, by simp⟩
      by_cases hu2 : u = a
      · subst hu2; exact ⟨v, hva.symm, by simp⟩
      have huA : u ∉ ({v, a} : Finset V) := by simp [hu1, hu2]
      have hu : (G.neighborFinset u).card = 2 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hG u
      obtain ⟨x, y, hxy, hxyu⟩ := Finset.card_eq_two.mp hu
      have hux : G.Adj u x := by
        rw [← G.mem_neighborFinset, hxyu]; simp
      have huy : G.Adj u y := by
        rw [← G.mem_neighborFinset, hxyu]; simp
      by_cases hx : x ∈ ({v, a} : Finset V)
      · by_cases hy : y ∈ ({v, a} : Finset V)
        · exfalso
          have hboth : G.Adj u v ∧ G.Adj u a := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with hx | hx <;> rcases hy with hy | hy
            · exact absurd (hx.trans hy.symm) hxy
            · exact ⟨hx ▸ hux, hy ▸ huy⟩
            · exact ⟨hy ▸ huy, hx ▸ hux⟩
            · exact absurd (hx.trans hy.symm) hxy
          rcases nbrv u hboth.1.symm with h | h
          · exact hu2 h
          · subst h
            exact hadj hboth.2.symm
        · exact ⟨y, huy, iff_of_false hy huA⟩
      · exact ⟨x, hux, iff_of_false hx huA⟩
