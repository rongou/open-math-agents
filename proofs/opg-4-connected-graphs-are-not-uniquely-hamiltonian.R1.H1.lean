import OMAReductions.R_opg_4_connected_graphs_are_not_uniquely_hamiltonian_R1

-- Step opg-4-connected-graphs-are-not-uniquely-hamiltonian.R1.H1: hypothesis H1 of reduction opg-4-connected-graphs-are-not-uniquely-hamiltonian.R1
-- Credit: @mkalme
-- Swapping the two universal vertices u and w in the Hamiltonian cycle H gives a Hamiltonian
-- cycle K of G: every edge that moves ends at u or at w, and both are adjacent to everything.
-- K = H would make the swap an automorphism of the n-cycle, so u and w would have the same
-- neighbours outside {u, w}; in the cycle on n >= 5 vertices no two vertices are such twins.

open SimpleGraph
open Fin.CommRing


/-- In the cycle on at least five vertices, two distinct vertices never have the same
neighbours among the remaining vertices. -/
lemma cycle_no_twins {n : ℕ} (hn : 5 ≤ n) (a b : Fin n) (hab : a ≠ b)
    (h : ∀ y, y ≠ a → y ≠ b → ((cycleGraph n).Adj a y ↔ (cycleGraph n).Adj b y)) :
    False := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have adj : ∀ x y : Fin (m + 5), (cycleGraph (m + 5)).Adj x y ↔ x - y = 1 ∨ y - x = 1 :=
    fun x y => cycleGraph_adj (n := m + 3)
  have small : ∀ k : ℕ, 0 < k → k < 5 → (k : Fin (m + 5)) ≠ 0 := by
    intro k hk0 hk5 hk
    have := congrArg Fin.val hk
    rw [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
    omega
  have h1 : (1 : Fin (m + 5)) ≠ 0 := by exact_mod_cast small 1 (by norm_num) (by norm_num)
  have h2 : (2 : Fin (m + 5)) ≠ 0 := by exact_mod_cast small 2 (by norm_num) (by norm_num)
  have h3 : (3 : Fin (m + 5)) ≠ 0 := by exact_mod_cast small 3 (by norm_num) (by norm_num)
  have h4 : (4 : Fin (m + 5)) ≠ 0 := by exact_mod_cast small 4 (by norm_num) (by norm_num)
  have hp1 : a + 1 ≠ a := fun e => h1 (by linear_combination e)
  have hm1 : a - 1 ≠ a := fun e => h1 (by linear_combination -e)
  have adj_p : (cycleGraph (m + 5)).Adj a (a + 1) := (adj _ _).2 (Or.inr (by ring))
  have adj_m : (cycleGraph (m + 5)).Adj a (a - 1) := (adj _ _).2 (Or.inl (by ring))
  by_cases hbp : b = a + 1
  · subst hbp
    have hne : a - 1 ≠ a + 1 := fun e => h2 (by linear_combination -e)
    rcases (adj _ _).1 ((h _ hm1 hne).1 adj_m) with e | e
    · exact h1 (by linear_combination e)
    · exact h3 (by linear_combination -e)
  by_cases hbm : b = a - 1
  · subst hbm
    have hne : a + 1 ≠ a - 1 := fun e => h2 (by linear_combination e)
    rcases (adj _ _).1 ((h _ hp1 hne).1 adj_p) with e | e
    · exact h3 (by linear_combination -e)
    · exact h1 (by linear_combination e)
  have e1 : b = a + 2 := by
    rcases (adj _ _).1 ((h _ hp1 (Ne.symm hbp)).1 adj_p) with e | e
    · linear_combination e
    · exact absurd (by linear_combination e) hab
  have e2 : b = a - 2 := by
    rcases (adj _ _).1 ((h _ hm1 (Ne.symm hbm)).1 adj_m) with e | e
    · exact absurd (by linear_combination -e) hab
    · linear_combination -e
  exact h4 (by linear_combination e2 - e1)

theorem OMA.solution : OMA.R_opg_4_connected_graphs_are_not_uniquely_hamiltonian_R1.H1 := by
  intro V _ G hcard _ huw H hHG hiso
  obtain ⟨φ⟩ := hiso
  obtain ⟨u, w, huw, hu, hw⟩ := huw
  classical
  refine ⟨H.comap (Equiv.swap u w), ?_, ⟨(Iso.comap (Equiv.swap u w) H).trans φ⟩, ?_⟩
  · intro x y hxy
    rw [comap_adj] at hxy
    have hne : x ≠ y := by
      rintro rfl
      exact H.irrefl hxy
    by_cases hx : x = u
    · subst hx
      exact hu y (Ne.symm hne)
    by_cases hx' : x = w
    · subst hx'
      exact hw y (Ne.symm hne)
    by_cases hy : y = u
    · subst hy
      exact (hu x hne).symm
    by_cases hy' : y = w
    · subst hy'
      exact (hw x hne).symm
    rw [Equiv.swap_apply_of_ne_of_ne hx hx', Equiv.swap_apply_of_ne_of_ne hy hy'] at hxy
    exact hHG hxy
  · intro hK
    have key : ∀ x, x ≠ u → x ≠ w → (H.Adj u x ↔ H.Adj w x) := by
      intro x hxu hxw
      have e := congrArg (fun K : SimpleGraph V => K.Adj w x) hK
      simp only [comap_adj, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxu hxw] at e
      rw [e]
    refine cycle_no_twins (n := Fintype.card V) (by omega) (φ u) (φ w)
      (fun e => huw (φ.injective e)) ?_
    intro y hya hyb
    have hxu : φ.symm y ≠ u := fun e => hya (by rw [← e, φ.apply_symm_apply])
    have hxw : φ.symm y ≠ w := fun e => hyb (by rw [← e, φ.apply_symm_apply])
    have k := key _ hxu hxw
    rw [← φ.map_adj_iff, ← φ.map_adj_iff, φ.apply_symm_apply] at k
    exact k
