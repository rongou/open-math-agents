import OMAStatements.S_opg_forcing_a_k_6_minor

/-!
# Forcing a K₆-minor by minimum degree

Deleting a vertex's neighbors shows that 7-connectivity implies minimum degree
at least 7. Split at the extremal bound from Mader's theorem for a K₆-minor.
-/

-- Credit: @denstu473

namespace OMA.R_opg_forcing_a_k_6_minor_R2

open OMA.S_opg_forcing_a_k_6_minor

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, 7 ≤ G.degree v) → G.edgeFinset.card ≤ 4 * Fintype.card V - 10 →
      HasCompleteMinor G 6

/-- The K₆ case of Mader's extremal theorem. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    6 ≤ Fintype.card V → 4 * Fintype.card V - 10 < G.edgeFinset.card →
      HasCompleteMinor G 6

theorem degree_ge_of_isKConnected {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hG : IsKConnected G k) (v : V) :
    k ≤ G.degree v := by
  classical
  by_contra! hdeg
  let neighbors := G.neighborFinset v
  have hv : v ∉ neighbors := by simp [neighbors]
  have hcard : neighbors.card = G.degree v := G.card_neighborFinset_eq_degree v
  have hsmall : (insert v neighbors).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_insert_of_notMem hv, hcard, Finset.card_univ]
    have := hG.1
    omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  simp only [Finset.mem_insert, not_or] at hw
  let v' : ↥((neighbors : Set V)ᶜ) := ⟨v, hv⟩
  let w' : ↥((neighbors : Set V)ᶜ) := ⟨w, hw.2⟩
  have hne : v' ≠ w' := fun he => hw.1 (congrArg Subtype.val he).symm
  have hisolated : (G.induce ((neighbors : Set V)ᶜ)).neighborSet v' = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact x.property (G.mem_neighborFinset v x |>.mpr hx)
  have hcut : neighbors.card < k := by simpa only [hcard] using hdeg
  have hreachable := (hG.2 neighbors hcut).preconnected v' w'
  exact SimpleGraph.not_reachable_of_neighborSet_left_eq_empty hne hisolated hreachable

theorem main : H1 → H2 → type_of% @OMA.S_opg_forcing_a_k_6_minor.main := by
  intro hsparse hmader
  have minDegreeSeven (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (hG : ∀ v, 7 ≤ G.degree v) : HasCompleteMinor G 6 := by
    by_cases h : G.edgeFinset.card ≤ 4 * Fintype.card V - 10
    · exact hsparse V G hG h
    · obtain ⟨v⟩ := ‹Nonempty V›
      have horder := (hG v).trans_lt (G.degree_lt_card_verts v)
      exact hmader V G (by omega) (by omega)
  refine ⟨minDegreeSeven, ?_⟩
  intro V _ G hG
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by have := hG.1; omega)
  exact minDegreeSeven V G (degree_ge_of_isKConnected G hG)

end OMA.R_opg_forcing_a_k_6_minor_R2
