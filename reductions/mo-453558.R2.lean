import OMAStatements.S_mo_453558

/-!
Credit: @bigdegenenergy

Separate connected graphs by whether some path omits at most two vertices.
A path of edge length `l` visits exactly `l + 1` distinct vertices, so the
near-spanning condition is `Fintype.card V ≤ l + 3`.
-/

namespace OMA.R_mo_453558_R2

open OMA.S_mo_453558 (IsLongest)

/-- In the near-spanning case any three vertices suffice (or all vertices
if there are fewer than three). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (∃ (a b : V) (q : G.Walk a b), q.IsPath ∧ Fintype.card V ≤ q.length + 3) →
    ∀ (S : Finset V), S.card = min 3 (Fintype.card V) →
      ∀ (u v : V) (p : G.Walk u v), IsLongest G p → ∃ x ∈ S, x ∈ p.support

/-- Open remainder: a uniform bound for connected graphs in which every
path omits at least three vertices. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (∀ (a b : V) (q : G.Walk a b), q.IsPath → q.length + 3 < Fintype.card V) →
    ∃ S : Finset V, S.card ≤ C ∧
      ∀ (u v : V) (p : G.Walk u v), IsLongest G p → ∃ x ∈ S, x ∈ p.support

/-- If a proposed transversal missed a longest path, their disjoint union
would have more vertices than the graph. -/
theorem near_spanning : H1 := by
  classical
  intro V _ G _ hnear S hS u v p hp
  obtain ⟨a, b, q, hqPath, hqSize⟩ := hnear
  have hle : q.length ≤ p.length := hp.2 a b q hqPath
  by_contra hmiss
  have hd : Disjoint S p.support.toFinset := by
    apply Finset.disjoint_left.mpr
    intro x hx hxp
    exact hmiss ⟨x, hx, List.mem_toFinset.mp hxp⟩
  have hsum : S.card + p.support.toFinset.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hd]
    exact Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hp.1.support_nodup, p.length_support, hS] at hsum
  by_cases h : 3 ≤ Fintype.card V
  · rw [min_eq_left h] at hsum
    omega
  · rw [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))] at hsum
    omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_453558.main := by
  classical
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  refine ⟨max 3 C, ?_⟩
  intro V _ G hG
  by_cases hnear : ∃ (a b : V) (q : G.Walk a b),
      q.IsPath ∧ Fintype.card V ≤ q.length + 3
  · have hn : min 3 (Fintype.card V) ≤ (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]
      exact min_le_right _ _
    obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq hn
    refine ⟨S, ?_, h1 V G hG hnear S hS⟩
    rw [hS]
    exact (min_le_left _ _).trans (le_max_left _ _)
  · have hfar : ∀ (a b : V) (q : G.Walk a b),
        q.IsPath → q.length + 3 < Fintype.card V := by
      intro a b q hq
      exact Nat.lt_of_not_ge (fun hle => hnear ⟨a, b, q, hq, hle⟩)
    obtain ⟨S, hS, hhit⟩ := hC V G hG hfar
    exact ⟨S, hS.trans (le_max_right _ _), hhit⟩

end OMA.R_mo_453558_R2
