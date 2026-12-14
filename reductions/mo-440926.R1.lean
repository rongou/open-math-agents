import OMAStatements.S_mo_440926

/-!
Credit: @bigdegenenergy

The low-rank case gives a stronger, countable bound. For a countable union of `Gδ`
sets, assign each point to the first set containing it. Each resulting piece is a
`Gδ` set minus a finite union of `Gδ` sets, hence is `Fσδ`. An `Fσδ` set itself
needs at most one piece. The remaining assumption concerns only Borel sets outside
both classes.
-/

namespace OMA.R_mo_440926_R1

open Cardinal
open OMA.S_mo_440926 (IsFσ IsFσδ)

/-- The `Σ⁰₃` and `Π⁰₃` cases admit a countable partition. -/
def H1 : Prop :=
  ∀ B : Set ℝ,
    ((∃ G : ℕ → Set ℝ, (∀ n, IsGδ (G n)) ∧ B = ⋃ n, G n) ∨ IsFσδ B) →
    ∃ P : Set (Set ℝ),
      P.Countable ∧ (∀ S ∈ P, S.Nonempty ∧ IsFσδ S) ∧
      P.PairwiseDisjoint id ∧ ⋃₀ P = B

/-- The unresolved case: a Borel set in neither of the two third-level classes. -/
def H2 : Prop :=
  ∀ B : Set ℝ, MeasurableSet B →
    (¬ ∃ G : ℕ → Set ℝ, (∀ n, IsGδ (G n)) ∧ B = ⋃ n, G n) →
    ¬ IsFσδ B →
    ∃ P : Set (Set ℝ),
      #P ≤ aleph 1 ∧ (∀ S ∈ P, S.Nonempty ∧ IsFσδ S) ∧
      P.PairwiseDisjoint id ∧ ⋃₀ P = B

private theorem fsigma_compl_of_gdelta {S : Set ℝ} (hS : IsGδ S) : IsFσ Sᶜ := by
  obtain ⟨U, hU, hEq⟩ := hS.eq_iInter_nat
  exact ⟨fun n => (U n)ᶜ, fun n => (hU n).isClosed_compl,
    by rw [hEq, Set.compl_iInter]⟩

private theorem fsigmadelta_inter_compl {S T : Set ℝ} (hS : IsGδ S) (hT : IsGδ T) :
    IsFσδ (S ∩ Tᶜ) := by
  obtain ⟨U, hU, hEq⟩ := hS.eq_iInter_nat
  refine ⟨fun n => U n ∩ Tᶜ, ?_, ?_⟩
  · intro n
    have h : IsGδ ((U n)ᶜ ∪ T) := (hU n).isClosed_compl.isGδ.union hT
    simpa only [Set.compl_union, compl_compl] using fsigma_compl_of_gdelta h
  · rw [hEq, Set.iInter_inter]

/-- Disjoint the `Gδ` sequence in its natural order and discard empty pieces. -/
private theorem partition_gdelta_union (G : ℕ → Set ℝ) (hG : ∀ n, IsGδ (G n)) :
    ∃ P : Set (Set ℝ),
      P.Countable ∧ (∀ S ∈ P, S.Nonempty ∧ IsFσδ S) ∧
      P.PairwiseDisjoint id ∧ ⋃₀ P = ⋃ n, G n := by
  have hD (n : ℕ) : IsFσδ (disjointed G n) := by
    have hprev : IsGδ (⋃ j < n, G j) :=
      IsGδ.biUnion (Set.finite_lt_nat n) (fun j _ => hG j)
    simpa only [disjointed_eq_inf_compl, Set.inf_eq_inter, Set.iInf_eq_iInter, Set.compl_iUnion]
      using fsigmadelta_inter_compl (hG n) hprev
  let P : Set (Set ℝ) := {S ∈ Set.range (disjointed G) | S.Nonempty}
  refine ⟨P, (Set.countable_range (disjointed G)).mono (fun _ h => h.1), ?_, ?_, ?_⟩
  · rintro S ⟨⟨n, rfl⟩, hS⟩
    exact ⟨hS, hD n⟩
  · rintro S ⟨⟨i, rfl⟩, _⟩ T ⟨⟨j, rfl⟩, _⟩ hST
    exact disjoint_disjointed G (fun hij => hST (congrArg (disjointed G) hij))
  · rw [← iUnion_disjointed (f := G)]
    ext x
    constructor
    · intro hx
      rcases Set.mem_sUnion.mp hx with ⟨S, ⟨⟨n, rfl⟩, _⟩, hxS⟩
      exact Set.mem_iUnion.mpr ⟨n, hxS⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hxD⟩
      exact Set.mem_sUnion.mpr ⟨disjointed G n, ⟨⟨n, rfl⟩, ⟨x, hxD⟩⟩, hxD⟩

/-- The low-rank hypothesis is provable without the open remainder. -/
theorem low_rank_partition : H1 := by
  intro B hB
  rcases hB with ⟨G, hG, rfl⟩ | hB
  · exact partition_gdelta_union G hG
  · let P : Set (Set ℝ) := {S | S = B ∧ S.Nonempty}
    refine ⟨P, (Set.countable_singleton B).mono (fun _ h => Set.mem_singleton_iff.mpr h.1),
      ?_, ?_, ?_⟩
    · rintro S ⟨rfl, hS⟩
      exact ⟨hS, hB⟩
    · rintro S ⟨rfl, _⟩ T ⟨rfl, _⟩ hST
      exact (hST rfl).elim
    · ext x
      constructor
      · intro hx
        rcases Set.mem_sUnion.mp hx with ⟨S, ⟨rfl, _⟩, hxS⟩
        exact hxS
      · intro hx
        exact Set.mem_sUnion.mpr ⟨B, ⟨rfl, ⟨x, hx⟩⟩, hx⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_440926.main := by
  classical
  intro h₁ h₂ B hB
  by_cases hlow : (∃ G : ℕ → Set ℝ, (∀ n, IsGδ (G n)) ∧ B = ⋃ n, G n) ∨ IsFσδ B
  · obtain ⟨P, hP, hpieces, hdisj, hcover⟩ := h₁ B hlow
    exact ⟨P, hP.le_aleph0.trans (aleph0_le_aleph 1), hpieces, hdisj, hcover⟩
  · exact h₂ B hB (fun h => hlow (Or.inl h)) (fun h => hlow (Or.inr h))

end OMA.R_mo_440926_R1
