import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H3_R1

namespace OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H1_R1

open EuclideanGeometry
open scoped Classical

/- Count incidences with multiplicity at most four and encode each line by
its second and third points. Two distinct points determine their line. -/
def H1 : Prop :=
  ∀ (η : ℝ) (T : Finset ℝ²), NonCollinearFor 5 (T : Set ℝ²) →
    Set.InjOn (fun p : ℝ² => p 0) (T : Set ℝ²) →
    (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (T.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    ∃ A : Finset (AffineSubspace ℝ ℝ²), ∃ e : AffineSubspace ℝ ℝ² → ℝ² × ℝ²,
      η / 4 * (T.card : ℝ)^2 ≤ A.card ∧ Set.InjOn e (A : Set _) ∧
      ∀ L ∈ A, (e L).1 ∈ T ∧ (e L).2 ∈ T ∧ (e L).1 0 < (e L).2 0 ∧
        L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        ∀ t : ℝ, (e L).1 0 < t → t < (e L).2 0 →
          2 ≤ (T.filter fun p => p ∈ L ∧ p 0 < t).card ∧
          2 ≤ (T.filter fun p => p ∈ L ∧ t < p 0).card

/- In an ordered graph at most n k edges have rank gap at most k.
Each remaining edge crosses at least k gaps between consecutive vertices. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (α β : Type) (V : Finset α) (x : α → ℝ) (A : Finset β) (e : β → α × α),
      N ≤ V.card → Set.InjOn x (V : Set α) → c * (V.card : ℝ)^2 ≤ A.card →
      Set.InjOn e (A : Set β) →
      (∀ a ∈ A, (e a).1 ∈ V ∧ (e a).2 ∈ V ∧ x (e a).1 < x (e a).2) →
      ∃ t : ℝ, δ * (V.card : ℝ)^2 ≤
        (A.filter fun a => x (e a).1 < t ∧ t < x (e a).2).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1.H1 := by
  classical
  intro encode cut η hη
  obtain ⟨δ, hδ, N, bound⟩ := cut (η / 4) (by positivity)
  refine ⟨δ, hδ, N, ?_⟩
  intro T size cap sep dense
  obtain ⟨A, e, count, inj, spec⟩ := encode η T cap sep dense
  obtain ⟨t, many⟩ := bound _ _ T (fun p => p 0) A e size sep count inj
    (fun a ha => ⟨(spec a ha).1, (spec a ha).2.1, (spec a ha).2.2.1⟩)
  refine ⟨t, _, many, ?_⟩
  intro L hL
  obtain ⟨mem, left, right⟩ := Finset.mem_filter.mp hL
  exact ⟨(spec L mem).2.2.2.1, (spec L mem).2.2.2.2 t left right⟩

end OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H1_R1
