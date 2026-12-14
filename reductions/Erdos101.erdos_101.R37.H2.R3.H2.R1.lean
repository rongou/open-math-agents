import OMAReductions.R_Erdos101_erdos_101_R37_H2_R3

namespace OMA.R_Erdos101_erdos_101_R37_H2_R3_H2_R1

open scoped Classical

/- Join two lines of different colors when they meet at a marked point.
Each marked point supplies an edge-disjoint triangle on the first three
colors. Triangle removal forces cubically many triangles, even after
discarding the concurrent triples. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
    ∀ F : Fin 4 → Finset (ℝ × ℝ), (∀ i, (F i).card ≤ n) →
      (∀ i j, i < j → ∀ p ∈ F i, ∀ q ∈ F j, p.1 < q.1) →
      ∀ V : Finset (ℝ × ℝ), (∀ v ∈ V, ∀ i, ∃ p ∈ F i, p.1 * v.1 + p.2 = v.2) →
      ε * (n : ℝ) ^ 2 < V.card →
      ∃ T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        δ * (n : ℝ) ^ 3 ≤ T.card ∧
        ∀ t ∈ T, t.1 ∈ F 0 ∧ t.2.1 ∈ F 1 ∧ t.2.2 ∈ F 2 ∧
          ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, a ≠ b ∧
            t.1.1 * a.1 + t.1.2 = a.2 ∧ t.2.1.1 * a.1 + t.2.1.2 = a.2 ∧
            t.2.1.1 * b.1 + t.2.1.2 = b.2 ∧ t.2.2.1 * b.1 + t.2.2.2 = b.2 ∧
            t.2.2.1 * c.1 + t.2.2.2 = c.2 ∧ t.1.1 * c.1 + t.1.2 = c.2

/- Geometric input: triangles with all three corners marked are sparse
when every corner also lies on a line of the fourth slope class and no
five lines concur. Count ordered triples of sides. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
    ∀ F : Fin 4 → Finset (ℝ × ℝ), (∀ i, (F i).card ≤ n) →
      (∀ i j, i < j → ∀ p ∈ F i, ∀ q ∈ F j, p.1 < q.1) →
      Set.InjOn Prod.fst (↑(Finset.univ.biUnion F) : Set (ℝ × ℝ)) →
      (∀ x y : ℝ,
        (((Finset.univ.biUnion F).filter (fun p => p.1 * x + p.2 = y)).card ≤ 4)) →
      ∀ V : Finset (ℝ × ℝ), (∀ v ∈ V, ∀ i, ∃ p ∈ F i, p.1 * v.1 + p.2 = v.2) →
      ¬ (∃ T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        δ * (n : ℝ) ^ 3 ≤ T.card ∧
        ∀ t ∈ T, t.1 ∈ F 0 ∧ t.2.1 ∈ F 1 ∧ t.2.2 ∈ F 2 ∧
          ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, a ≠ b ∧
            t.1.1 * a.1 + t.1.2 = a.2 ∧ t.2.1.1 * a.1 + t.2.1.2 = a.2 ∧
            t.2.1.1 * b.1 + t.2.1.2 = b.2 ∧ t.2.2.1 * b.1 + t.2.2.2 = b.2 ∧
            t.2.2.1 * c.1 + t.2.2.2 = c.2 ∧ t.1.1 * c.1 + t.1.2 = c.2)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R37_H2_R3.H2 := by
  intro triangles sparse ε hε
  obtain ⟨δ, hδ, A, extract⟩ := triangles ε hε
  obtain ⟨B, bound⟩ := sparse δ hδ
  refine ⟨max A B, ?_⟩
  intro n hn F sizes distinct slopes cap V hits
  by_contra! dense
  exact bound n (by omega) F sizes slopes distinct cap V hits
    (extract n (by omega) F sizes slopes V hits dense)

end OMA.R_Erdos101_erdos_101_R37_H2_R3_H2_R1
