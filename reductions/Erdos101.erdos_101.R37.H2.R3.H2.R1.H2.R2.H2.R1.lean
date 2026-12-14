import OMAReductions.R_Erdos101_erdos_101_R37_H2_R3_H2_R1_H2_R2

/-! Reduction to marked rectangles in a common neighborhood. -/

namespace OMA.R_Erdos101_erdos_101_R37_H2_R3_H2_R1_H2_R2_H2_R1

open scoped Classical

/- A dense family of ordered quadruples has a dense bipartite fiber.
Counting four-cycles in that fiber gives rectangles with distinct sides. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
    ∀ A B C : Finset (ℝ × ℝ), A.card ≤ n → B.card ≤ n → C.card ≤ n →
    ∀ Q : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      (∀ q ∈ Q, q.1 ∈ A ∧ q.2.1 ∈ A ∧ q.1 ≠ q.2.1 ∧ q.2.2.1 ∈ B ∧ q.2.2.2 ∈ C) →
      η * (n : ℝ) ^ 4 ≤ Q.card →
      ∃ p ∈ A, ∃ r ∈ A, p ≠ r ∧
        ∃ S : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
          δ * (n : ℝ) ^ 4 ≤ S.card ∧ ∀ s ∈ S,
            s.1 ≠ s.2.1 ∧ s.2.2.1 ≠ s.2.2.2 ∧
            ∀ b ∈ [s.1, s.2.1], ∀ c ∈ [s.2.2.1, s.2.2.2], (p, r, b, c) ∈ Q

/- In the common marked neighborhood of two fixed transversals,
count rectangles whose four crossings are all marked. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
    ∀ F : Fin 4 → Finset (ℝ × ℝ), (∀ i, (F i).card ≤ n) →
      (∀ i j, i < j → ∀ p ∈ F i, ∀ q ∈ F j, p.1 < q.1) →
      Set.InjOn Prod.fst (↑(Finset.univ.biUnion F) : Set (ℝ × ℝ)) →
      (∀ x y : ℝ,
        (((Finset.univ.biUnion F).filter (fun p => p.1 * x + p.2 = y)).card ≤ 4)) →
      ∀ V : Finset (ℝ × ℝ), (∀ v ∈ V, ∀ i, ∃ p ∈ F i, p.1 * v.1 + p.2 = v.2) →
      let marked := fun (p r : ℝ × ℝ) =>
        ∃ v ∈ V, p.1 * v.1 + p.2 = v.2 ∧ r.1 * v.1 + r.2 = v.2
      ∀ p ∈ F 0, ∀ r ∈ F 0, p ≠ r →
      ∀ S : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        (∀ s ∈ S, s.1 ≠ s.2.1 ∧ s.2.2.1 ≠ s.2.2.2 ∧
          ∀ b ∈ [s.1, s.2.1], ∀ c ∈ [s.2.2.1, s.2.2.2],
            b ∈ F 1 ∧ c ∈ F 2 ∧ marked b c ∧ marked p b ∧ marked c p ∧
              marked r b ∧ marked c r) →
        (S.card : ℝ) < δ * (n : ℝ) ^ 4

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R37_H2_R3_H2_R1_H2_R2.H2 := by
  intro count sparse η hη
  obtain ⟨δ, hδ, L, rectangles⟩ := count η hη
  obtain ⟨K, bound⟩ := sparse δ hδ
  refine ⟨max L K, ?_⟩
  intro n hn F size order inj cap V hits marked Q good
  by_contra! dense
  obtain ⟨p, hp, r, hr, ne, S, large, corners⟩ := rectangles n (by omega)
    (F 0) (F 1) (F 2) (size 0) (size 1) (size 2) Q (by
      intro q hq
      obtain ⟨a, d, b, c, h, _⟩ := good q hq
      exact ⟨a, d, h, b, c⟩) dense
  apply (not_lt_of_ge large)
  apply bound n (by omega) F size order inj cap V hits p hp r hr ne S
  intro s hs
  obtain ⟨hb, hc, allCorners⟩ := corners s hs
  refine ⟨hb, hc, ?_⟩
  intro b hbs c hcs
  obtain ⟨_, _, hB, hC, _, edges⟩ := good _ (allCorners b hbs c hcs)
  exact ⟨hB, hC, edges⟩

end OMA.R_Erdos101_erdos_101_R37_H2_R3_H2_R1_H2_R2_H2_R1
