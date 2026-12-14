import OMAReductions.R_Erdos101_erdos_101_R37_H2_R3_H2_R1

namespace OMA.R_Erdos101_erdos_101_R37_H2_R3_H2_R1_H2_R2

open scoped Classical

/- Double count ordered pairs of triples with the same last two entries.
Cauchy-Schwarz gives a quartic lower bound after removing the diagonal. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
    ∀ A B C : Finset (ℝ × ℝ), A.card ≤ n → B.card ≤ n → C.card ≤ n →
    ∀ T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      (∀ t ∈ T, t.1 ∈ A ∧ t.2.1 ∈ B ∧ t.2.2 ∈ C) →
      δ * (n : ℝ) ^ 3 ≤ T.card →
      ∃ Q : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        η * (n : ℝ) ^ 4 ≤ Q.card ∧ ∀ q ∈ Q,
          q.1 ≠ q.2.1 ∧ (q.1, q.2.2) ∈ T ∧ (q.2.1, q.2.2) ∈ T

/- Count pairs of transversals to the same two lines. Their mutual base
vertex and all four transversal intersections must be marked. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
    ∀ F : Fin 4 → Finset (ℝ × ℝ), (∀ i, (F i).card ≤ n) →
      (∀ i j, i < j → ∀ p ∈ F i, ∀ q ∈ F j, p.1 < q.1) →
      Set.InjOn Prod.fst (↑(Finset.univ.biUnion F) : Set (ℝ × ℝ)) →
      (∀ x y : ℝ,
        (((Finset.univ.biUnion F).filter (fun p => p.1 * x + p.2 = y)).card ≤ 4)) →
      ∀ V : Finset (ℝ × ℝ), (∀ v ∈ V, ∀ i, ∃ p ∈ F i, p.1 * v.1 + p.2 = v.2) →
      let marked := fun (p r : ℝ × ℝ) =>
        ∃ v ∈ V, p.1 * v.1 + p.2 = v.2 ∧ r.1 * v.1 + r.2 = v.2
      ∀ Q : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        (∀ q ∈ Q, let p := q.1; let r := q.2.1; let b := q.2.2.1; let c := q.2.2.2
          p ∈ F 0 ∧ r ∈ F 0 ∧ b ∈ F 1 ∧ c ∈ F 2 ∧ p ≠ r ∧
          marked b c ∧ marked p b ∧ marked c p ∧ marked r b ∧ marked c r) →
        (Q.card : ℝ) < η * (n : ℝ) ^ 4

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R37_H2_R3_H2_R1.H2 := by
  intro count sparse δ hδ
  obtain ⟨η, hη, A, pairs⟩ := count δ hδ
  obtain ⟨B, bound⟩ := sparse η hη
  refine ⟨max A B, ?_⟩
  intro n hn F sizes slopes inj cap V hits triangles
  obtain ⟨T, dense, good⟩ := triangles
  obtain ⟨Q, large, both⟩ := pairs n (by omega) (F 0) (F 1) (F 2)
    (sizes 0) (sizes 1) (sizes 2) T
    (fun t ht => ⟨(good t ht).1, (good t ht).2.1, (good t ht).2.2.1⟩) dense
  apply (not_lt_of_ge large)
  apply bound n (by omega) F sizes slopes inj cap V hits Q
  intro q hq
  obtain ⟨hne, hp, hr⟩ := both q hq
  obtain ⟨p0, b1, c2, a, ha, b, hb, c, hc, _, pa, ba, bb, cb, cc, pc⟩ := good _ hp
  obtain ⟨r0, _, _, d, hd, _, _, f, hf, _, rd, bd, _, _, cf, rf⟩ := good _ hr
  exact ⟨p0, r0, b1, c2, hne, ⟨b, hb, bb, cb⟩, ⟨a, ha, pa, ba⟩,
    ⟨c, hc, cc, pc⟩, ⟨d, hd, rd, bd⟩, ⟨f, hf, cf, rf⟩⟩

end OMA.R_Erdos101_erdos_101_R37_H2_R3_H2_R1_H2_R2
