import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R1_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Color whole vertical fibers. For each qualifying graph, some coloring
of its four distinct nodes puts two nodes in each class and splits two
marked full fibers. Averaging retains at least one sixteenth of the graphs. -/
def H1 : Prop :=
  ∀ W T : Finset (ℝ × ℝ),
    (∀ t ∈ T, (W.filter (fun z => z.2 = t.1 * z.1 + t.2)).card = 4 ∧
      2 ≤ (W.filter (fun z => z.2 = t.1 * z.1 + t.2 ∧
        (W.filter (fun u => u.1 = z.1)).card = 3)).card) →
    ∃ A B S : Finset (ℝ × ℝ), A ∪ B = W ∧
      Disjoint (A.image Prod.fst) (B.image Prod.fst) ∧ T.card ≤ 16 * S.card ∧
      ∀ t ∈ S, ∀ C ∈ [A, B],
        ∃ p ∈ C, ∃ q ∈ C, p.1 ≠ q.1 ∧
          (C.filter (fun u => u.1 = p.1)).card = 3 ∧
          p.2 = t.1 * p.1 + t.2 ∧ q.2 = t.1 * q.1 + t.2

/-- Common secants of two clouds on disjoint abscissas. In each cloud
one endpoint is on a full fiber. The parameter set of common secants
must have vanishing quadratic density. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ A B : Finset (ℝ × ℝ),
    N ≤ (A ∪ B).card → Disjoint (A.image Prod.fst) (B.image Prod.fst) →
    (∀ x : ℝ, ((A ∪ B).filter (fun z => z.1 = x)).card ≤ 3) →
    (∀ a b : ℝ, ((A ∪ B).filter (fun z => z.2 = a * z.1 + b)).card ≤ 4) →
    ∀ S : Finset (ℝ × ℝ),
      (∀ t ∈ S, ∀ C ∈ [A, B],
        ∃ p ∈ C, ∃ q ∈ C, p.1 ≠ q.1 ∧
          (C.filter (fun u => u.1 = p.1)).card = 3 ∧
          p.2 = t.1 * p.1 + t.2 ∧ q.2 = t.1 * q.1 + t.2) →
      (S.card : ℝ) < ε * ((A ∪ B).card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R1_H2_R1.H2 := by
  intro color secants δ hδ
  obtain ⟨N, bound⟩ := secants (δ / 16) (by positivity)
  refine ⟨N, ?_⟩
  intro W T hN fibers graphs interp
  obtain ⟨A, B, S, cover, disj, size, spans⟩ := color W T interp
  have h := bound A B (cover ▸ hN) disj (cover ▸ fibers) (cover ▸ graphs) S spans
  rw [cover] at h
  have hs : (T.card : ℝ) ≤ 16 * (S.card : ℝ) := by exact_mod_cast size
  linarith

end OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R1_H2_R1_H2_R1
