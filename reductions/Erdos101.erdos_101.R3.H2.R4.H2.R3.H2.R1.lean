import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R3

namespace OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R3_H2_R1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R4 (four_lines_finite)

/-- A point has at most eight incident anchors on its two witness lines.
Each anchor lies on at most twice the anchor count of assigned lines, by
injectivity and the second anchor. Thus the number of colliding point pairs
is linear in the product of the point count and the anchor count. Each pair
determines one line and contributes at most four pencil incidences. -/
def H1 : Prop :=
  ∀ V B : Finset ℝ²,
    Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    ∀ f g : ℝ² → AffineSubspace ℝ ℝ²,
      Set.InjOn f V → Set.InjOn g V → Disjoint (V.image f) (V.image g) →
      (∀ p ∈ V, p ∈ f p ∧ p ∈ g p) →
      (∀ M ∈ V.image f ∪ V.image g, ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b]) →
    let bad := fun L : AffineSubspace ℝ ℝ² => ∃ p ∈ V, ∃ q ∈ V, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧
      ∃ a ∈ B, (a ∈ f p ∨ a ∈ g p) ∧ (a ∈ f q ∨ a ∈ g q)
    (∑ p ∈ V, ((four_lines_finite V).toFinset.filter (fun L => p ∈ L ∧ bad L)).card)
      ≤ 64 * V.card * B.card

/-- Incidence sparsity for lines with four anchor supports that are pairwise
disjoint. On such a line the four points admit sixteen distinct witnesses. -/
def H2 : Prop :=
  ∀ K t : ℕ, ∃ N : ℕ, ∀ V B : Finset ℝ², N ≤ V.card → B.card ^ 2 ≤ K * V.card →
    Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    ∀ f g : ℝ² → AffineSubspace ℝ ℝ²,
      Set.InjOn f V → Set.InjOn g V → Disjoint (V.image f) (V.image g) →
      (∀ p ∈ V, p ∈ f p ∧ p ∈ g p) →
      (∀ M ∈ V.image f ∪ V.image g, ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b]) →
    let bad := fun L : AffineSubspace ℝ ℝ² => ∃ p ∈ V, ∃ q ∈ V, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧
      ∃ a ∈ B, (a ∈ f p ∨ a ∈ g p) ∧ (a ∈ f q ∨ a ∈ g q)
    t * (∑ p ∈ V, ((four_lines_finite V).toFinset.filter (fun L => p ∈ L ∧ ¬ bad L)).card)
      < V.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R3.H2 := by
  classical
  intro collide sparse K d
  obtain ⟨N, hN⟩ := sparse K (2*d)
  let c := 128*d
  refine ⟨max N (c^2*K+1), ?_⟩
  intro V B hn hd hnc hb f g hf hg hfg hm ha
  let bad := fun L : AffineSubspace ℝ ℝ² => ∃ p ∈ V, ∃ q ∈ V, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧
      ∃ a ∈ B, (a ∈ f p ∨ a ∈ g p) ∧ (a ∈ f q ∨ a ∈ g q)
  let A := (four_lines_finite V).toFinset
  let hits := fun p : ℝ² => (A.filter (fun L => p ∈ L)).card
  let X := fun p : ℝ² => (A.filter (fun L => p ∈ L ∧ bad L)).card
  let Y := fun p : ℝ² => (A.filter (fun L => p ∈ L ∧ ¬ bad L)).card
  have hx : (∑ p ∈ V, X p) ≤ 64 * V.card * B.card :=
    collide V B hd hnc f g hf hg hfg hm ha
  have hy : 2*d * (∑ p ∈ V, Y p) < V.card^2 :=
    hN V B ((le_max_left _ _).trans hn) hb hd hnc f g hf hg hfg hm ha
  have hn' : c^2*K < V.card := (le_max_right _ _).trans hn
  have hc : c*B.card ≤ V.card := by
    have hsq := Nat.mul_le_mul_left (c^2) hb
    have hlt := Nat.mul_le_mul_right V.card hn'.le
    nlinarith only [hsq, hlt, sq_nonneg (0 : ℤ)]
  have hx' := Nat.mul_le_mul_left (2*d) hx
  have hbudget := Nat.mul_le_mul_left V.card hc
  dsimp [c] at hbudget
  have hpart (p : ℝ²) : hits p = X p + Y p := by
    simpa [hits, X, Y, Finset.filter_filter] using
      (Finset.card_filter_add_card_filter_not (s := A.filter (fun L => p ∈ L)) bad).symm
  by_contra! he
  have hl : ∀ p ∈ V, V.card ≤ d * hits p := he
  have hs := Finset.sum_le_sum hl
  simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, hpart, Finset.sum_add_distrib] at hs
  nlinarith only [hs, hx', hbudget, hy]

end OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R3_H2_R1
