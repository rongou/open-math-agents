import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R2

/-! Reduce common secant density to a count of noncollinear triangles. -/

namespace OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R2_H2_R1

open EuclideanGeometry
open scoped Classical

/-- One edge-disjoint triangle per common line allows triangle removal to force
many triangles. Only constantly many per line can be degenerate since each line
contains at most four sample points. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ (S : Finset ℝ²) (f : ℝ² →ₗ[ℝ] ℝ) (t : ℝ), N ≤ S.card →
      let sec (T : Finset ℝ²) := T.offDiag.image
        (fun p => affineSpan ℝ ({p.1, p.2} : Set ℝ²))
      let χ (a b c : ℝ²) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
      let L := sec (S.filter (fun p => f p < t)) ∩ sec (S.filter (fun p => t < f p))
      let triangles := (S ×ˢ (S ×ˢ S)).filter (fun q =>
        f q.1 < t ∧ f q.2.1 < t ∧ t < f q.2.2 ∧ χ q.1 q.2.1 q.2.2 ≠ 0 ∧
        affineSpan ℝ ({q.1, q.2.1} : Set ℝ²) ∈ L ∧
        affineSpan ℝ ({q.1, q.2.2} : Set ℝ²) ∈ L ∧
        affineSpan ℝ ({q.2.1, q.2.2} : Set ℝ²) ∈ L)
      (∀ G : Finset ℝ², G ⊆ S → G.card = 5 → ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, χ a b c = 0)) →
      ε * (S.card : ℝ) ^ 2 ≤ L.card → δ * (S.card : ℝ) ^ 3 ≤ triangles.card

/-- Count noncollinear triangles with two left vertices and a right vertex
whose three supporting lines are each spanned on both sides. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (S : Finset ℝ²) (f : ℝ² →ₗ[ℝ] ℝ) (t : ℝ), N ≤ S.card →
      let sec (T : Finset ℝ²) := T.offDiag.image
        (fun p => affineSpan ℝ ({p.1, p.2} : Set ℝ²))
      let χ (a b c : ℝ²) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
      let L := sec (S.filter (fun p => f p < t)) ∩ sec (S.filter (fun p => t < f p))
      let triangles := (S ×ˢ (S ×ˢ S)).filter (fun q =>
        f q.1 < t ∧ f q.2.1 < t ∧ t < f q.2.2 ∧ χ q.1 q.2.1 q.2.2 ≠ 0 ∧
        affineSpan ℝ ({q.1, q.2.1} : Set ℝ²) ∈ L ∧
        affineSpan ℝ ({q.1, q.2.2} : Set ℝ²) ∈ L ∧
        affineSpan ℝ ({q.2.1, q.2.2} : Set ℝ²) ∈ L)
      (∀ G : Finset ℝ², G ⊆ S → G.card = 5 → ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, χ a b c = 0)) →
      (triangles.card : ℝ) < δ * (S.card : ℝ) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R2.H2 := by
  intro amplify sparse ε hε
  obtain ⟨δ, hδ, N, hN⟩ := amplify ε hε
  obtain ⟨M, hM⟩ := sparse δ hδ
  refine ⟨max N M, ?_⟩
  intro S hn sec χ hf f t
  by_contra! hd
  exact (not_lt_of_ge (hN S f t (le_trans (le_max_left _ _) hn) hf hd))
    (hM S f t (le_trans (le_max_right _ _) hn) hf)

end OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R2_H2_R1
