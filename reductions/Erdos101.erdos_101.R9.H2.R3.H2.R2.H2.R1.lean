import OMAReductions.R_Erdos101_erdos_101_R9_H2_R3_H2_R2

/-! Localization of exterior triple directions by ordered cuts. -/

namespace OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R2_H2_R1

open scoped Classical

/-- Cut the ordered exterior columns into boundedly many blocks. A triple
with two points in one block charges their pair to its unique viewpoint
by the four-point cap. Discard columns losing too many triples, then
pigeonhole the two separating cuts for each of the three viewpoints. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
    ∀ (A B : Finset (ℝ × ℝ)) (a b : ℝ), a ≤ b →
      (A ∪ B).card ≤ n →
      (∀ q ∈ A, q.1 ∈ Set.Icc a b) → (∀ p ∈ B, p.1 ∉ Set.Icc a b) →
      (∀ x ∈ A.image Prod.fst, (A.filter (fun q => q.1 = x)).card = 3) →
      (∀ x : ℝ, ((A ∪ B).filter (fun q => q.1 = x)).card ≤ 3) →
      (∀ m t : ℝ, ((A ∪ B).filter (fun p => p.2 = m * p.1 + t)).card ≤ 4) →
      ε * n < ((A.image Prod.fst).card : ℝ) →
      (∀ q ∈ A,
        let slope := fun p : ℝ × ℝ => (p.2 - q.2) / (p.1 - q.1)
        (((B.image slope).filter (fun m =>
          3 ≤ (B.filter (fun p => slope p = m)).card)).card : ℝ) > ε * n) →
      ∃ (X : Finset ℝ) (y : ℝ → Fin 3 → ℝ) (u v : Fin 3 → ℝ),
        η * n < X.card ∧
        (∀ x ∈ X, Function.Injective (y x)) ∧
        (∀ x ∈ X, ∀ i, (x, y x i) ∈ A) ∧
        ∀ x ∈ X, ∀ i,
          let s := fun p : ℝ × ℝ => (p.2 - y x i) / (p.1 - x)
          let left := B.filter (fun p => p.1 ≤ u i)
          let middle := B.filter (fun p => u i < p.1 ∧ p.1 ≤ v i)
          let right := B.filter (fun p => v i < p.1)
          η * n < (((left.image s ∩ middle.image s) ∩ right.image s).card : ℝ)

/-- Ordered transversal incidence bound. For each of three heights, two
fixed cuts specify three exterior sets in increasing horizontal order.
Bound the number of columns rich in common directions to all three sets
at every height. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (A B : Finset (ℝ × ℝ)) (a b : ℝ), a ≤ b →
      (A ∪ B).card ≤ n →
      (∀ q ∈ A, q.1 ∈ Set.Icc a b) → (∀ p ∈ B, p.1 ∉ Set.Icc a b) →
      (∀ x : ℝ, ((A ∪ B).filter (fun q => q.1 = x)).card ≤ 3) →
      (∀ m t : ℝ, ((A ∪ B).filter (fun p => p.2 = m * p.1 + t)).card ≤ 4) →
      ¬ (∃ (X : Finset ℝ) (y : ℝ → Fin 3 → ℝ) (u v : Fin 3 → ℝ),
        η * n < X.card ∧
        (∀ x ∈ X, Function.Injective (y x)) ∧
        (∀ x ∈ X, ∀ i, (x, y x i) ∈ A) ∧
        ∀ x ∈ X, ∀ i,
          let s := fun p : ℝ × ℝ => (p.2 - y x i) / (p.1 - x)
          let left := B.filter (fun p => p.1 ≤ u i)
          let middle := B.filter (fun p => u i < p.1 ∧ p.1 ≤ v i)
          let right := B.filter (fun p => v i < p.1)
          η * n < (((left.image s ∩ middle.image s) ∩ right.image s).card : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R2.H2 := by
  intro extract bound ε he
  obtain ⟨η, hη, M, pick⟩ := extract ε he
  obtain ⟨N, exclude⟩ := bound η hη
  refine ⟨max M N, ?_⟩
  intro n hn A B a b hab size inside outside triple vert line dense
  classical
  by_contra! many
  apply exclude n ((le_max_right _ _).trans hn) A B a b hab size inside outside vert line
  exact pick n ((le_max_left _ _).trans hn) A B a b hab size inside outside triple vert line dense
    (fun q hq => lt_of_not_ge (many q hq))

end OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R2_H2_R1
