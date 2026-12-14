import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R3

namespace OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R3_H2_R1

open EuclideanGeometry
open scoped Classical

def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ C N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ U : Finset (S × S × S), δ / 2 * (S.card : ℝ)^2 ≤ U.card →
    (∀ e ∈ U, ∀ p ∈ ([Prod.fst, fun t => t.2.1, fun t => t.2.2] : List ((S × S × S) → S)),
      δ / 6 * S.card ≤ ((U.filter fun t => p t = p e).card : ℝ)) →
    (U : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    (∀ e ∈ U, (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (e.1 : ℝ²) 0 < (e.2.2 : ℝ²) 0 ∧ (e.2.2 : ℝ²) 0 < (e.2.1 : ℝ²) 0) →
    let r := fun x y z : S => ((z : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (x : ℝ²) 0)
    ∃ A ⊆ U, η * (S.card : ℝ)^2 ≤ A.card ∧ ∃ K : Finset ℝ, K.card ≤ k ∧
      ∃ B : Finset ((S × S × S) × (S × S × S)), B.card ≤ C * A.card ∧
      (∀ q ∈ B, q.1 ≠ q.2) ∧
      ∀ x y z u v w : S, (x,y,u) ∈ A → (x,v,z) ∈ A → (w,y,z) ∈ A →
        (1 - r x v z) * (r x y u / (1 - r x y u)) / r w y z ∈ K ∨
        ((x,y,u),(x,v,z)) ∈ B ∨ ((x,v,z),(w,y,z)) ∈ B ∨ ((w,y,z),(x,y,u)) ∈ B

-- A graph with bounded average degree has a positive-density independent set.
def H2 : Prop :=
  ∀ C : ℕ, ∃ θ : ℝ, 0 < θ ∧ ∀ (V : Type) (A : Finset V) (B : Finset (V × V)),
    B.card ≤ C * A.card → (∀ q ∈ B, q.1 ≠ q.2) →
    ∃ T ⊆ A, θ * A.card ≤ T.card ∧ ∀ a ∈ T, ∀ b ∈ T, (a,b) ∉ B

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R3.H2 := by
  intro geometry independent δ hδ
  obtain ⟨k, η, hη, C, N, core⟩ := geometry δ hδ
  obtain ⟨θ, hθ, thin⟩ := independent C
  refine ⟨k, θ * η, mul_pos hθ hη, N, ?_⟩
  intro S hn hc U hu hd hi hl
  obtain ⟨A, hA, hsize, K, hK, B, hB, hloops, cover⟩ := core S hn hc U hu hd hi hl
  obtain ⟨T, hT, hlarge, free⟩ := thin _ A B hB hloops
  refine ⟨T, hT.trans hA, ?_, K, hK, ?_⟩
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsize hθ.le).trans hlarge
  · intro x y z u v w h₁ h₂ h₃
    rcases cover x y z u v w (hT h₁) (hT h₂) (hT h₃) with h | h | h | h
    · exact h
    · exact (free _ h₁ _ h₂ h).elim
    · exact (free _ h₂ _ h₃ h).elim
    · exact (free _ h₃ _ h₁ h).elim

end OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R3_H2_R1
